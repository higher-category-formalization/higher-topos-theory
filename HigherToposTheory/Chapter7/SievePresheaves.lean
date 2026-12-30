module

public import HigherToposTheory.Chapter7.PosetColocalization

import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all LeanFormalizations.Quasicategories.IteratedOvercategory
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import all HigherToposTheory.Chapter7.PosetColocalization

/-!
# Sheaves as presheaves on the lower sets

Let `P` be a complete lattice. A lower set `S` of `P` is a covering sieve of its supremum. A
presheaf on `P` extends to the lower sets by taking limits: `G(S)` is the limit of the values `F(x)`
for `x ∈ S`. The main result `forall_isLimitDiagram_posetCone_le_iff_descent` says that `F` is a
sheaf if and only if `G(↓(sup S)) ⟶ G(S)` is an equivalence for every lower set `S`, written as a
condition on limits over all lower sets contained in `S`.

So sheaves correspond to the presheaves on lower sets with two properties: they are extended from
`P`, and they are pulled back along the supremum map. Each of the two properties defines a left
exact localization which is easy to describe (`Chapter7/PresheafReflections.lean`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {Q : Type u} [PartialOrder Q] {K : SSet.{u}} [K.Quasicategory]

/-- If `F(t)` is the limit of the values of `F` on the elements `≤ s`, for some `s ≤ t`, then the
restriction `F(t) ⟶ F(s)` is an equivalence. -/
theorem isIso_edge_of_isLimitDiagram_posetCone_le (F : nerve Qᵒᵖ ⟶ K) {s t : Q} (h : s ≤ t)
    (hF : IsLimitDiagram (posetCone (· ≤ s) t ≫ F)) :
    IsIso (homMk ((nerve.edgeMk (homOfLE h).op).map F)) := by
  have hF' : IsLimitDiagram (posetCone (· = s) t ≫ F) :=
    (isLimitDiagram_posetCone_iff_of_subset F (Q₁ := (· ≤ s)) (fun _ _ h ↦ le_of_eq h) fun b _ hb ↦
      ⟨⟨s, h, rfl, hb⟩, .inl fun x hx y hy ↦
        ⟨s, ⟨h, rfl, hb⟩, le_of_eq hx.2.1, le_of_eq hy.2.1⟩⟩).2 hF
  let A := nerve (posetSubBelow (· = s) t)ᵒᵖ
  have : Subsingleton (posetSubBelow (· = s) t) :=
    ⟨fun a b ↦ Subtype.ext (a.2.2.trans b.2.2.symm)⟩
  have hA : IsWeaklyContractible A := by
    have : Nonempty (posetSubBelow (· = s) t)ᵒᵖ := ⟨op ⟨s, h, rfl⟩⟩
    have : CategoryTheory.IsFiltered (posetSubBelow (· = s) t)ᵒᵖ :=
      { cocone_objs a b := ⟨a, 𝟙 a, eqToHom (Subsingleton.elim _ _), trivial⟩
        cocone_maps _ b _ _ := ⟨b, 𝟙 b, Subsingleton.elim _ _⟩ }
    exact isWeaklyContractible_nerve_of_isFiltered
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) A ≫ posetCone (· = s) t ≫ F
  have hp (e : A _⦋1⦌) : IsIso (homMk (Edge.mk' (p.app (op ⦋1⦌) e))) := by
    have he : IsIso (homMk (Edge.mk' e)) := (isIso_homMk_nerve_iff _).2 (by
      have (x y : (posetSubBelow (· = s) t)ᵒᵖ) (f : x ⟶ y) : IsIso f :=
        ⟨⟨(eqToHom (Subsingleton.elim _ _)).op, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      exact this _ _ _)
    exact isIso_homMk_map p he
  have hlim := (isLimitCone_iff_forall_isIso_edge_of_isWeaklyContractible hA p hp
    (posetCone (· = s) t ≫ F) rfl).1 (by
      let c := (simplicialOvercategoryVertexEquiv p).symm ⟨posetCone (· = s) t ≫ F, rfl⟩
      have hc : IsInfinityLimit p c := (isInfinityLimit_iff_isLimitDiagram p c).2 (by
        rwa [Equiv.apply_symm_apply])
      have hc' := (isInfinityLimit_iff_isLimitCone p c).1 hc
      convert hc'
      apply Under.UnderMorphism.ext
      have hv : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm c)).val =
          posetCone (· = s) t ≫ F := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
      have hc'' : SSet.yonedaEquiv.symm c ≫ (simplicialOvercategoryIsoShared p).hom =
          SSet.const ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c) := by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
      refine hv.symm.trans ((simplicialOvercategoryIsoShared_homEquiv p _).symm.trans ?_)
      refine (congrArg (fun m ↦ (((simplicialJoinUnderRightAdjunction A).homEquiv Δ[0]
        (Under.mk p)).symm m).right) (hc''.trans (overcategoryConeDiagram_homEquiv p _).symm)).trans
          ((congrArg (fun m ↦ Under.Hom.right m) (Equiv.symm_apply_apply _ _)).trans ?_)
      exact overcategoryConeDiagram_eq_right p _)
  let θ : simplicialJoin (Δ[0] : SSet.{u}) A ⟶
      nerve (Join (Discrete PUnit.{u + 1}) (posetSubBelow (· = s) t)ᵒᵖ) :=
    simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ 𝟙 _) ≫
      (nerveJoinIso (Discrete PUnit.{u + 1}) (posetSubBelow (· = s) t)ᵒᵖ).inv
  have hθ : posetCone (· = s) t = θ ≫ nerveMap (posetConeFunctor (· = s) t) := by
    simp only [posetCone, θ, Category.assoc]
    rfl
  have : IsIso θ := by
    have : IsIso (simplicialJoinBifunctor.map (stdZeroIsoNervePUnit.hom ×ₘ 𝟙 A)) :=
      ((simplicialJoinBifunctor.mapIso (Iso.prod stdZeroIsoNervePUnit (Iso.refl A))).isIso_hom)
    exact IsIso.comp_isIso
  let e₀ : (nerve (Join (Discrete PUnit.{u + 1}) (posetSubBelow (· = s) t)ᵒᵖ)) _⦋1⦌ :=
    ComposableArrows.mk₁ (Join.edge ⟨⟨⟩⟩ (op ⟨s, h, rfl⟩))
  let e := (inv θ).app (op ⦋1⦌) e₀
  have he : (posetCone (· = s) t ≫ F).app (op ⦋1⦌) e =
      ((nerve.edgeMk (homOfLE h).op).map F).edge := by
    have h₁ : θ.app (op ⦋1⦌) e = e₀ :=
      ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id θ) (op ⦋1⦌)) e₀
    rw [hθ]
    refine congrArg (fun x ↦ F.app (op ⦋1⦌) ((nerveMap (posetConeFunctor (· = s) t)).app _ x)) h₁
      |>.trans (congrArg (F.app (op ⦋1⦌)) ?_)
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    fin_cases i <;> rfl
  have h₀ := hlim e
  rw [he] at h₀
  exact (isIso_homMk_iff_same_edge _).1 h₀

/-- Let `s ≤ t`, and suppose that at every `x ≤ s` the presheaf `F` is the limit of its values on
the elements of `B` below `x`. Then `F(t)` is the limit of the values of `F` on the elements `≤ s`
if and only if it is the limit of the values on the elements `≤ s` of `B`. -/
theorem isLimitDiagram_posetCone_le_iff (F : nerve Qᵒᵖ ⟶ K) (B : Q → Prop) {s t : Q} (h : s ≤ t)
    (hF : ∀ x ≤ s, IsLimitDiagram (posetCone B x ≫ F)) :
    IsLimitDiagram (posetCone (· ≤ s) t ≫ F) ↔
      IsLimitDiagram (posetCone (fun x ↦ B x ∧ x ≤ s) t ≫ F) := by
  let Z := {x : Q // x ≤ s ∨ x = t}
  let i : Z →o Q := ⟨Subtype.val, fun _ _ h ↦ h⟩
  have key (R : Q → Prop) (hR : ∀ x, R x → x ≤ s) (z : Z) :
      IsLimitDiagram (posetCone (fun x : Z ↦ R x.1) z ≫ nerveMap i.monotone.functor.op ≫ F) ↔
        IsLimitDiagram (posetCone R z.1 ≫ F) :=
    isLimitDiagram_posetCone_comp_iff_of_embedding i id F (fun _ _ ↦ Iff.rfl)
      fun b _ hb ↦ ⟨⟨b, .inl (hR b hb)⟩, rfl⟩
  have hB (x : Q) (hx : x ≤ s) : IsLimitDiagram (posetCone (fun x ↦ B x ∧ x ≤ s) x ≫ F) :=
    (isLimitDiagram_posetCone_congr (fun v hv ↦ and_iff_left (hv.trans hx)) F).2 (hF x hx)
  have h₁ := isLimitDiagram_posetCone_of_middle (Q₀ := fun x : Z ↦ B x.1 ∧ x.1 ≤ s)
    (Q₁ := fun x : Z ↦ x.1 ≤ s) (fun _ h ↦ h.2) (nerveMap i.monotone.functor.op ≫ F)
    fun x hx ↦ (key (fun x ↦ B x ∧ x ≤ s) (fun _ h ↦ h.2) x).2 (hB x.1 hx)
  have h₂ := (forall_congr' (key (· ≤ s) (fun _ h ↦ h))).symm.trans
    (h₁.trans (forall_congr' (key (fun x ↦ B x ∧ x ≤ s) (fun _ h ↦ h.2))))
  constructor
  · intro ht
    refine h₂.1 (fun z ↦ ?_) ⟨t, .inr rfl⟩
    rcases z with ⟨z, hz | rfl⟩
    · exact isLimitDiagram_posetCone_of_prop F hz
    · exact ht
  · intro ht
    refine h₂.2 (fun z ↦ ?_) ⟨t, .inr rfl⟩
    rcases z with ⟨z, hz | rfl⟩
    · exact hB z hz
    · exact ht

/-! ### Lower sets -/

section LowerSets

variable {P : Type u} [CompleteLattice P]

/-- The principal lower sets of a partially ordered set, as a monotone map. -/
@[expose] def principalLowerSet (P : Type u) [PartialOrder P] : P →o LowerSet P :=
  ⟨LowerSet.Iic, fun _ _ h ↦ LowerSet.Iic_le.2 h⟩

/-- The supremum of a lower set, as a monotone map. -/
@[expose] def lowerSetSup (P : Type u) [CompleteLattice P] : LowerSet P →o P :=
  ⟨fun S ↦ sSup S, fun _ _ h ↦ sSup_le_sSup h⟩

theorem galoisConnection_lowerSetSup :
    GaloisConnection (lowerSetSup P) (principalLowerSet P) := fun _ _ ↦
  ⟨fun h _ hy ↦ (le_sSup hy).trans h, fun h ↦ sSup_le fun _ hy ↦ h hy⟩

theorem lowerSetSup_principalLowerSet (x : P) :
    lowerSetSup P (principalLowerSet P x) = x :=
  csSup_Iic

/-- The predicate of the principal lower sets. -/
@[expose] def IsPrincipalLowerSet {P : Type u} [PartialOrder P] (S : LowerSet P) : Prop :=
  S ∈ Set.range (principalLowerSet P)

/-- The limit of a presheaf on lower sets over the principal lower sets contained in `S` is the
limit over the elements of `S`. -/
theorem isLimitDiagram_posetCone_principalLowerSet_iff {P : Type u} [PartialOrder P]
    (G : nerve (LowerSet P)ᵒᵖ ⟶ K) (S : LowerSet P) (x : P) :
    IsLimitDiagram (posetCone (· ∈ S) x ≫
        nerveMap (principalLowerSet P).monotone.functor.op ≫ G) ↔
      IsLimitDiagram (posetCone (fun T ↦ IsPrincipalLowerSet T ∧ T ≤ S)
        (principalLowerSet P x) ≫ G) :=
  isLimitDiagram_posetCone_comp_iff_of_embedding (principalLowerSet P)
    (fun h ↦ LowerSet.Iic_le.1 h) G
    (fun _ _ ↦ ⟨fun h ↦ ⟨⟨_, rfl⟩, LowerSet.Iic_le.2 h⟩, fun h ↦ LowerSet.Iic_le.1 h.2⟩)
    fun _ _ h ↦ h.1

/-- **Sheaves as presheaves on the lower sets.** Let `P` be a complete lattice, and let `G` be a
presheaf on the lower sets of `P` which is the right Kan extension of its restriction to `P`, that
is, `G(S)` is the limit of the values `G(↓x)` over `x ∈ S`. Then `G(↓(sup S))` is the limit of `G`
over the lower sets contained in `S`, for every `S`, if and only if the restriction of `G` to `P`
satisfies descent: its value at `sup S` is the limit of the values at the elements of `S`. -/
theorem forall_isLimitDiagram_posetCone_le_iff_descent (G : nerve (LowerSet P)ᵒᵖ ⟶ K)
    (hG : ∀ S, IsLimitDiagram (posetCone IsPrincipalLowerSet S ≫ G)) :
    (∀ S, IsLimitDiagram (posetCone (· ≤ S) (principalLowerSet P (lowerSetSup P S)) ≫ G)) ↔
      ∀ S : LowerSet P, IsLimitDiagram (posetCone (· ∈ S) (lowerSetSup P S) ≫
        nerveMap (principalLowerSet P).monotone.functor.op ≫ G) :=
  forall_congr' fun S ↦ (isLimitDiagram_posetCone_le_iff G IsPrincipalLowerSet
    (galoisConnection_lowerSetSup.le_u_l S) fun T _ ↦ hG T).trans
      (isLimitDiagram_posetCone_principalLowerSet_iff G S _).symm

end LowerSets

end

end HigherToposTheory
