module

public import HigherToposTheory.Chapter7.ConeLimitObjects
public import HigherToposTheory.Chapter7.LeftExactReflections
public import HigherToposTheory.Chapter7.SievePresheaves

import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.SmallKanExtensionSections
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.PointwiseRightKanRestriction
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.PosetColocalization
import all HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Two left exact reflections of presheaves of spaces on a partially ordered set

Let `Q` be a small partially ordered set. We show that two full subcategories of the presheaves of
spaces on `Q` are left exact reflective.

* `exists_isLeftExactReflection_posetCone`: the presheaves which are right Kan extended from a
  subset `T` of `Q`. The reflection is the restriction to `T` followed by the right Kan extension.
* `exists_isLeftExactReflection_of_galoisInsertion`: the presheaves which are pulled back along a
  monotone map `s : Q ⟶ P` with a right adjoint `a` such that `s ∘ a = id`. The reflection is the
  left Kan extension along `s` followed by the pullback. It is left exact if for all `p` in `P` the
  set of all `q` with `p ≤ s q` is directed downwards.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PointwiseKanExtension HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.CoveringSievePlus
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem admitsFiniteLimits_presheaves (A : SSet.{u + 1}) :
    AdmitsFiniteColimits ((ihom A).obj spaces.{u}).op :=
  admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces

/-- Precomposition is left exact for functors with values in spaces. -/
theorem isLeftExact_pre_spaces {A B : SSet.{u + 1}} (i : A ⟶ B) :
    IsLeftExact ((pre i).app spaces.{u}) := by
  let : ((ihom A).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteLimits_presheaves B) _).2
    fun K _ t ht ↦ isLimitDiagram_functor_of_pointwise _ fun a ↦ ?_
  rw [Category.assoc, evalAtVertex_pre]
  exact (isLimitDiagram_functor_iff t fun a ↦
      (exists_limitDiagram_spaces _).imp fun _ h ↦ ⟨h.1, h.2.2⟩).1 ht _

/-- Let `r : E ⟶ A` be a left exact functor with a right adjoint `R` which is a section of `r` and
which takes values in the full subcategory `W`. If the restriction of `r` to `W` is a trivial Kan
fibration, then `W` is a left exact reflective subcategory of `E`. -/
theorem exists_isLeftExactReflection_of_section {A E : SSet.{u}} [A.Quasicategory] [E.Quasicategory]
    {W : ObjectProperty E.HomotopyCategory}
    (hW : ∀ {x y : E.HomotopyCategory}, (x ≅ y) → W x → W y) {r : E ⟶ A} {R : A ⟶ E}
    (hR : IsQuasicategoryLeftAdjoint r R) (hr : IsLeftExact r) (hfin : AdmitsFiniteColimits A.op)
    (hs : R ≫ r = 𝟙 A) (hRW : ∀ v, W (HomotopyCategory.mk (R.app (op ⦋0⦌) v)))
    (htriv : trivialKanFibrations ((fullSubcategory E W).ι ≫ r)) :
    ∃ η, IsLeftExactReflection W η := by
  let R' : A ⟶ (fullSubcategory E W : SSet.{u}) :=
    Subcomplex.lift R (range_le_fullSubcategory_of_vertices _ _ hRW)
  have hR' : R' ≫ (fullSubcategory E W).ι = R := Subcomplex.lift_ι _ _
  obtain ⟨hff, himage⟩ := isFullyFaithful_and_essentialImageProperty_of_section hW htriv
    (R' := R') (by rw [← Category.assoc, hR', hs])
  rw [hR'] at hff himage
  have hlex : IsLeftExact R := (isLeftExact_iff_preservesFiniteLimitDiagrams hfin R).2
    fun K _ t ht ↦ hR.isLimitDiagram_comp _ ht
  have h := hR.exists_isLeftExactReflection hff hr hlex
  rwa [himage] at h

private theorem exists_eq_mk {A C : SSet.{u}} (x : ((ihom A).obj C).HomotopyCategory) :
    ∃ F : A ⟶ C, x = HomotopyCategory.mk (functionSpaceVertexEquiv A C F) :=
  ⟨(functionSpaceVertexEquiv A C).symm (HomotopyCategory.objEquiv x), by
    rw [Equiv.apply_symm_apply]; rfl⟩

private theorem isIso_fullSubcategory_top_ι (D : SSet.{u}) : IsIso (fullSubcategory D ⊤).ι := by
  have : fullSubcategory D ⊤ = ⊤ := by
    ext d x
    exact iff_of_true ((mem_fullSubcategory_obj _ _).2 fun _ ↦ trivial) trivial
  rw [this]
  infer_instance

variable {Q : Type (u + 1)} [PartialOrder Q]

private theorem trivialKanFibrations_restriction_posetCone [Small.{u} Q] (T : Q → Prop) :
    trivialKanFibrations
      ((fullSubcategory _ (coneLimitObjects (fun x : Q ↦ posetCone T x) spaces.{u})).ι ≫
        (pre (fullSubcategory (nerve Qᵒᵖ) (posetObjProp T)).ι).app spaces.{u}) := by
  let B := nerve Qᵒᵖ
  let : FunctorToTypes.Small.{u} B := small_nerve_op
  let A := (fullSubcategory B (posetObjProp T) : SSet.{u + 1})
  let i : A ⟶ B := (fullSubcategory B (posetObjProp T)).ι
  let r := (pre i).app spaces.{u}
  let W := coneLimitObjects (fun x : Q ↦ posetCone T x) spaces.{u}
  have := isIso_fullSubcategory_top_ι ((ihom A).obj spaces.{u})
  let s : (fullSubcategory _ W : SSet.{u + 1}) ⟶ (fullSubcategory ((ihom A).obj spaces.{u}) ⊤) :=
    (fullSubcategory _ W).ι ≫ r ≫ inv (fullSubcategory _ ⊤).ι
  have h : trivialKanFibrations s :=
    trivialKanFibrations_restriction_of_isPointwiseRightKan (Iso.refl A) (Category.id_comp _)
      (L := W) (M := ⊤) (fun F ↦ ?_) (fun F₀ _ x ↦ ?_) (by
        rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  · have : s ≫ (fullSubcategory _ ⊤).ι = (fullSubcategory _ W).ι ≫ r := by simp [s]
    rw [← this]
    exact trivialKanFibrations.comp_mem _ _ h (trivialKanFibrations.of_isIso _)
  · refine (coneLimitObjects_mk _ F).trans (Iff.trans ?_ (and_iff_left trivial).symm)
    refine Iff.trans ?_ (isPointwiseRightKan_posetObjProp_iff T F).symm
    refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
    by_cases hx : T x
    · exact isLimitDiagram_posetCone_of_mem F hx
    · exact h x hx
  · have := small_rightCommaLink (posetObjProp T) x
    exact (@exists_limitDiagram_spaces _ this _).imp fun _ h ↦ ⟨h.1, h.2.2⟩

/-- **Right Kan extended presheaves.** Let `T` be a subset of a small partially ordered set `Q`. The
presheaves of spaces on `Q` which are the right Kan extensions of their restrictions to `T` are a
left exact reflective subcategory of all presheaves. -/
theorem exists_isLeftExactReflection_posetCone [Small.{u} Q] (T : Q → Prop) :
    ∃ η, IsLeftExactReflection (coneLimitObjects (fun x : Q ↦ posetCone T x) spaces.{u}) η := by
  let B := nerve Qᵒᵖ
  let : FunctorToTypes.Small.{u} B := small_nerve_op
  let A := (fullSubcategory B (posetObjProp T) : SSet.{u + 1})
  let i : A ⟶ B := (fullSubcategory B (posetObjProp T)).ι
  let r := (pre i).app spaces.{u}
  let : ((ihom A).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨R, hR, hs, hp⟩ := exists_rightKanSection (X := spaces.{u}) (posetObjProp T)
    fun {_} _ d ↦ exists_colimitDiagram_spaces_op d
  refine exists_isLeftExactReflection_of_section (fun e ↦ coneLimitObjects_of_iso _ e) hR
    (isLeftExact_pre_spaces i) (admitsFiniteLimits_presheaves A) hs (fun v ↦ ?_)
    (trivialKanFibrations_restriction_posetCone T)
  intro x
  exact (isLimitDiagram_inducedRightCommaCone_iff_posetCone T _ x).1 (hp v (posetOpVertex x))

/-- **Presheaves on a colocalization.** Let `s : Q →o P` be a monotone map of small partially
ordered sets which has a right adjoint `a` with `s ∘ a = id`. Suppose that for every `p` in `P` the
set of all `q` with `p ≤ s q` is directed downwards. The presheaves of spaces `G` on `Q` for which
all values `G(a (s q))` are the limits of the values `G(q')` over all `q' ≤ q` are a left exact
reflective subcategory of all presheaves. They are the presheaves equivalent to a presheaf that is
pulled back from `P`. -/
theorem exists_isLeftExactReflection_of_galoisInsertion {P : Type (u + 1)} [PartialOrder P]
    [Small.{u} P] [Small.{u} Q] {s : Q →o P} {a : P →o Q} (h : GaloisConnection s a)
    (hs : ∀ x, s (a x) = x)
    (hdir : ∀ p q₁ q₂, p ≤ s q₁ → p ≤ s q₂ → ∃ q, q ≤ q₁ ∧ q ≤ q₂ ∧ p ≤ s q) :
    ∃ η, IsLeftExactReflection
      (coneLimitObjects (fun x : Q ↦ posetCone (· ≤ x) (a (s x))) spaces.{u}) η := by
  let : ((ihom (nerve Pᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve Qᵒᵖ)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨L, hL, hlex⟩ := exists_leftAdjoint_pre_nerveMap_op s (fun p ↦ ⟨a p, (hs p).ge⟩) hdir
  have himage : essentialImageProperty ((pre (nerveMap s.monotone.functor.op)).app spaces.{u}) =
      coneLimitObjects (fun x : Q ↦ posetCone (· ≤ x) (a (s x))) spaces.{u} := by
    ext x
    obtain ⟨G, rfl⟩ := exists_eq_mk x
    constructor
    · rintro ⟨y, ⟨e⟩⟩
      obtain ⟨F, rfl⟩ := exists_eq_mk y
      refine coneLimitObjects_of_iso _ e ?_
      refine (congrArg (fun z ↦ coneLimitObjects _ _ (HomotopyCategory.mk z))
        (functionSpaceVertexEquiv_pre _ F)).mpr ((coneLimitObjects_mk _ _).2 fun x ↦ ?_)
      refine isLimitDiagram_posetCone_of_monotone s F (fun b hb ↦ ?_)
        fun b _ q₁ _ q₂ _ h₁ _ hb₁ hb₂ ↦ ?_
      · exact ⟨x, h.le_u_l x, le_rfl, by rwa [hs] at hb⟩
      · obtain ⟨q, hq₁, hq₂, hq⟩ := hdir b q₁ q₂ hb₁ hb₂
        exact ⟨q, hq₁, hq₂, hq₁.trans h₁, hq⟩
    · intro hG
      replace hG := (coneLimitObjects_mk _ G).1 hG
      have hhom := areHomotopic_nerveMap_op_comp h G fun x ↦
        isIso_edge_of_isLimitDiagram_posetCone_le G (h.le_u_l x) (hG x)
      obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hhom
      refine ⟨HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        (nerveMap a.monotone.functor.op ≫ G)), ⟨?_⟩⟩
      have h' := functionSpaceVertexEquiv_pre (C := spaces.{u}) (nerveMap s.monotone.functor.op)
        (nerveMap a.monotone.functor.op ≫ G)
      exact eqToIso (congrArg
        (HomotopyCategory.mk (X := (ihom (nerve Qᵒᵖ)).obj spaces.{u})) h') ≪≫ e
  have h := hL.exists_isLeftExactReflection
    (isFullyFaithful_pre_nerveMap_op_of_galoisInsertion h hs _) hlex (isLeftExact_pre_spaces _)
  rwa [himage] at h

end

end HigherToposTheory
