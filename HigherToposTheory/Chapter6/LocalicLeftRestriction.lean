module

public import HigherToposTheory.Chapter6.LocalicRestrictionComparison
public import HigherToposTheory.Chapter5.PresheafAmbient

import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter6.NTopoi
import all HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations

/-!
# The left adjoint form of HTT Lemma 6.4.5.5

The printed proof of [HTT Lemma 6.4.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=673)
reduces to the restriction map `θ : M ⟶ M'` between ∞-categories of left exact left adjoints
`𝒫(C) ⟶ Y` and `𝒫≤n-1(C) ⟶ τ≤n-1 Y` (`LocalicLeftRestrictionEquivalence`). It then argues with
the commutative triangle `ψ = ψ' ∘ θ`, where `ψ` and `ψ'` are composition with the Yoneda
embedding `j : C ⟶ 𝒫≤n-1(C) ⊆ 𝒫(C)`:

* `ψ` is fully faithful by Theorem 5.1.5.6;
* `ψ'` is fully faithful by Corollary 5.5.6.22 and Theorem 5.1.5.6;
* hence `θ` is fully faithful, and it is essentially surjective because every `f ∈ M'` gives a
  left exact functor `f ∘ j : C ⟶ Y` (Proposition 5.1.3.2), which extends to a left exact
  colimit-preserving functor `𝒫(C) ⟶ Y` by Theorem 5.1.5.6 and Proposition 6.1.5.2.

This file formalizes that argument. The two-out-of-three step and the essential surjectivity
argument are proved for any such triangle (`categoricalEquivalences_of_fullyFaithful_comp`). The
fully faithfulness of `ψ` is proved from Theorem 5.1.5.6, and essential surjectivity from
Theorem 5.1.5.6 and the adjoint functor theorem for ∞-topoi. Three inputs are explicit, named
hypotheses stating the printed results:

* `PresheafYonedaLeftExact`: HTT Proposition 5.1.3.2 for finite limits, for the ambient Yoneda
  embedding `yoneda C` (the Book proves 5.1.3.2 for the printed Yoneda embedding in its own
  universe, `isLimitDiagram_printedYoneda`);
* `PresheafLeftExactCriterion`: HTT Proposition 6.1.5.2, for an ∞-topos as target (an ∞-topos
  satisfies the Giraud axioms by HTT Theorem 6.1.0.6);
* `LocalicTruncatedYonedaFullyFaithful n`: the printed step "`ψ'` is fully faithful", i.e. the
  Yoneda embedding of a small `n`-category lands in `𝒫≤n-1(C)` and composition with it is fully
  faithful on left exact left adjoints `𝒫≤n-1(C) ⟶ τ≤n-1 Y`. The printed proof deduces this from
  Corollary 5.5.6.22 and Theorem 5.1.5.6.

## Main results

- `categoricalEquivalences_of_fullyFaithful_comp`: if `θ ≫ ψ' = ψ` with `ψ`, `ψ'` fully faithful
  and every `ψ' b` isomorphic to some `ψ a`, then `θ` is a categorical equivalence.
- `leftExactRestriction_comp_truncatedYonedaRestriction`: the triangle `ψ = ψ' ∘ θ`.
- `isFullyFaithful_leftExactLeftAdjointYonedaRestriction`: `ψ` is fully faithful.
- `localicLeftRestrictionEquivalence_of`, `localicRestrictionEquivalence_of`: HTT Lemma 6.4.5.5
  from the three named inputs.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Fully faithful maps -/

private theorem isFullyFaithful_comp' {X Y Z : SSet.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

private theorem isFullyFaithful_of_comp' {X Y Z : SSet.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hfg hg ⊢
  intro x y
  change IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl)
  let : IsIso (homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) :=
    hg _ _
  have h : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl ≫
      homotopyHomMap g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) := by
    rw [homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    exact hfg x y
  exact (isIso_comp_right_iff _ _).1 h

/-- **Two out of three for a triangle of fully faithful maps.** If `θ ≫ ψ' = ψ`, where `ψ` and
`ψ'` are fully faithful and every vertex `ψ' b` is isomorphic in the homotopy category to some
`ψ a`, then `θ` is a categorical equivalence. -/
theorem categoricalEquivalences_of_fullyFaithful_comp {A B Z : SSet.{w}} {θ : A ⟶ B}
    {ψ : A ⟶ Z} {ψ' : B ⟶ Z} (h : θ ≫ ψ' = ψ) (hψ : SimplicialMap.IsFullyFaithful ψ)
    (hψ' : SimplicialMap.IsFullyFaithful ψ')
    (hess : ∀ b : B _⦋0⦌, ∃ a : A _⦋0⦌,
      Nonempty (HomotopyCategory.mk (ψ.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk (ψ'.app (op ⦋0⦌) b))) :
    categoricalEquivalences θ := by
  have hθ : SimplicialMap.IsFullyFaithful θ := isFullyFaithful_of_comp' (h ▸ hψ) hψ'
  refine SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hθ, ⟨fun z ↦ ?_⟩⟩)
  obtain ⟨ff⟩ := hψ'.ordinary
  induction z using HomotopyCategory.rec with
  | mk b =>
    obtain ⟨a, ⟨e⟩⟩ := hess b
    have h1 : (mapHomotopyCategory ψ').obj ((mapHomotopyCategory θ).obj (HomotopyCategory.mk a)) =
        HomotopyCategory.mk (ψ.app (op ⦋0⦌) a) := by
      rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, ← h]
      rfl
    have h2 : (mapHomotopyCategory ψ').obj (HomotopyCategory.mk b) =
        HomotopyCategory.mk (ψ'.app (op ⦋0⦌) b) := mapHomotopyCategory_obj_mk _ _
    exact ⟨_, ⟨ff.preimageIso (eqToIso h1 ≪≫ e ≪≫ eqToIso h2.symm)⟩⟩

/-! ### The triangle `ψ = ψ' ∘ θ` -/

section Triangle

variable {P Y K : SSet.{w}} [P.Quasicategory] [Y.Quasicategory]

/-- **The map `ψ'` of the printed proof of HTT Lemma 6.4.5.5**: composition of left exact left
adjoints `τ≤k P ⟶ τ≤k Y` with a map `j' : K ⟶ τ≤k P`. -/
@[expose] def truncatedYonedaRestriction (k : ℤ) (j' : K ⟶ (truncatedObjects k P : SSet)) :
    (funLeftWith (fun f : (truncatedObjects k P : SSet) ⟶ (truncatedObjects k Y : SSet) ↦
      IsLeftExact f) : SSet) ⟶ (ihom K).obj (truncatedObjects k Y : SSet) :=
  (funLeftWith _).ι ≫ (pre j').app _

/-- **The triangle `ψ = ψ' ∘ θ`** of the printed proof of HTT Lemma 6.4.5.5, after including
`τ≤k Y` into `Y`. -/
theorem leftExactRestriction_comp_truncatedYonedaRestriction (hP : AdmitsFiniteColimits P.op)
    (hY : AdmitsFiniteColimits Y.op) (k : ℤ) {j : K ⟶ P} {j' : K ⟶ (truncatedObjects k P : SSet)}
    (hj : j' ≫ (truncatedObjects k P).ι = j) :
    leftExactRestriction hP hY k ≫ truncatedYonedaRestriction k j' ≫
        (ihom K).map (truncatedObjects k Y).ι =
      (funLeftWith (fun f : P ⟶ Y ↦ IsLeftExact f)).ι ≫ (pre j).app Y := by
  subst hj
  have e₁ : leftExactRestriction hP hY k ≫ (funLeftWith (fun f : (truncatedObjects k P : SSet) ⟶
      (truncatedObjects k Y : SSet) ↦ IsLeftExact f)).ι =
      fullRestriction _ _ (funLeftWith (fun f : P ⟶ Y ↦ IsLeftExact f))
        (fun x c hc ↦ (truncationRestrictionData hP hY k).left _
          ((mem_funLeftWith_iff _ _).1 x.property).2 c hc) := by
    unfold leftExactRestriction resLeft
    exact Subcomplex.lift_ι _ _
  unfold truncatedYonedaRestriction
  rw [Category.assoc, ← (pre j').naturality, ← Category.assoc, ← Category.assoc, e₁,
    Category.assoc, ← Category.assoc _ _ ((pre j').app Y), fullRestriction_spec, Category.assoc,
    pre_map, NatTrans.comp_app]

end Triangle

/-! ### The map `ψ` -/

section Presheaves

variable (C : SSet.{u}) [C.Quasicategory] (Y : SSet.{max (u + 1) v}) [Y.Quasicategory]

/-- Left adjoints out of presheaves preserve small colimits, so `M` lies in the
colimit-preserving functors. -/
private def leftExactLeftAdjointToColimitPreserving :
    (funLeftWith (fun f : PresheafAmbient.presheaves.{u, v} C ⟶ Y ↦ IsLeftExact f) : SSet) ⟶
      (PresheafAmbient.colimitPreservingFunctors.{u, v} C Y : SSet) :=
  Subcomplex.lift (funLeftWith _).ι
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨⟨g, hg⟩, -⟩ := (mem_funLeftWith_iff _ _).1 x.property
      change PresheafAmbient.PreservesSmallColimits.{u}
        ((functionSpaceVertexEquiv _ _).symm x.val)
      rw [← functorSimplicialSetVertexEquiv_eq_symm]
      intro K _ q hq
      exact hg.isColimitDiagram_comp q hq)

omit [C.Quasicategory] [Y.Quasicategory] in
private theorem leftExactLeftAdjointToColimitPreserving_ι :
    leftExactLeftAdjointToColimitPreserving C Y ≫
        (PresheafAmbient.colimitPreservingFunctors.{u, v} C Y).ι =
      (funLeftWith (fun f : PresheafAmbient.presheaves.{u, v} C ⟶ Y ↦ IsLeftExact f)).ι :=
  Subcomplex.lift_ι _ _

omit [C.Quasicategory] in
/-- **`ψ` is fully faithful** (HTT Theorem 5.1.5.6): composition with the Yoneda embedding, on left
exact left adjoints `𝒫(C) ⟶ Y`, for `Y` with small colimits. -/
theorem isFullyFaithful_leftExactLeftAdjointYonedaRestriction
    (hY : PresheafAmbient.AdmitsSmallColimits.{u} Y) :
    SimplicialMap.IsFullyFaithful
      ((funLeftWith (fun f : PresheafAmbient.presheaves.{u, v} C ⟶ Y ↦ IsLeftExact f)).ι ≫
        (pre (PresheafAmbient.yoneda.{u, v} C)).app Y) := by
  let : (functorSimplicialSet (PresheafAmbient.presheaves.{u, v} C) Y).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have e : (funLeftWith (fun f : PresheafAmbient.presheaves.{u, v} C ⟶ Y ↦ IsLeftExact f)).ι ≫
      (pre (PresheafAmbient.yoneda.{u, v} C)).app Y =
      leftExactLeftAdjointToColimitPreserving C Y ≫ PresheafAmbient.yonedaRestriction C Y := by
    unfold PresheafAmbient.yonedaRestriction
    rw [← Category.assoc, leftExactLeftAdjointToColimitPreserving_ι]
  rw [e]
  refine isFullyFaithful_comp' ?_ ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (PresheafAmbient.categoricalEquivalences_yonedaRestriction C hY))).1
  apply isFullyFaithful_of_comp' (g := (PresheafAmbient.colimitPreservingFunctors.{u, v} C Y).ι)
  · rw [leftExactLeftAdjointToColimitPreserving_ι]
    exact isFullyFaithful_fullSubcategory_ι _
  · exact isFullyFaithful_fullSubcategory_ι _

end Presheaves

/-! ### The named inputs -/

set_option linter.checkUnivs false in
/-- **HTT Proposition 5.1.3.2, for finite limits and the ambient Yoneda embedding.** If a small
∞-category `C` admits finite limits, then the Yoneda embedding `j : C ⟶ 𝒫(C)` is left exact. The
Book proves 5.1.3.2 for the printed Yoneda embedding (`isLimitDiagram_printedYoneda`); this is its
transport to the ambient universe used by `PresheafAmbient`. -/
@[expose] def PresheafYonedaLeftExact : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], AdmitsFiniteColimits C.op →
    IsLeftExact (PresheafAmbient.yoneda.{u, v} C)

set_option linter.checkUnivs false in
/-- **HTT Proposition 6.1.5.2, for ∞-topoi.** Let `C` be a small ∞-category which admits finite
limits, let `Y` be an ∞-topos and let `F : 𝒫(C) ⟶ Y` preserve small colimits. If `F ∘ j` is left
exact, then `F` is left exact. The printed statement assumes the Giraud axioms of HTT
Theorem 6.1.0.6 for the target, which every ∞-topos satisfies. -/
@[expose] def PresheafLeftExactCriterion : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], AdmitsFiniteColimits C.op →
    ∀ (Y : SSet.{max (u + 1) v}), IsInfinityTopos.{u, v} Y →
      ∀ F : PresheafAmbient.presheaves.{u, v} C ⟶ Y, PresheafAmbient.PreservesSmallColimits.{u} F →
        IsLeftExact (PresheafAmbient.yoneda.{u, v} C ≫ F) → IsLeftExact F

set_option linter.checkUnivs false in
/-- **The printed step "`ψ'` is fully faithful"** of the proof of HTT Lemma 6.4.5.5. Let `C` be a
small `n`-category which admits finite limits and let `Y` be an ∞-topos. Then the Yoneda embedding
`j : C ⟶ 𝒫(C)` factors through `𝒫≤n-1(C)`, and composition with it is fully faithful on left exact
left adjoints `𝒫≤n-1(C) ⟶ τ≤n-1 Y`. The printed proof deduces this from HTT Corollary 5.5.6.22
(precomposition with the truncation `𝒫(C) ⟶ 𝒫≤n-1(C)` is an equivalence on left adjoints into
`τ≤n-1 Y`) and HTT Theorem 5.1.5.6. -/
@[expose] def LocalicTruncatedYonedaFullyFaithful (n : ℕ) : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsNCategory n C → AdmitsFiniteColimits C.op →
    ∀ (Y : SSet.{max (u + 1) v}) (hY : IsInfinityTopos.{u, v} Y),
      letI : Y.Quasicategory := hY.quasicategory
      ∃ j' : PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C) ⟶
          (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C) : SSet),
        j' ≫ (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, v} C)).ι =
            PresheafAmbient.yoneda.{u, v} C ∧
          SimplicialMap.IsFullyFaithful (truncatedYonedaRestriction (Y := Y) ((n : ℤ) - 1) j')

/-! ### HTT Lemma 6.4.5.5 from the named inputs -/

/-- **HTT Lemma 6.4.5.5, left adjoint form**, from HTT Proposition 5.1.3.2 (ambient form),
HTT Proposition 6.1.5.2 (for ∞-topoi) and the printed step "`ψ'` is fully faithful". -/
theorem localicLeftRestrictionEquivalence_of {n : ℕ} (h₁ : PresheafYonedaLeftExact.{u, v})
    (h₂ : PresheafLeftExactCriterion.{u, v}) (h₃ : LocalicTruncatedYonedaFullyFaithful.{u, v} n) :
    LocalicLeftRestrictionEquivalence.{u, v} n := by
  intro C _ hC hCl Y hY
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨j', hj', hψ'⟩ := h₃ C hC hCl Y hY
  let P := PresheafAmbient.presheaves.{u, v} C
  let K := PresheafAmbient.ambientLift.{u, v}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C)
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : K.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let k : ℤ := (n : ℤ) - 1
  have hP := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  have hYl := hY.admitsFiniteColimits_op
  have hK : AdmitsFiniteColimits K.op := by
    let : C.op.Quasicategory := quasicategory_op
    let : (SSet.uliftFunctor.{u + 1, u}.obj C.op).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    exact admitsFiniteColimits_uliftFunctor (admitsFiniteColimits_uliftFunctor hCl)
  have hj'lex : IsLeftExact j' := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams hK j').2 fun L hL q hq ↦ ?_
    apply IsLimitDiagram.isLimitDiagram_truncatedObjects
    rw [Category.assoc, hj']
    exact (h₁ C hCl).isLimitDiagram_postcomp hL hq
  refine categoricalEquivalences_of_fullyFaithful_comp
    (leftExactRestriction_comp_truncatedYonedaRestriction hP hYl k hj')
    (isFullyFaithful_leftExactLeftAdjointYonedaRestriction C Y hY.admitsSmallColimits)
    (isFullyFaithful_comp' hψ' (isFullyFaithful_ihom_map (isFullyFaithful_fullSubcategory_ι _)))
    fun b ↦ ?_
  -- The vertex `b` is a left exact left adjoint `f : τ≤k P ⟶ τ≤k Y`.
  let f := (functionSpaceVertexEquiv _ _).symm b.val
  obtain ⟨-, hf⟩ := (mem_funLeftWith_iff _ _).1 b.property
  rw [functorSimplicialSetVertexEquiv_eq_symm] at hf
  have hb : b.val = functionSpaceVertexEquiv _ _ f := (Equiv.apply_symm_apply _ _).symm
  let g := j' ≫ f ≫ (truncatedObjects k Y).ι
  have hg : IsLeftExact g :=
    hj'lex.comp (hf.comp (isLeftExact_truncatedObjects_ι hYl k))
  have hψ'b : (truncatedYonedaRestriction k j' ≫ (ihom K).map (truncatedObjects k Y).ι).app
      (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ g := by
    change ((ihom K).map (truncatedObjects k Y).ι).app (op ⦋0⦌)
      (((pre j').app _).app (op ⦋0⦌) b.val) = _
    rw [hb, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_post, Category.assoc]
  -- Extend `g` to a colimit-preserving functor `F : 𝒫(C) ⟶ Y` (HTT Theorem 5.1.5.6).
  have hEq := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (PresheafAmbient.categoricalEquivalences_yonedaRestriction C hY.admitsSmallColimits))
  obtain ⟨G, ⟨e⟩⟩ := hEq.2.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ g))
  induction G using HomotopyCategory.rec with
  | mk x =>
    let F := (functionSpaceVertexEquiv _ _).symm x.val
    have hF : PresheafAmbient.PreservesSmallColimits.{u} F :=
      (mem_fullSubcategory_obj_zero _ _).1 x.property
    have hR : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction C Y)).obj
        (HomotopyCategory.mk x) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u, v} C ≫ F)) := by
      rw [mapHomotopyCategory_obj_mk]
      unfold PresheafAmbient.yonedaRestriction
      change HomotopyCategory.mk (((pre (PresheafAmbient.yoneda.{u, v} C)).app Y).app (op ⦋0⦌)
        x.val) = _
      rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    have e' : HomotopyCategory.mk
        (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u, v} C ≫ F)) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ g) := eqToIso hR.symm ≪≫ e
    have hh : AreHomotopic g (PresheafAmbient.yoneda.{u, v} C ≫ F) := by
      refine ⟨?_⟩
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact e'.symm
    have hFlex : IsLeftExact F :=
      h₂ C hCl Y hY F hF (hg.of_areHomotopic_of_admitsFiniteColimits hK hh)
    obtain ⟨G, hG⟩ := IsInfinityTopos.exists_rightAdjoint (isInfinityTopos_presheaves' C) hY hF
    let a : (funLeftWith (fun f : P ⟶ Y ↦ IsLeftExact f) : SSet) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv _ _ F, (mem_funLeftWith_iff _ _).2 (by
        rw [functorSimplicialSetVertexEquiv_eq_symm, Equiv.symm_apply_apply]
        exact ⟨⟨G, hG⟩, hFlex⟩)⟩
    refine ⟨a, ⟨eqToIso ?_ ≪≫ e' ≪≫ eqToIso (congrArg HomotopyCategory.mk hψ'b).symm⟩⟩
    change HomotopyCategory.mk (((pre (PresheafAmbient.yoneda.{u, v} C)).app Y).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ F)) = _
    rw [functionSpaceVertexEquiv_pre]

/-- **HTT Lemma 6.4.5.5, conditional form**: from HTT Proposition 5.1.3.2 (ambient form),
HTT Proposition 6.1.5.2 (for ∞-topoi) and the printed step "`ψ'` is fully faithful". -/
theorem localicRestrictionEquivalence_of {n : ℕ} (h₁ : PresheafYonedaLeftExact.{u, v})
    (h₂ : PresheafLeftExactCriterion.{u, v}) (h₃ : LocalicTruncatedYonedaFullyFaithful.{u, v} n) :
    LocalicRestrictionEquivalence.{u, v} n :=
  localicRestrictionEquivalence_of_left (localicLeftRestrictionEquivalence_of h₁ h₂ h₃)

end

end HigherToposTheory
