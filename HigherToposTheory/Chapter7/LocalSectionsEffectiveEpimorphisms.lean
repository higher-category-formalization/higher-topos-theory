module

public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
public import HigherToposTheory.Chapter7.PosetConeCofinality
public import HigherToposTheory.Chapter7.SheafLimits

import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.LeftExactAt
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Local sections give effective epimorphisms of sheaves

Let `X` be a topological space, `Shv(X)` the infinity-category of sheaves of spaces on `X`
([HTT Definition 7.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=781)) and `t` a
final object of `Shv(X)`. A morphism `f : F ⟶ t` is an effective epimorphism (HTT §6.2.3) exactly
when every point of `X` has an open neighborhood `V` with `F(V)` nonempty. One direction is
`IsEffectiveEpimorphism.exists_nonempty_sheafSections_of_isFinal`. This file proves the other one.
It is the case `k = 0` of the claim, in the proof of
[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758) (printed
pp. 740–741), that a sheaf whose maps `∂Δᵏ ⟶ F(U)` extend locally is `n`-connective.

## Proof

Let `S` be the set of open subsets `V` with `F(V)` nonempty. It is closed under passing to smaller
open subsets and, by hypothesis, covers `X`.

1. *Every sheaf `G` is a pointwise right Kan extension of its restriction to `S`.* At an open subset
   `U`, the comma diagram is the diagram of `G` on the members of `S` contained in `U`. They form a
   covering sieve of `U`, so the sheaf condition says that `G(U)` is its limit.
2. *Restriction to `S` reflects colimits.* Restriction from pointwise right Kan extensions to the
   diagrams on `N(S)ᵒᵖ` that admit the comma limits is a trivial Kan fibration (dual of HTT
   Proposition 4.3.2.15), so it reflects colimits. Full subcategories reflect colimits as well, and
   by 1. `Shv(X)` is a full subcategory of the pointwise right Kan extensions.
3. *The Čech nerve is a simplicial resolution over each member of `S`.* Čech nerves exist in
   `Shv(X)` and are computed on sections, since limits of sheaves are. For `V` in `S` the map
   `F(V) ⟶ t(V)` goes from a nonempty space to a contractible one, so it is surjective on path
   components, and its Čech nerve is a simplicial resolution
   ([HTT Corollary 7.2.1.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741)).
4. Colimits in `Fun(N(S)ᵒᵖ, spaces)` are computed pointwise. By 3. the restriction of the Čech nerve
   of `f` to `S` is a colimit diagram, so by 2. the Čech nerve is a colimit diagram in `Shv(X)`.

## Main results

- `isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections` and
  `isEffectiveEpimorphism_iff_forall_exists_nonempty_sheafSections`: the criterion, and the
  characterization together with the converse.
  `isNConnective_zero_iff_forall_exists_nonempty_sheafSections` states it for `0`-connective
  morphisms.
- `IsSheaf.isPointwiseRightKanExtension` and `sheavesOfSpace_le_pointwiseRightExtensions`: step 1,
  for any coefficients.
- `isColimitDiagram_of_fullSubcategory` and `isColimitDiagram_of_fullSubcategory_le`: full
  subcategories reflect colimit diagrams.
- `exists_isCechNerveOf_of_hasZeroTruncationLimits` and `hasZeroTruncationLimits_sheavesOfSpace`:
  every morphism of `Shv(X)` has a Čech nerve.
- `IsCechNerveOf.isSimplicialResolution_comp_sheafEvaluation`: step 3.

## Universes

As in the other results on `Shv(X)` with coefficients `spaces.{u}`, the space `X` lies in
`Type (u + 1)` and need not be homeomorphic to a space in `Type u`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory
open HigherToposTheory.PointwiseKanExtension HigherToposTheory.GroupoidResolution
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Colimits in full subcategories -/

section FullSubcategory

variable {K C : SSet.{u}}

/-- A full subcategory reflects colimit diagrams. -/
theorem isColimitDiagram_of_fullSubcategory (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  exact HigherToposTheory.isColimitDiagram_of_fullSubcategory_inclusion P q hq

/-- A full subcategory `C⁰ ⊆ C` contained in a subcomplex `A` of `C` is a full subcategory of `A`,
so the inclusion `C⁰ ⊆ A` reflects colimit diagrams. -/
theorem isColimitDiagram_of_fullSubcategory_le [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {A : C.Subcomplex} [(A : SSet.{u}).Quasicategory]
    (h : fullSubcategory C P ≤ A)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}))
    (hq : IsColimitDiagram (q ≫ Subcomplex.homOfLE h)) : IsColimitDiagram q := by
  let P' : ObjectProperty (A : SSet.{u}).HomotopyCategory :=
    P.inverseImage (SSet.mapHomotopyCategory A.ι)
  let φ : (fullSubcategory C P : SSet.{u}) ⟶ (fullSubcategory (A : SSet.{u}) P' : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.homOfLE h)
      (range_le_fullSubcategory_of_vertices P' _ fun x ↦
        (mem_fullSubcategory_obj_zero P x.val).1 x.property)
  have hφ : φ ≫ (fullSubcategory (A : SSet.{u}) P').ι = Subcomplex.homOfLE h :=
    Subcomplex.lift_ι _ _
  let ψ : (fullSubcategory (A : SSet.{u}) P' : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}) :=
    Subcomplex.lift ((fullSubcategory (A : SSet.{u}) P').ι ≫ A.ι)
      (range_le_fullSubcategory_of_vertices P _ fun x ↦ by
        have hx := (mem_fullSubcategory_obj_zero P' x.val).1 x.property
        change P ((SSet.mapHomotopyCategory A.ι).obj _) at hx
        rwa [SSet.mapHomotopyCategory_obj_mk] at hx)
  have hψ : ψ ≫ (fullSubcategory C P).ι = (fullSubcategory (A : SSet.{u}) P').ι ≫ A.ι :=
    Subcomplex.lift_ι _ _
  have : IsIso φ := ⟨ψ, by
    apply (cancel_mono (fullSubcategory C P).ι).1
    rw [Category.assoc, hψ, ← Category.assoc, hφ, Subcomplex.homOfLE_ι, Category.id_comp], by
    apply (cancel_mono (fullSubcategory (A : SSet.{u}) P').ι).1
    apply (cancel_mono A.ι).1
    simp only [Category.assoc, hφ, Subcomplex.homOfLE_ι, Category.id_comp]
    exact hψ⟩
  have he : q ≫ Subcomplex.homOfLE h = (q ≫ φ) ≫ (fullSubcategory (A : SSet.{u}) P').ι := by
    rw [Category.assoc, hφ]
  rw [he] at hq
  have h₁ := isColimitDiagram_of_fullSubcategory P' (q ≫ φ) hq
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso φ) q).1 h₁

end FullSubcategory

/-! ### Sheaves are right Kan extensions from a covering lower set -/

section KanExtension

variable {X : Type u} [TopologicalSpace X] {C : SSet.{u}} [C.Quasicategory]

/-- Let `S` be a set of open subsets of `X` which is closed under passing to smaller open subsets
and covers `X`. Every sheaf is a pointwise right Kan extension of its restriction to `S`: at an
open subset `U`, the open subsets in `S` contained in `U` form a covering sieve of `U`. -/
theorem IsSheaf.isPointwiseRightKanExtension {S : Set (Opens X)} (hS : IsLowerSet S)
    (hcov : ∀ x : X, ∃ V ∈ S, x ∈ V) {F : nerve (Opens X)ᵒᵖ ⟶ C} (hF : IsSheaf F) :
    IsPointwiseRightKanExtension (posetObjProp (· ∈ S))
      ((fullSubcategory (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ S))).ι ≫ F) F := by
  rw [isPointwiseRightKanExtension_iff]
  refine ⟨rfl, fun x ↦ ?_⟩
  obtain ⟨T, rfl⟩ := nerveVertex_surjective x
  let U : Opens X := T.unop
  change IsLimitDiagram (inducedRightCommaCone _ F (posetOpVertex U))
  rw [isLimitDiagram_inducedRightCommaCone_iff_posetCone,
    isLimitDiagram_posetCone_congr (Q' := fun V ↦ V ∈ ({V | V ≤ U ∧ V ∈ S} : Set (Opens X)))
      fun V hV ↦ ⟨fun h ↦ ⟨hV, h⟩, fun h ↦ h.2⟩]
  refine hF U {V | V ≤ U ∧ V ∈ S}
    ⟨fun V W hWV hV ↦ ⟨hWV.trans hV.1, hS hWV hV.2⟩, fun V hV ↦ hV.1, fun x hx ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := hcov x
  exact Set.mem_iUnion₂.2 ⟨V ⊓ U, ⟨inf_le_right, hS inf_le_left hV⟩, hxV, hx⟩

/-- Under the same hypotheses, `Shv(X; C)` is contained in the full subcategory of
`Fun(N(Opens X)ᵒᵖ, C)` spanned by the pointwise right Kan extensions from `S`. -/
theorem sheavesOfSpace_le_pointwiseRightExtensions {S : Set (Opens X)} (hS : IsLowerSet S)
    (hcov : ∀ x : X, ∃ V ∈ S, x ∈ V) :
    sheavesOfSpace X C ≤ pointwiseRightExtensions (nerve (Opens X)ᵒᵖ) (posetObjProp (· ∈ S)) C := by
  intro d x hx
  rw [mem_fullSubcategory_obj] at hx ⊢
  exact fun v ↦ IsSheaf.isPointwiseRightKanExtension hS hcov (hx v)

end KanExtension

/-! ### Evaluation after restriction -/

/-- Evaluating the restriction of a diagram along `i : A ⟶ B` at a vertex `a` of `A` is evaluation
at `i(a)`. -/
theorem pre_app_comp_evalAtVertex {A B : SSet.{u}} (i : A ⟶ B) (a : A _⦋0⦌) (C : SSet.{u}) :
    (pre i).app C ≫ evalAtVertex a C = evalAtVertex (i.app (op ⦋0⦌) a) C := by
  have h := comp_evalAtVertex (i.app (op ⦋0⦌) a) (𝟙 ((ihom B).obj C))
  rw [Category.id_comp, uncurry_id_eq_ev] at h
  rw [comp_evalAtVertex, uncurry_pre, h, ← Category.assoc, lift_whiskerRight, SSet.const_comp]

/-! ### Čech nerves -/

/-- If `C` has the limits needed to extend from `N(Δ_+^{≤ 0})ᵒᵖ`, then every morphism of `C` has a
Čech nerve. -/
theorem exists_isCechNerveOf_of_hasZeroTruncationLimits {C : SSet.{u}} [C.Quasicategory]
    (hC : HasZeroTruncationLimits C) {c d : C _⦋0⦌} (f : SSet.Edge c d) :
    ∃ V : AugmentedSimplicialObjectIn C, IsCechNerveOf V f := by
  let i : (Δ[1] : SSet.{u}) ⟶ (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}) :=
    truncatedAugmentationEdgeMap
  have h3 : i ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι = augmentationEdgeMap :=
    Subcomplex.lift_ι _ _
  have : Mono i := by
    have : Mono (i ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι) := by
      rw [h3]
      exact mono_augmentationEdgeMap
    exact mono_of_mono i (truncatedAugmentedSimplexIndex.{u} 0).ι
  have : Epi i := epi_truncatedAugmentationEdgeMap
  have : IsIso i := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    exact ⟨(mono_iff_injective (i.app n)).1 inferInstance,
      (epi_iff_surjective (i.app n)).1 inferInstance⟩
  obtain ⟨V, hV, hCech⟩ := exists_cechNerve_of_zeroTruncationLimits hC
    (inv i ≫ SSet.yonedaEquiv.symm f.edge)
  refine ⟨V, hCech, ?_⟩
  have h2 : augmentationEdgeMap ≫ V = SSet.yonedaEquiv.symm f.edge := by
    rw [← h3, Category.assoc]
    change i ≫ truncatedAugmentedSimplexInclusion 0 ≫ V = _
    rw [hV, IsIso.hom_inv_id_assoc]
  have h4 := congrArg SSet.yonedaEquiv h2
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h4

/-! ### Sheaves of spaces -/

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- `Shv(X)` has the limits needed to build Čech nerves. -/
theorem hasZeroTruncationLimits_sheavesOfSpace :
    HasZeroTruncationLimits (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  hasZeroTruncationLimits_of_smallLimits fun K hK D ↦ by
    let : FunctorToTypes.Small.{u} K := fun d ↦ by
      have := hK d
      exact @small_lift (K.obj d) this
    obtain ⟨q, hq, hlim, -⟩ := exists_limitDiagram_sheavesOfSpace_spaces D
    exact ⟨q, hq, hlim⟩

/-- Let `F ⟶ t` be a morphism to a final sheaf, with Čech nerve `V`. On an open subset `U` where `F`
has a section, the sections of `V` over `U` form a simplicial resolution: they are a Čech nerve
of `F(U) ⟶ t(U)`, which is surjective on path components (HTT Corollary 7.2.1.15). -/
theorem IsCechNerveOf.isSimplicialResolution_comp_sheafEvaluation
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    {f : SSet.Edge F t}
    {V : AugmentedSimplicialObjectIn (sheavesOfSpace X spaces.{u} : SSet.{u + 1})}
    (hV : IsCechNerveOf V f) {U : Opens X} (hU : Nonempty ((sheafSections F U) _⦋0⦌)) :
    IsSimplicialResolution (V ≫ sheafEvaluation spaces.{u} U) := by
  let ev := sheafEvaluation spaces.{u} U
  have hle := isLeftExact_sheafEvaluation (X := X) admitsFiniteColimits_op_spaces U
  have hV' : IsCechNerveOf (V ≫ ev) (f.map ev) := by
    refine ⟨isCechNerve_comp_of_isLeftExactAt hV.1 (hle.isLeftExactAt _) (hle.isLeftExactAt _), ?_⟩
    change ev.app (op ⦋1⦌) (V.app (op ⦋1⦌) augmentationEdge) = ev.app (op ⦋1⦌) f.edge
    rw [hV.2]
  refine IsEffectiveEpimorphism.isSimplicialResolution ?_ hV'
  rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
  have hfin : IsFinal spaces.{u} (ev.app (op ⦋0⦌) t) :=
    (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht U
  have := subsingleton_π₀_of_isFinal_spaces hfin
  have hU' : Nonempty ((spaces.vertexEquiv (ev.app (op ⦋0⦌) F)).obj _⦋0⦌) := by
    rwa [show ev.app (op ⦋0⦌) F = sheafValue F U from sheafEvaluation_app_vertex F U]
  obtain ⟨a⟩ := hU'
  exact fun _ ↦ ⟨π₀.mk a, Subsingleton.elim _ _⟩

/-- **Local sections give an effective epimorphism.** Let `t` be a final object of `Shv(X)` and
`f : F ⟶ t` a morphism. If every point of `X` has an open neighborhood `V` on which the Kan complex
`F(V)` is nonempty, then `f` is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : SSet.Edge F t)
    (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty ((sheafSections F V) _⦋0⦌)) :
    IsEffectiveEpimorphism f := by
  obtain ⟨V, hV⟩ :=
    exists_isCechNerveOf_of_hasZeroTruncationLimits hasZeroTruncationLimits_sheavesOfSpace f
  refine ⟨V, hV, ?_⟩
  let S : Set (Opens X) := {W | Nonempty ((sheafSections F W) _⦋0⦌)}
  have hS : IsLowerSet S := fun _ _ hle hW ↦ nonempty_sheafSections_mono F hle hW
  have hcov : ∀ x : X, ∃ W ∈ S, x ∈ W := fun x ↦
    let ⟨W, hx, hW⟩ := h x
    ⟨W, hW, hx⟩
  let B := nerve (Opens X)ᵒᵖ
  let P := posetObjProp (· ∈ S)
  let C := spaces.{u}
  let : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (fullSubcategory B P : SSet.{u + 1})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hle : sheavesOfSpace X C ≤ pointwiseRightExtensions B P C :=
    sheavesOfSpace_le_pointwiseRightExtensions hS hcov
  have hr : SSet.categoricalEquivalences (pointwiseRightRestriction B P C) := by
    have hTriv := trivialKanFibrations_pointwiseRightRestriction B P C
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hTriv
  unfold IsSimplicialResolution
  rw [augmentedSimplicialObjectConeEquiv_apply]
  apply isColimitDiagram_of_fullSubcategory_le (sheafObjects X C) hle
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences hr]
  apply isColimitDiagram_of_fullSubcategory (commaLimitObjects B P C)
  have hR : Subcomplex.homOfLE hle ≫ pointwiseRightRestriction B P C ≫
      (commaLimitDiagrams B P C).ι =
        (sheavesOfSpace X C).ι ≫ (pre (fullSubcategory B P).ι).app C := by
    rw [pointwiseRightRestriction_ι, ← Category.assoc, Subcomplex.homOfLE_ι]
  simp only [Category.assoc]
  rw [hR]
  have hpt (s : (fullSubcategory B P : SSet.{u + 1}) _⦋0⦌) :
      IsColimitDiagram ((simplicialObjectAugmentationIso.hom ≫ V ≫ (sheavesOfSpace X C).ι ≫
        (pre (fullSubcategory B P).ι).app C) ≫ evalAtVertex s C) := by
    obtain ⟨T, hT⟩ := nerveVertex_surjective s.val
    have hs : T.unop ∈ S := by
      have hP := (mem_fullSubcategory_obj_zero P s.val).1 s.property
      rw [← hT] at hP
      exact hP
    have hev : (sheavesOfSpace X C).ι ≫ (pre (fullSubcategory B P).ι).app C ≫
        evalAtVertex s C = sheafEvaluation C T.unop := by
      rw [pre_app_comp_evalAtVertex]
      change _ ≫ evalAtVertex s.val C = _
      rw [← hT]
      rfl
    have hres := hV.isSimplicialResolution_comp_sheafEvaluation ht hs
    unfold IsSimplicialResolution at hres
    rw [augmentedSimplicialObjectConeEquiv_apply] at hres
    simp only [Category.assoc, hev]
    simpa only [Category.assoc] using hres
  exact (isColimitDiagram_functorSimplicialSet_iff _ fun s ↦
    ⟨_, (Category.assoc _ _ _).symm, hpt s⟩).2 hpt

/-- **Effective epimorphisms to the final sheaf.** A morphism `f : F ⟶ t` to a final object of
`Shv(X)` is an effective epimorphism exactly when every point of `X` has an open neighborhood `V`
on which `F(V)` is nonempty. -/
theorem isEffectiveEpimorphism_iff_forall_exists_nonempty_sheafSections
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : SSet.Edge F t) :
    IsEffectiveEpimorphism f ↔
      ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty ((sheafSections F V) _⦋0⦌) := by
  refine ⟨fun hf x ↦ ?_, isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections ht f⟩
  obtain ⟨V, hxV, -, hV⟩ :=
    hf.exists_nonempty_sheafSections_of_isFinal ht (U := ⊤) (Set.mem_univ x)
  exact ⟨V, hxV, hV⟩

/-- The same characterization for `0`-connective morphisms
([HTT Definition 6.5.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679)). -/
theorem isNConnective_zero_iff_forall_exists_nonempty_sheafSections
    {F t : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t)
    (f : SSet.Edge F t) :
    IsNConnective 0 f ↔
      ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty ((sheafSections F V) _⦋0⦌) :=
  (isNConnective_zero_iff f).trans
    (isEffectiveEpimorphism_iff_forall_exists_nonempty_sheafSections ht f)

end

end HigherToposTheory
