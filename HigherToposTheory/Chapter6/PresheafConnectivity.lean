module

public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter6.CechNerveZeroTruncation
public import HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter5.Presheaves
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Pointwise connectivity tests in presheaves

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697)
(April 2017, printed p. 679). The effective epimorphism part of Definition
6.5.1.10 is detected on the original components: first form one Čech nerve
in presheaves and then evaluate its outgoing comma cones and its realization.
The augmentation edge is fixed, not just equivalent to the given edge.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.GroupoidResolution
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

/-- Small limits exist in functor categories with values in small spaces. -/
theorem exists_limitDiagram_functorSpaces {K S : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (d : K ⟶ functorSimplicialSet S spaces.{u}) :
    ∃ c : simplicialLeftCone K ⟶ functorSimplicialSet S spaces.{u},
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  apply exists_limitDiagram_functorSimplicialSet
  intro s
  obtain ⟨q, hq, -, hl⟩ := exists_limitDiagram_spaces (d ≫ evalAtVertex s spaces.{u})
  exact ⟨q, hq, hl⟩

/-- Evaluation preserves and detects all small limits of space-valued functors. -/
theorem isLimitDiagram_functorSpaces_iff {K S : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialLeftCone K ⟶ functorSimplicialSet S spaces.{u}) :
    IsLimitDiagram c ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ evalAtVertex s spaces.{u}) := by
  apply isLimitDiagram_functor_iff
  intro s
  obtain ⟨q, hq, -, hl⟩ := exists_limitDiagram_spaces (K := K)
    ((simplicialLeftConeDiagram.app K ≫ c) ≫ evalAtVertex s spaces.{u})
  exact ⟨q, hq, hl⟩

variable {C : SSet.{u}}

private abbrev index (C : SSet.{u}) := (SSet.uliftFunctor.{u + 1, u}).obj C.op

private def opLift (C : SSet.{u}) : C _⦋0⦌ ≃ (index C) _⦋0⦌ :=
  SSet.opObjEquiv.symm.trans Equiv.ulift.symm

/-- Presheaf evaluation at `x`, i.e. evaluation at the lift of `xᵒᵖ`. -/
def evaluation (x : C _⦋0⦌) : presheaves C ⟶ spaces.{u} :=
  evalAtVertex (opLift C x) spaces.{u}

/-- Evaluation agrees with application of the presheaf's classifying map. -/
theorem evaluation_vertex (x : C _⦋0⦌) (U : (presheaves C) _⦋0⦌) :
    (evaluation x).app (op ⦋0⦌) U =
      (vertexEquiv C U).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm x)) := by
  have h := eval_functionSpaceVertex (vertexEquiv C U) (opLift C x)
  change (evaluation x).app (op ⦋0⦌) ((vertexEquiv C).symm (vertexEquiv C U)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The actual outgoing comma limits in `P(C)` are detected on components. -/
theorem isCechNerve_iff (V : AugmentedSimplicialObjectIn (presheaves C)) :
    IsCechNerve V ↔ ∀ x : C _⦋0⦌, IsCechNerve (V ≫ evaluation x) := by
  unfold IsCechNerve IsPointwiseRightKan
  rw [forall_comm (α := C _⦋0⦌)]
  refine forall_congr' fun t ↦ ?_
  let K := PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty 0) t
  have : FunctorToTypes.Small.{u} K := fun d ↦
    @small_lift.{u + 1, u, 0} _ (small_zeroTruncationRightCommaLink t d)
  refine (isLimitDiagram_functorSpaces_iff (K := K) (S := index C) _).trans ?_
  refine Equiv.forall_congr (opLift C).symm fun s ↦ ?_
  unfold evaluation PointwiseKanExtension.inducedRightCommaCone
  rw [Equiv.apply_symm_apply]
  rfl

/-- Evaluation computes geometric realization on the original augmented diagram. -/
theorem isSimplicialResolution_iff (V : AugmentedSimplicialObjectIn (presheaves C)) :
    IsSimplicialResolution V ↔ ∀ x : C _⦋0⦌, IsSimplicialResolution (V ≫ evaluation x) := by
  unfold IsSimplicialResolution
  refine (isColimitDiagram_functorSpaces_iff (S := index C)
    (K := (simplexCategoryNerve.{u + 1}).op) _).trans ?_
  refine Equiv.forall_congr (opLift C).symm fun s ↦ ?_
  unfold evaluation
  rw [Equiv.apply_symm_apply, augmentedSimplicialObjectConeEquiv_apply,
    augmentedSimplicialObjectConeEquiv_apply]
  rfl

variable {a b : (presheaves C) _⦋0⦌} (f : Edge a b)

/-- Every presheaf edge admits a Čech nerve before evaluation. -/
theorem exists_cechNerveOf : ∃ V : AugmentedSimplicialObjectIn (presheaves C), IsCechNerveOf V f := by
  apply exists_cechNerveOf_of_zeroTruncationLimits _ f
  apply hasZeroTruncationLimits_of_smallLimits
  intro K hK d
  have : FunctorToTypes.Small.{u} K := fun i ↦ @small_lift.{u + 1, u, 0} _ (hK i)
  exact exists_limitDiagram_functorSpaces (S := index C) d

/-- In particular the evaluated Čech nerve has exactly the evaluated edge. -/
theorem isCechNerveOf_evaluation {V : AugmentedSimplicialObjectIn (presheaves C)}
    (hV : IsCechNerveOf V f) (x : C _⦋0⦌) :
    IsCechNerveOf (V ≫ evaluation x) (f.map (evaluation x)) :=
  ⟨(isCechNerve_iff V).1 hV.1 x, congrArg ((evaluation x).app (op ⦋1⦌)) hV.2⟩

/-- Effective epimorphisms in the original presheaf category are componentwise. -/
theorem isEffectiveEpimorphism_iff :
    IsEffectiveEpimorphism f ↔ ∀ x : C _⦋0⦌, IsEffectiveEpimorphism (f.map (evaluation x)) := by
  obtain ⟨V, hV⟩ := exists_cechNerveOf f
  rw [hV.isEffectiveEpimorphism_iff, isSimplicialResolution_iff]
  exact forall_congr' fun x ↦ (isCechNerveOf_evaluation f hV x).isEffectiveEpimorphism_iff.symm

/-- HTT 6.5.3.10, presheaf detection in degree zero. -/
theorem isNConnective_zero_iff :
    IsNConnective 0 f ↔ ∀ x : C _⦋0⦌, IsNConnective 0 (f.map (evaluation x)) := by
  simp only [HigherToposTheory.isNConnective_zero_iff, isEffectiveEpimorphism_iff f]

end

end HigherToposTheory.presheaves
