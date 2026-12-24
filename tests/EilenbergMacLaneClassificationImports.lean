module

import HigherToposTheory.Chapter7.EilenbergMacLaneClassification

/-! Narrow-import check for `HigherToposTheory.Chapter7.EilenbergMacLaneClassification` and
`HigherToposTheory.Chapter7.EilenbergMacLaneDelooping`. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace EilenbergMacLaneClassificationImportTests

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- From degree `3` on, the loop functor is an equivalence of the Eilenberg-MacLane objects of
degree `n + 3` with those of degree `n + 2`: both are the commutative group objects. -/
example (n : ℕ) :
    SimplicialMap.IsCategoricalEquivalence
      (eilenbergMacLaneLoop hX.connectivityAmbient (n + 2)) := by
  have := hX.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
  have h := hX.isCategoricalEquivalence_eilenbergMacLaneToCommGrp (n + 1)
  rw [eilenbergMacLaneToCommGrp_succ] at h
  exact (hX.isCategoricalEquivalence_eilenbergMacLaneToCommGrp n).of_postcomp h

/-- Pointed objects of the nerve of `Disc X` are the Eilenberg-MacLane objects of degree `0`. -/
example : SimplicialMap.IsCategoricalEquivalence
    (eilenbergMacLaneZeroToNerve hX.connectivityAmbient ≫ (nervePointedObjectsIso _).hom) :=
  hX.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve.comp (.of_isIso _)

end EilenbergMacLaneClassificationImportTests

/-! Resolve all public declaration names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.isCategoricalEquivalence_of_restrict_fullSubcategory,
  ``HigherToposTheory.isGroupObject_cechUnderlyingGroupoid_of_mem_pointedObjects,
  ``HigherToposTheory.pointedCechGroupObject,
  ``HigherToposTheory.pointedCechGroupObject_ι,
  ``HigherToposTheory.loopGroupObject,
  ``HigherToposTheory.loopGroupObject_forget,
  ``HigherToposTheory.loopObject,
  ``HigherToposTheory.iteratedLoopObject,
  ``HigherToposTheory.connectedPointedObjects_le_pointedObjects,
  ``HigherToposTheory.ConnectivityAmbient.isCategoricalEquivalence_loopGroupObject_connectedPointed,
  ``HigherToposTheory.eilenbergMacLaneObjects_succ_le_connectedPointedObjects,
  ``HigherToposTheory.yonedaEquiv_degree_loopGroupObject,
  ``HigherToposTheory.ConnectivityAmbient.loopGroupObject_mem_eilenbergMacLaneGroupObjects_iff,
  ``HigherToposTheory.eilenbergMacLaneLoopGroup,
  ``HigherToposTheory.eilenbergMacLaneLoopGroup_ι,
  ``HigherToposTheory.ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneLoopGroup,
  ``HigherToposTheory.ConnectivityAmbient.isGroupObject_eilenbergMacLaneObjects_iff,
  ``HigherToposTheory.groupObjectsEilenbergMacLaneComparison,
  ``HigherToposTheory.groupObjectsEilenbergMacLaneComparison_ι,
  ``HigherToposTheory.isIso_groupObjectsEilenbergMacLaneComparison,
  ``HigherToposTheory.eilenbergMacLaneToGroupObjects,
  ``HigherToposTheory.eilenbergMacLaneToGroupObjects_ι,
  ``HigherToposTheory.ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects,
  ``HigherToposTheory.eilenbergMacLaneToGroupObjects_evaluation,
  ``HigherToposTheory.quasicategory_eilenbergMacLaneObjects,
  ``HigherToposTheory.simplicialObjectEvaluation_eq_evalAtDegree,
  ``HigherToposTheory.eilenbergMacLaneLoop,
  ``HigherToposTheory.eilenbergMacLaneLoop_ι,
  ``HigherToposTheory.eilenbergMacLaneIteratedLoop,
  ``HigherToposTheory.eilenbergMacLaneIteratedLoop_ι,
  ``HigherToposTheory.ConnectivityAmbient.isEilenbergMacLaneObject_zero_iff,
  ``HigherToposTheory.eilenbergMacLaneZeroToPointed,
  ``HigherToposTheory.eilenbergMacLaneZeroToPointed_ι,
  ``HigherToposTheory.isIso_eilenbergMacLaneZeroToPointed,
  ``HigherToposTheory.truncatedObjectsZeroToNerve,
  ``HigherToposTheory.isCategoricalEquivalence_truncatedObjectsZeroToNerve,
  ``HigherToposTheory.eilenbergMacLaneZeroUnderlying,
  ``HigherToposTheory.eilenbergMacLaneZeroToPointed_target_ι,
  ``HigherToposTheory.eilenbergMacLaneZeroToNerve,
  ``HigherToposTheory.ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve,
  ``HigherToposTheory.eilenbergMacLaneZeroToNerve_forget,
  ``HigherToposTheory.groupObjectsForget_underlying,
  ``HigherToposTheory.eilenbergMacLaneLoopUnderlying,
  ``HigherToposTheory.eilenbergMacLaneLoopDiscrete,
  ``HigherToposTheory.eilenbergMacLaneLoopDiscrete_comp,
  ``HigherToposTheory.eilenbergMacLaneLoopDiscrete_ι,
  ``HigherToposTheory.eilenbergMacLaneLoopUnderlying_succ,
  ``HigherToposTheory.eilenbergMacLaneOneToGrp,
  ``HigherToposTheory.ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneOneToGrp,
  ``HigherToposTheory.areHomotopic_eilenbergMacLaneOneToGrp_forget,
  ``HigherToposTheory.eilenbergMacLaneToCommGrp,
  ``HigherToposTheory.eilenbergMacLaneToCommGrp_succ,
  ``HigherToposTheory.ConnectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToCommGrp,
  ``HigherToposTheory.areHomotopic_eilenbergMacLaneToCommGrp_zero_forget₂Grp,
  ``HigherToposTheory.areHomotopic_eilenbergMacLaneToCommGrp_forget,
  ``HigherToposTheory.ConnectivityAmbient.hasFiniteProducts_discreteObjectsCategory,
  ``HigherToposTheory.IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneToGroupObjects,
  ``HigherToposTheory.IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve,
  ``HigherToposTheory.IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneOneToGrp,
  ``HigherToposTheory.IsInfinityTopos.isCategoricalEquivalence_eilenbergMacLaneToCommGrp]
