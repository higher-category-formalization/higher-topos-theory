module

import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import HigherToposTheory.Chapter7.CoveringDimensionSpheres

/-!
# Examples for topos-theoretic cell-like morphisms vs fiberwise trivial shape (HTT Warning 7.3.6.2)

Concrete positive and negative witnesses illustrating
`HigherToposTheory.CellLikeFiberVsToposComparison`:

1. **Positive witnesses**:
   - The nontrivial negation homeomorphism `Bool ≃ₜ Bool` is `IsToposCellLikeMap` and has
     `HasFiberwiseTrivialShape`.
   - The unit-interval reversal homeomorphism `I ≃ₜ I` (`t ↦ 1 - t`) and the projections
     `I × PUnit ⟶ I` and `I × I ⟶ I` are `IsToposCellLikeMap`, and their non-identity composite
     `I × I ⟶ I ⟶ I` is `IsToposCellLikeMap` via `IsToposCellLikeMap.comp` and has
     `HasFiberwiseTrivialShape`.
   - The abstract `IsToposCellLike` predicate instantiated on `Shv(ULift I)` with equivalences.
2. **Negative separation witnesses (fiberwise trivial shape ⇏ topos-theoretic cell-like)**:
   - Compact non-Hausdorff separation: `discreteToIndiscreteBool.{0}` has singleton trivial-shape
     fibers (and `IndiscreteBool.{0}` has `IrreducibleSpaceShape.shapeFunctor_eq_id` and
     `HasTrivialSheafShape`), yet fails `HasFullyFaithfulInverseImage` and `IsToposCellLikeMap`.
   - Hausdorff / metric separation: `discreteToUnitInterval` from discrete `I` to compact metric
     `I` has singleton trivial-shape fibers, yet fails `HasFullyFaithfulInverseImage`,
     `IsProperMap`, and `IsToposCellLikeMap`.
   - Proper non-surjective counterexample: the constant map `PUnit ⟶ I` at `0` is `IsProperMap`
     but fails both `HasFiberwiseTrivialShape` (empty fiber over `1`) and `IsToposCellLikeMap`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeFiberVsToposComparison SSet
open TopologicalSpace
open scoped Simplicial unitInterval

namespace Examples.CellLikeFiberVsToposComparison

/-- Nontrivial involution homeomorphism on discrete `Bool`. -/
def boolNotHomeomorph : Bool ≃ₜ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

theorem isToposCellLikeMap_boolNot :
    IsToposCellLikeMap (boolNotHomeomorph : C(Bool, Bool)) :=
  isToposCellLikeMap_of_homeomorph boolNotHomeomorph

theorem hasFiberwiseTrivialShape_boolNot :
    HasFiberwiseTrivialShape (boolNotHomeomorph : C(Bool, Bool)) :=
  isToposCellLikeMap_boolNot.hasFiberwiseTrivialShape

/-- Orientation-reversing homeomorphism `t ↦ 1 - t` on the unit interval `I`. -/
def unitIntervalSymmHomeomorph : I ≃ₜ I where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The projection `I × PUnit ⟶ I` is topos-theoretic cell-like. -/
theorem isToposCellLikeMap_unitInterval_fst_punit :
    IsToposCellLikeMap (ContinuousMap.fst : C(I × PUnit.{1}, I)) :=
  isToposCellLikeMap_fst_punit I

/-- The square projection `I × I ⟶ I` is topos-theoretic cell-like. -/
theorem isToposCellLikeMap_squareProjection :
    IsToposCellLikeMap (ContinuousMap.fst : C(I × I, I)) :=
  isToposCellLikeMap_fst_of_trivialShape hasCoveringDimLE_one_unitInterval
    hasTrivialSheafShape_unitInterval

/-- Composition of two non-identity topos-theoretic cell-like maps: projecting `I × I ⟶ I` and
reversing `I ⟶ I`. -/
def reversedSquareProjection : C(I × I, I) :=
  (unitIntervalSymmHomeomorph : C(I, I)).comp ContinuousMap.fst

theorem isToposCellLikeMap_reversedSquareProjection :
    IsToposCellLikeMap reversedSquareProjection :=
  isToposCellLikeMap_squareProjection.comp
    (isToposCellLikeMap_of_homeomorph unitIntervalSymmHomeomorph)

theorem hasFiberwiseTrivialShape_reversedSquareProjection :
    HasFiberwiseTrivialShape reversedSquareProjection :=
  isToposCellLikeMap_reversedSquareProjection.hasFiberwiseTrivialShape

/-- Non-vacuous witness of abstract `IsToposCellLike` composition on `Shv(ULift I)` for the
composition-closed class of geometric equivalences. -/
example :
    let Proper : ∀ {A B : SSet.{1}}, GeometricMorphism.{0, 1} A B → Prop :=
      fun f ↦ SimplicialMap.IsCategoricalEquivalence f.pushforward
    let hY : IsInfinityTopos.{0, 1} (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) :=
      isInfinityTopos_sheavesOfSpace (ULift.{1} I)
    let idGM := GeometricMorphism.ofIso hY (Iso.refl _)
    IsToposCellLike Proper (idGM.comp idGM) := by
  intro Proper hY idGM
  have hComp : ∀ {A B C : SSet.{1}} (f : GeometricMorphism.{0, 1} A B)
      (g : GeometricMorphism.{0, 1} B C), Proper f → Proper g → Proper (f.comp g) :=
    fun _ _ hf hg ↦ hf.comp hg
  have hId : IsToposCellLike Proper idGM :=
    isToposCellLike_ofIso (fun _ h ↦ h) hY (Iso.refl _)
  exact hId.comp hComp hId

/-- Compact separation witness: `discreteToIndiscreteBool.{0}` has trivial-shape fibers and
irreducible target (with strictly identity open-sheaf shape functor via HTT Lemma 7.3.6.11), yet is
not topos-theoretic cell-like. -/
example :
    HasFiberwiseTrivialShape discreteToIndiscreteBool.{0} ∧
      IrreducibleSpaceShape.shapeFunctor IndiscreteBool.{0} = 𝟙 spaces.{0} ∧
      HasTrivialSheafShape (ULift.{1} IndiscreteBool.{0}) ∧
      ¬ HasFullyFaithfulInverseImage
          (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToIndiscreteBool.{0})) ∧
      ¬ IsToposCellLikeMap discreteToIndiscreteBool.{0} :=
  ⟨hasFiberwiseTrivialShape_discreteToIndiscreteBool.{0},
    IrreducibleSpaceShape.shapeFunctor_eq_id IndiscreteBool.{0},
    hasTrivialSheafShape_indiscreteBool.{0},
    not_hasFullyFaithfulInverseImage_discreteToIndiscreteBool.{0},
    not_isToposCellLikeMap_discreteToIndiscreteBool.{0}⟩

/-- Hausdorff / metric separation witness: `discreteToUnitInterval` has singleton trivial-shape
fibers, yet fails `HasFullyFaithfulInverseImage`, `IsProperMap`, and `IsToposCellLikeMap`. -/
example :
    HasFiberwiseTrivialShape discreteToUnitInterval ∧
      ¬ HasFullyFaithfulInverseImage
          (sheafGeometricMorphism (uliftContinuousMap.{0, 1} discreteToUnitInterval)) ∧
      ¬ IsProperMap discreteToUnitInterval ∧
      ¬ IsToposCellLikeMap discreteToUnitInterval :=
  ⟨hasFiberwiseTrivialShape_discreteToUnitInterval,
    not_hasFullyFaithfulInverseImage_discreteToUnitInterval,
    not_isProperMap_discreteToUnitInterval,
    not_isToposCellLikeMap_discreteToUnitInterval⟩

/-- A proper map that is not surjective (`0 : PUnit ⟶ I`) fails both `HasFiberwiseTrivialShape`
(its fiber over `1` is empty) and `IsToposCellLikeMap`. -/
def zeroPointInclusion : C(PUnit.{1}, I) := ⟨fun _ ↦ 0, continuous_const⟩

example :
    IsProperMap zeroPointInclusion ∧
      ¬ HasFiberwiseTrivialShape zeroPointInclusion ∧
      ¬ IsToposCellLikeMap zeroPointInclusion := by
  refine ⟨zeroPointInclusion.continuous.isProperMap, fun hfib ↦ ?_, fun hcl ↦ ?_⟩
  · obtain ⟨⟨⟨_, hx⟩⟩⟩ := (hfib 1).nonempty
    exact zero_ne_one hx
  · obtain ⟨⟨⟨_, hx⟩⟩⟩ := (hcl.hasFiberwiseTrivialShape 1).nonempty
    exact zero_ne_one hx

end Examples.CellLikeFiberVsToposComparison
