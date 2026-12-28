module

import HigherToposTheory.Chapter7.ToposShape.PrintedLocalSystemsComparison
import all Examples.CofilteredSliceConeComparison

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.PrintedLocalSystemsComparison

private noncomputable def liftedFiniteInclusion : (Δ[1] : SSet.{2}) ⟶ spacesLifted.{0} :=
  (uliftStdIso.{1, 2} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{2, 1}).map
    (SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge)

/-- On the actual point-to-two-point inclusion, two choices of the original
slice classifier compare as arrows of topoi. -/
theorem areHomotopic_sliceFunctors_finiteInclusion
    {ψ₀ ψ₁ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2})}
    (h₀ : ClassifiesCartesianFibration (targetEval spaces.{0})
      (oppositeOfClassifier (ψ₀ ≫ LTop.{0}.ι)))
    (h₁ : ClassifiesCartesianFibration (targetEval spaces.{0})
      (oppositeOfClassifier (ψ₁ ≫ LTop.{0}.ι))) :
    AreHomotopic (liftedFiniteInclusion ≫ (SuppliedRepresentableSliceFunctor.ofLTop ψ₀).toRTop)
      (liftedFiniteInclusion ≫ (SuppliedRepresentableSliceFunctor.ofLTop ψ₁).toRTop) :=
  (areHomotopic_sliceFunctors_of_classifiesTargetEval h₀ h₁).comp_left liftedFiniteInclusion

end Examples.PrintedLocalSystemsComparison
