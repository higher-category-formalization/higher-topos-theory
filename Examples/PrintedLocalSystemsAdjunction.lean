module

import HigherToposTheory.Chapter7.ToposShape.PrintedLocalSystemsAdjunction
import all Examples.PrintedLocalSystemsComparison

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.PrintedLocalSystemsComparison

/-- Use the classifier of the actual limit for the identity pro-space
also on the nonconstant point-to-two-point inclusion. -/
theorem exists_printedLimit_identity_finiteInclusion :
    ∃ (ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}))
      (_ : ClassifiesCartesianFibration (targetEval spaces.{0})
        (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)))
      (L : CofilteredRTopLimitCone (printedLocalSystemsDiagram (𝟙 spaces.{0}) ψ))
      (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{0})),
      W.sliceDiagram = (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop ∧
      AreHomotopic (liftedFiniteInclusion ≫ coherentLocalSystemsSliceFamily.sliceDiagram)
        (liftedFiniteInclusion ≫ (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop) ∧
      AreHomotopic (liftedFiniteInclusion ≫ spacesToProSpacesLifted ≫ coherentLocalSystemsFunctor)
        (liftedFiniteInclusion ≫ (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop) ∧
      Nonempty (HomotopyCategory.mk (coherentLocalSystemsFunctor.{0}.app (op ⦋0⦌)
        (ULift.up (proVertex (𝟙 _) isProSpace_id))) ≅ HomotopyCategory.mk L.apex) := by
  obtain ⟨ψ, hψ, L, hL⟩ := coherentLocalSystems_printedAdjunction.{0}.2 _ isProSpace_id
  obtain ⟨W, hW⟩ := exists_representableSliceArrowFamily_of_classifier hψ
  exact ⟨ψ, hψ, L, W, hW,
    (areHomotopic_coherentLocalSystemsSliceFamily_of_classifier hψ).comp_left liftedFiniteInclusion,
    (areHomotopic_coherentLocalSystems_representableSliceFunctor hψ).comp_left liftedFiniteInclusion, hL⟩

end Examples.PrintedLocalSystemsComparison
