module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter7.ToposShape.AlgebraicLocalSystemsProjection
public import Mathlib.Combinatorics.Quiver.Basic
import HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import HigherToposTheory.Chapter1.DiscreteSpaces

/-!
# Algebraic local systems on the represented two-point space

The original classifier is the left fibration of the functor represented by
the discrete two-point space. Its actual local-systems projection is algebraic.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.AlgebraicLocalSystemsProjection

open HigherToposTheory.ToposShape

noncomputable section

private def twoPoint : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan Bool)

/-- The specific functor `Map({0,1}, -)` representing the two-point pro-space. -/
def twoPointProSpace : spaces.{0} ⟶ spaces.{0} :=
  (functionSpaceVertexEquiv _ _).symm
    (spacesCorepresentableFamily.app (op ⦋0⦌) (opObjEquiv.symm twoPoint))

/-- The algebraic projection belongs to the limit of the actual classifier diagram
for the represented two-point space. -/
theorem exists_isAlgebraic_twoPointLocalSystemsProjection :
    ∃ (ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}))
      (_ : ClassifiesCartesianFibration (targetEval spaces.{0})
        (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)))
      (P : CofilteredRTopLimitCone (printedLocalSystemsDiagram twoPointProSpace ψ)),
      (overSpacesMorphism P.apex).IsAlgebraic := by
  apply exists_isAlgebraic_printedLocalSystemsProjection
  apply isProSpace_of_corepresentedInSmallSpaces (x := twoPoint)
  exact spacesCorepresentableFamily_corepresented (opObjEquiv.symm twoPoint)

end

end HigherToposTheory.Examples.AlgebraicLocalSystemsProjection
