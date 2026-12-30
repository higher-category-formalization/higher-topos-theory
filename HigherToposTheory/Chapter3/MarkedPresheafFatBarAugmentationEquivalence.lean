module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCylinderEndpoints
public import HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalCylinder
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

variable [ModelCategory MarkedSSet.{u}]
  (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
include hW

/-- The actual fat augmentation is an absolute Cartesian equivalence
at each original marked evaluation. -/
theorem absoluteCartesianEquivalences_markedFatBarAugmentation (x : B) :
    absoluteCartesianEquivalences ((evaluate x).map (markedFatBarAugmentation F)) :=
  absoluteCartesianEquivalences_of_sharpInterval_contraction hW
    ((evaluate x).map (markedFatBarAugmentation F)) (markedFatBarIdentity F x)
    (markedFatBarIdentity_augmentation F x) (markedFatBarCylinder F x)
    (markedFatBarCylinder_endpoint_zero F x) (markedFatBarCylinder_endpoint_one F x)

/-- The fat augmentation is an actual projective weak equivalence
with the original absolute Cartesian class. -/
theorem projectiveWeakEquivalences_markedFatBarAugmentation :
    projectiveWeakEquivalences B (markedFatBarAugmentation F) := by
  intro x
  change absoluteCartesianEquivalences ((evaluate x).map (markedFatBarAugmentation F))
  exact absoluteCartesianEquivalences_markedFatBarAugmentation F hW x

/-- The original fat-to-diagonal comparison is a projective weak
equivalence over the original marked augmentation. -/
theorem projectiveWeakEquivalences_markedFatBarToDiagonal :
    projectiveWeakEquivalences B (markedFatBarToDiagonal F) :=
  (projectiveWeakEquivalences B).of_postcomp _ _
    (projectiveWeakEquivalences_markedBarDiagonalDiagramAugmentation F hW)
    (markedFatBarToDiagonal_augmentation F ▸ projectiveWeakEquivalences_markedFatBarAugmentation F hW)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
