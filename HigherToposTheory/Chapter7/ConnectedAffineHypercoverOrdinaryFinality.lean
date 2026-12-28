module

public import HigherToposTheory.Chapter7.ConnectedAffineHypercoverInitiality
public import HigherToposTheory.Chapter4.CofinalHomotopyCategory
import HigherToposTheory.Chapter4.CofinalPushouts

/-!
# Ordinary finality for the opposite coherent étale split index

Taking homotopy categories of the opposite simplicial indices gives an ordinary
final functor. Both ordinary categories come from the original coherent split
index of the small étale site and its connected affine full subcomplex.
-/

public section

open AlgebraicGeometry CategoryTheory SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.SmallEtaleLimitSite

open CoherentHypercoverIndex
open scoped HigherToposTheory.HypercoverExInfinity

universe u

/-- Connected affine stages give a final functor on ordinary homotopy categories after
reversing the original coherent split refinements. -/
theorem connectedAffineIndex_op_ordinary_final (X : Scheme.{u}) [IsLocallyNoetherian X] :
    (mapHomotopyCategory (SSet.opFunctor.map (connectedAffineIndex X).ι)).Final := by
  let : (IndexNerve (etaleSplitClass X)).op.Quasicategory := quasicategory_op
  exact IsCofinal.final_mapHomotopyCategory
    ((isLeftCofinal_iff_isCofinal_opFunctor _).1 (connectedAffineIndex_initial X))

end HigherToposTheory.SmallEtaleLimitSite
