module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictPointedMapReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedKanVertex
import all Examples.HypercoverShapeCoefficients

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverIndexExample

open HoyoisEquivalenceRecognition BifibrantSliceNerve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The strict arrow for Boolean negation recovers the literal change
from the false basepoint to the true basepoint. -/
example :
    let arrow := originalStrictPointedMap false true flip rfl
    (descendLiftedKanMap (Y := discreteKan Bool) (Z := discreteKan Bool) arrow.left).hom.app
      (op ⦋0⦌) false = true := by
  dsimp only
  change (descendLiftedKanMap (liftKanMap flip)).hom.app (op ⦋0⦌) false = true
  rw [descendLiftedKanMap_lift]
  rfl

/-- The strict chart at the moved point reads the original true pointing. -/
example :
    let f := pointHom (Y := discreteKan Bool) false ≫ flip
    SSet.const (X := Δ[0]) (strictVertex kPoint (strictKanPoint f)) ≫ pointedKanComparison =
      reversePoint (SSet.const (kanPointVertex (pointHom (Y := discreteKan Bool) true))) := by
  have h : pointHom (Y := discreteKan Bool) false ≫ flip = pointHom (Y := discreteKan Bool) true := by
    apply ObjectProperty.hom_ext
    exact SSet.const_comp false flip.hom
  dsimp only
  rw [h]
  exact originalPointedKanComparison_vertex _

end HigherToposTheory.HypercoverIndexExample
