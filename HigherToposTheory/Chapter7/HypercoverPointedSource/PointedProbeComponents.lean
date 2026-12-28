module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.CompactSphere
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter7.YonedaPathComponents

/-! The compact sphere test at an actual object of pointed spaces is
read by the ordinary pointed homotopy category, naturally on its legs. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

private abbrev PS := simplicialUndercategory onePointSpaceVertex.{u+1}
private abbrev PSup := (SSet.uliftFunctor.{u+3,u+2}).obj PS.{u}

private abbrev sphereYoneda (n : ℕ) :=
  printedCovariantYonedaRestriction (pointedSourceSphere.{u+1} n)

private abbrev sphereProbeObject (n : ℕ) : PSup.{u}.HomotopyCategory :=
  SSet.HomotopyCategory.mk (ULift.up (pointedSourceSphere.{u+1} n))

/-- The components of the exact compact test are corepresented in the
ordinary lifted pointed homotopy category by the same completed sphere. -/
def sphereProbeCorepresentable (n : ℕ) :
    (mapHomotopyCategory (sphereYoneda.{u} n) ⋙ spacesπ₀).CorepresentableBy
      (sphereProbeObject.{u} n) := by
  let : PS.{u}.Quasicategory := quasicategory_simplicialUndercategory _
  let : PSup.{u}.Quasicategory := (quasicategory_ulift_iff PS.{u}).2 inferInstance
  have h := nonempty_corepresentableBy_spacesπ₀_of_zigzag (sphereYoneda.{u} n)
    (ULift.up (pointedSourceSphere.{u+1} n))
    (zigzagSymm (printedCovariantYonedaRestriction_pointUnder_zigzag (pointedSourceSphere.{u+1} n)))
  exact h.some

end
end HigherToposTheory.HoyoisEquivalenceRecognition
