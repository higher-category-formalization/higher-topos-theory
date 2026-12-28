module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.PointedProbeComponents
import all HigherToposTheory.Chapter7.SpaceColimitComponents

/-! The compact test leg is ordinary postcomposition in the lifted
pointed homotopy category. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000

private abbrev pointedProbeHomEquiv (n : ℕ) (y : PSup.{u} _⦋0⦌) :=
  (sphereProbeCorepresentable.{u} n).homEquiv (Y := SSet.HomotopyCategory.mk y)

/-- Under the exact Yoneda component readback, a compact test cocone leg
is induced by the given pointed cocone leg. -/
theorem pointedProbeComponents_leg {D : SSet.{u+3}} [D.Quasicategory]
    (c : simplicialRightCone D ⟶ PSup.{u}) (n : ℕ) (j : D _⦋0⦌)
    (f : sphereProbeObject n ⟶ SSet.HomotopyCategory.mk ((colimitConeDiagram c).app (op ⦋0⦌) j)) :
    (spaceComponentsCocone (K := D) (c ≫ sphereYoneda n)).ι.app (SSet.HomotopyCategory.mk j)
        (pointedProbeHomEquiv n ((colimitConeDiagram c).app (op ⦋0⦌) j) f) =
      pointedProbeHomEquiv n (colimitConeApex c) (f ≫ SSet.HomotopyCategory.homMk (colimitConeLeg c j)) := by
  let h := sphereYoneda.{u} n
  let e := colimitConeLeg c j
  have hLeg : colimitConeLeg (c ≫ h) j = e.map h := by
    apply Edge.ext
    rw [colimitConeLeg_edge, Edge.map_edge, colimitConeLeg_edge, ← SSet.yonedaEquiv_comp]
    exact congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm
  have hNat := (sphereProbeCorepresentable.{u} n).homEquiv_comp
    (SSet.HomotopyCategory.homMk e) f
  have hn : (mapHomotopyCategory h).map (SSet.HomotopyCategory.homMk e) =
      SSet.HomotopyCategory.homMk (e.map h) := mapHomotopyCategory_map_homMk h e
  change (spacesπ₀.map (SSet.HomotopyCategory.homMk (colimitConeLeg (c ≫ h) j)))
      (pointedProbeHomEquiv n ((colimitConeDiagram c).app (op ⦋0⦌) j) f) = _
  rw [hLeg]
  exact (congrArg (fun g => spacesπ₀.map g ((sphereProbeCorepresentable n).homEquiv f)) hn.symm).trans hNat.symm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
