module

import HigherToposTheory.Chapter4.CoherentNerveAdjunctLift
import HigherToposTheory.Chapter2.OrdinaryCoherentBase

/-!
The coherent adjunct of the original map from the walking-span nerve
recovers the distinct vertices of the span.
-/

open CategoryTheory Limits SSet Opposite
open HigherToposTheory HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

namespace HigherToposTheory.Examples.CoherentNerveAdjunctLift

noncomputable section

private abbrev K := nerve WalkingSpan
private abbrev B := discreteSimplicialCategory (Cat.of WalkingSpan)

private def walkingSpanDiagram : (SSet.uliftFunctor.{0,0}).obj K ⟶ ObjectPresentation.nerve B :=
  (simplifyNerveLift K).hom ≫ nerveToDiscreteSimplicialNerve WalkingSpan

private abbrev vertex (j : WalkingSpan) := nerveEquiv.symm j

/-- The reconstructed simplex at the left endpoint has a different object
from the reconstructed simplex at the right endpoint. -/
theorem adjunct_distinguishes_endpoints :
    let z : SimplicialThickening (ULift.{0} (Fin 1)) := ⟨⟨0⟩⟩
    (((realizedSimplexMap K).app (op ⦋0⦌) (vertex .left)).comp SSet.{0}
      (coherentAdjunctLarge walkingSpanDiagram)).obj z ≠
      (((realizedSimplexMap K).app (op ⦋0⦌) (vertex .right)).comp SSet.{0}
        (coherentAdjunctLarge walkingSpanDiagram)).obj z := by
  dsimp only
  rw [realizedSimplexMap_comp_coherentAdjunctLarge walkingSpanDiagram (op ⦋0⦌) (vertex .left),
    realizedSimplexMap_comp_coherentAdjunctLarge walkingSpanDiagram (op ⦋0⦌) (vertex .right)]
  change WalkingSpan.left ≠ WalkingSpan.right
  intro h
  cases h

end

end HigherToposTheory.Examples.CoherentNerveAdjunctLift
