module

import all HigherToposTheory.Chapter6.BifibrantSliceNerveUniverse
import all HigherToposTheory.Chapter5.SimplicialModelUniverseTransport

/-! Transfer the checked relative-lift equation to the equal-universe
coherent nerve in which the tetrahedral boundary filler is applied. -/

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

private abbrev U := SSet.uliftFunctor.{u + 1, u}

variable {D : Type (u + 1)} [Category.{u} D] [EnrichedOrdinaryCategory SSet.{u} D]

private abbrev Hi := TransportEnrichment U.{u} D

attribute [local instance] liftEnrichedOrdinary

private theorem lift_completed_whiskers
    {a b c d : D} (r : a ⟶ b) (m : c ⟶ d)
    (γ : (Δ[1] : SSet.{u}) ⟶ (b ⟶[SSet.{u}] d))
    (ell : (Δ[1] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] c))
    (h : ell ≫ eHomWhiskerLeft SSet.{u} a m = γ ≫ eHomWhiskerRight SSet.{u} r d) :
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.map ell ≫
      eHomWhiskerLeft SSet.{u+1} (C := Hi (D := D)) a m =
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.map γ ≫
      eHomWhiskerRight SSet.{u+1} (C := Hi (D := D)) r d := by
  rw [liftWhiskerLeft, liftWhiskerRight, ← U.map_comp, ← U.map_comp, h]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
