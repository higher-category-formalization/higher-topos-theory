module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismSharedDiagonal
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismBoundaryPathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates

/-! A shared native face identifies the corresponding evaluated square sides. -/

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 120000 in
private theorem nativePrismBoundary_sharedFace
    (H H' : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}) (k k' : Fin 3) (i i' : Fin 4)
    (ht : stdSimplex.δ i ≫ prismSimplex k ≫ H =
      stdSimplex.δ i' ≫ prismSimplex k' ≫ H') :
    boundary.ι i ≫ prismTetraBoundary (nativePrism H) k =
      boundary.ι i' ≫ prismTetraBoundary (nativePrism H') k' := by
  refine (nativePrismBoundary_face H k i).trans (?_ : _ =
    boundary.ι i' ≫ prismTetraBoundary (nativePrism H') k')
  refine Eq.trans ?_ (nativePrismBoundary_face H' k' i').symm
  have h := congrArg (fun f => f ≫ (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv) ht
  simpa only [Category.assoc] using h

end

end HigherToposTheory.HoyoisEquivalenceRecognition
