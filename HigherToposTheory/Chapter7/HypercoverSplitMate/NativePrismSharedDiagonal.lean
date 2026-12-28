module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismDiagonalReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismBoundaryPathReadback

/-! Evaluate an identical lateral triangle in its two occurrences: the
pre-whiskered middle prism side and the unwhiskered mate prism side. -/

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev E := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv

set_option maxHeartbeats 650000 in
private theorem nativePrismSharedDiagonal_readback
    (H H' : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj prismEvaluationEnrichment) (k k' : Fin 3) (i : Fin 2)
    {x y : spaces.{u} _⦋0⦌} {Z : KanCat.{u}} (e : Edge x y)
    (he : SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ boundary.ι (3 : Fin 4) ≫ prismTetraBoundary H k) =
      E.app (op ⦋1⦌) e.edge)
    (ht : boundary.ι (0 : Fin 4) ≫ prismTetraBoundary H k =
      boundary.ι i.succ.castSucc ≫ prismTetraBoundary H' k')
    (hx : nativeTetVertex (prismTetraBoundary H 2) 0 = spaces.vertexEquiv x)
    (hz : nativeTetVertex (prismTetraBoundary H 2) 3 = Z)
    (hy : nativeTetVertex (prismTetraBoundary H' 2) 0 = spaces.vertexEquiv y)
    (hz' : nativeTetVertex (prismTetraBoundary H' 2) 3 = Z)
    (p : (spaces.vertexEquiv x).obj _⦋0⦌) :
    (SSet.yonedaEquiv (prismEndpointSide H k 0 1 ≫ nativePrismEvaluationAt H hx hz p)).down =
    (SSet.yonedaEquiv (prismEndpointSide H' k' i 0 ≫
      nativePrismEvaluationAt H' hy hz' ((spacesHom e).hom.app (op ⦋0⦌) p))).down := by
  let B := prismTetraBoundary H k
  let B' := prismTetraBoundary H' k'
  have hx₀ : nativeTetVertex B 0 = spaces.vertexEquiv x :=
    (prismTetraVertex_eq H k 2 0 0 (by fin_cases k <;> rfl)).trans hx
  have hz₀ : nativeTetVertex B 3 = Z :=
    (prismTetraVertex_eq H k 2 3 3 (by fin_cases k <;> rfl)).trans hz
  have hy₀ : nativeTetVertex B' 0 = spaces.vertexEquiv y :=
    (prismTetraVertex_eq H' k' 2 0 0 (by fin_cases k' <;> rfl)).trans hy
  have hz₁ : nativeTetVertex B' 3 = Z :=
    (prismTetraVertex_eq H' k' 2 3 3 (by fin_cases k' <;> rfl)).trans hz'
  have h₀ := nativePrismSideAt_edge H k 0 1 hx hz p hx₀ hz₀
  have h₁ := nativePrismSideAt_edge H' k' i 0 hy hz' ((spacesHom e).hom.app (op ⦋0⦌) p)
    hy₀ hz₁
  refine h₀.trans (Eq.trans ?_ h₁.symm)
  fin_cases i
  · exact nativeDiagonal_evaluate B B' 1 e he ht hx₀ hz₀ hy₀ hz₁ p
  · exact nativeDiagonal_evaluate B B' 2 e he ht hx₀ hz₀ hy₀ hz₁ p

end

end HigherToposTheory.HoyoisEquivalenceRecognition
