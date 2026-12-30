module

import HigherToposTheory.Chapter4.RelativeNerveOverBaseSiteChange

/-! Pulling a nonconstant walking-arrow diagram back to the opposite
endpoint restricts its actual relative nerve over the same indexing nerve. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

noncomputable section

private def firstEndpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private def lastEndpoint : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (0 : Fin 2)

private def diagram : Fin 2 ⥤ Over (Δ[1] : SSet.{0}) :=
  ComposableArrows.mk₁ (Over.homMk firstEndpoint (Category.comp_id _) :
    Over.mk firstEndpoint ⟶ Over.mk (𝟙 (Δ[1] : SSet.{0})))

example :
    IsPullback (relativeNerveSitePullbackMap lastEndpoint diagram)
      (relativeNerveOverProjection (diagram ⋙ Over.pullback lastEndpoint))
      (relativeNerveOverProjection diagram) (lastEndpoint ▷ nerve (Fin 2)) :=
  isPullback_relativeNerveSitePullbackMap lastEndpoint diagram
