module

import HigherToposTheory.Chapter4.RelativeNerveOverBaseNaturality

/-! Over the walking-arrow site, the inclusion of the first vertex into the original
site induces the prescribed inclusion on the strict relative-nerve fibres. -/

open CategoryTheory Limits MonoidalCategory SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

noncomputable section

private def vertexInclusion : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private def vertexOverSite : Over (Δ[1] : SSet.{0}) :=
  Over.mk vertexInclusion

private def siteOverSite : Over (Δ[1] : SSet.{0}) :=
  Over.mk (𝟙 _)

private def comparison : vertexOverSite ⟶ siteOverSite :=
  Over.homMk vertexInclusion (Category.comp_id _)

private def η :
    (Functor.const (Fin 2)).obj vertexOverSite ⟶
      (Functor.const (Fin 2)).obj siteOverSite :=
  (Functor.const (Fin 2)).map comparison

example :
    vertexInclusion ≫
        relativeNerveFiberInclusion ((Functor.const (Fin 2)).obj siteOverSite ⋙ Over.forget _) 0 =
      relativeNerveFiberInclusion ((Functor.const (Fin 2)).obj vertexOverSite ⋙ Over.forget _) 0 ≫
        (relativeNerveOverMap η).left :=
  relativeNerveOverMap_fiberInclusion η 0
