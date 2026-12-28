module

import HigherToposTheory.Chapter4.RelativeNerveOverBaseReindexing

/-! Restricting a nonconstant walking-arrow diagram to its last vertex
pulls its actual relative nerve back over the whole walking-arrow site. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

noncomputable section

private def vertexInclusion : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private def diagram : Fin 2 ⥤ Over (Δ[1] : SSet.{0}) :=
  ComposableArrows.mk₁ (Over.homMk vertexInclusion (Category.comp_id _) :
    Over.mk vertexInclusion ⟶ Over.mk (𝟙 (Δ[1] : SSet.{0})))

private def finalVertex : Discrete PUnit ⥤ Fin 2 :=
  (Functor.const (Discrete PUnit)).obj (1 : Fin 2)

example :
    IsPullback (relativeNerveReindex finalVertex (diagram ⋙ Over.forget _))
      (relativeNerveOverProjection (finalVertex ⋙ diagram)) (relativeNerveOverProjection diagram)
      ((Δ[1] : SSet.{0}) ◁ nerveMap finalVertex) :=
  isPullback_relativeNerveOverReindex finalVertex diagram
