module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismFaceCoordinates

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement

/-! Exact ordinal coordinates of the four whisker edge positions in a
triangle prism. -/

open CategoryTheory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private theorem prismWhisker_first_horizontal (k : Fin 2) :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ prismSimplex.{u} k.succ =
      stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₀ := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases k <;> fin_cases j <;> rfl

private theorem prismWhisker_first_vertical :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ prismSimplex.{u} (0 : Fin 3) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3))) (𝟙 (Δ[1] : SSet.{u})) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases j <;> rfl

private theorem prismWhisker_last_horizontal (k : Fin 2) :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex.{u} k.castSucc =
      stdSimplex.δ (0 : Fin 3) ≫ SSet.ι₁ := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases k <;> fin_cases j <;> rfl

private theorem prismWhisker_last_vertical :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ prismSimplex.{u} (2 : Fin 3) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) (𝟙 (Δ[1] : SSet.{u})) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases j <;> rfl

end

end HigherToposTheory.HoyoisEquivalenceRecognition
