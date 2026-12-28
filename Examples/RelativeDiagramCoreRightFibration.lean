module

import HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibration
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import all Examples.CompactArrowPointComma

/-! The actual empty-to-point family on the walking arrow gives the terminal-vertex
comparison on its opposite, with both relative core maps retained. -/

open CategoryTheory Limits Opposite SSet CategoryTheory.MorphismProperty
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let Q := (Δ[1] : SSet.{1}).op
    let q : Q ⟶ Q := 𝟙 Q
    let hq := isCartesianFibration_of_isIso q
    let g := opFunctor.map (pullback.snd pointedSpacesProjection baseChange)
    let k : (Δ[0] : SSet.{1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))
    ∃ (hg : rightFibrations g) (hT : IsCartesianFibration (g ≫ q)),
      let _mK := relativeDiagramCoreRightFibrationMap hg hq (Δ[0] : SSet.{1})
      let mL := relativeDiagramCoreRightFibrationMap hg hq (Δ[1] : SSet.{1})
      let rT := relativeDiagramCoreRestrict hT k
      let _rQ := relativeDiagramCoreRestrict hq k
      (monomorphisms SSet.{1}).rlp
        (pullback.lift rT mL (relativeDiagramCoreRightFibrationMap_restrict hg hq hT k).symm) := by
  intro Q q hq g k
  have hg : rightFibrations g :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  let hT : IsCartesianFibration (g ≫ q) := by
    rw [show q = 𝟙 Q from rfl, Category.comp_id]
    exact (isCartesianFibration_iff_shared _).2 (cartesianFibrations_of_rightFibrations g hg)
  exact ⟨hg, hT, rlp_monomorphisms_relativeDiagramCoreRightFibrationComparison hg hq hT
    (rightAnodyneExtensions_stdSimplex_lastVertex 1)⟩
