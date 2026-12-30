module

import HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibrationRealization
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import all Examples.CompactArrowPointComma

/-! The moving empty-to-point pointed family gives an actual terminal comparison
of relative cores in the contravariant model over the walking arrow. The same
coherent map evaluates to the original right-fibration projection. -/

open CategoryTheory Limits Opposite SSet CategoryTheory.MorphismProperty HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal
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
    ∃ (hg : rightFibrations g) (hT : IsCartesianFibration (g ≫ q)) (M : ModelCategory (Over Q)),
      letI := M
      let η := relativeDiagramCoresRightFibrationMap hg hq hT
      IsHomotopyPullback (CommSq.mk (η.naturality k.op)) ∧
      diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq hT) ≫
          relativeDiagramCoreDiagonalEvaluation hq = relativeDiagramCoreDiagonalEvaluation hT ≫ g := by
  intro Q q hq g k
  have hg : rightFibrations g :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  let hT : IsCartesianFibration (g ≫ q) := by
    rw [show q = 𝟙 Q from rfl, Category.comp_id]
    exact (isCartesianFibration_iff_shared _).2 (cartesianFibrations_of_rightFibrations g hg)
  obtain ⟨M, _, hW, hF⟩ := exists_contravariantModelCategory Q
  let : ModelCategory (Over Q) := M
  exact ⟨hg, hT, M,
    isHomotopyPullback_relativeDiagramCoresRightFibrationMap_of_rightAnodyne hg hq hT
      (rightAnodyneExtensions_stdSimplex_lastVertex 1) hW hF,
    relativeDiagramCoreDiagonalEvaluation_rightFibrationMap hg hq hT⟩
