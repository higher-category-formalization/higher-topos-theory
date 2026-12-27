module

import HigherToposTheory.Chapter7.RelativeDiagramCoreClassifyingPullback
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import all Examples.CompactArrowPointComma

/-! The terminal comparison for the actual empty-to-point family has one limiting
classifying cone on the opposite site. Its apex classifies the actual relative
core of the moving family in degree one. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let Q := (Δ[1] : SSet.{1}).op
    let q : Q ⟶ Q := 𝟙 Q
    let _hq := isCartesianFibration_of_isIso q
    let g := opFunctor.map (pullback.snd pointedSpacesProjection baseChange)
    let U := SSet.uliftFunctor.{2, 1}
    let H := U.obj (nerve (AsSmall.{1} WalkingCospan))
    ∃ d : simplicialLeftCone H ⟶ (ihom (U.obj Q.op)).obj spaces.{1},
      IsLimitDiagram d ∧
      LeftFibrationCovariantZigzag
        (Over.mk (U.map (opFunctor.map (relativeDiagramCoreBase (g ≫ q) (Δ[1] : SSet.{1})))))
        (Over.mk (pullback.snd pointedSpacesProjection ((functionSpaceVertexEquiv _ spaces.{1}).symm
          (d.app (op ⦋0⦌) (simplicialLeftConeVertex H))))) := by
  intro Q q hq g U H
  have hg : rightFibrations g :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  let hT : IsCartesianFibration (g ≫ q) := by
    rw [show q = 𝟙 Q from rfl, Category.comp_id]
    exact (isCartesianFibration_iff_shared _).2 (cartesianFibrations_of_rightFibrations g hg)
  obtain ⟨d, hd, _, hA⟩ := exists_classifyingCone_op_relativeDiagramCoresRightFibrationMap_of_rightAnodyne
    hg hq hT (rightAnodyneExtensions_stdSimplex_lastVertex 1)
  exact ⟨d, hd, hA⟩
