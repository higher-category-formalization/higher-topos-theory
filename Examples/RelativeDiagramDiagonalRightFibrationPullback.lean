module

import HigherToposTheory.Chapter7.RelativeDiagramDiagonalRightFibrationPullback
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import LeanFormalizations.Quasicategories.FibrationDuality
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import all Examples.CompactArrowPointComma

/-! The pointed family moves along the first walking-arrow factor of the total
index while the Cartesian projection takes the second factor as its site. -/

open CategoryTheory Limits CartesianMonoidalCategory SSet
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let W := (Δ[1] : SSet.{1}).op
    let q := snd W W
    let p := opFunctor.map (pullback.snd pointedSpacesProjection baseChange)
    let g := pullback.snd p (fst W W)
    ∃ (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q)),
      let f := relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq
      let e := relativeDiagramCoreDiagonalEvaluation hq
      categoricalEquivalences f ∧
      f ≫ pullback.fst g e = relativeDiagramCoreDiagonalEvaluation hT ∧
      f ≫ pullback.snd g e = diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq hT) ∧
      contravariantHEquivalences _ (relativeDiagramCoreDiagonalRightFibrationPullbackOverMap hg hq) := by
  intro W q p g
  let : W.Quasicategory := HigherToposTheory.quasicategory_op
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (product_isPullback_terminal W W)
      (MarkedSSet.isCartesianFibration_toPoint W)
  have hp : rightFibrations p :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hg : rightFibrations g := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  exact ⟨hg, hq, isCartesianFibration_composite_rightFibration hg hq,
    categoricalEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq,
    relativeDiagramCoreDiagonalRightFibrationPullbackMap_fst hg hq,
    relativeDiagramCoreDiagonalRightFibrationPullbackMap_snd hg hq,
    contravariantHEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackOverMap hg hq⟩

set_option backward.isDefEq.respectTransparency false in
example :
    let W := (Δ[1] : SSet.{1}).op
    let q := snd W W
    let p := opFunctor.map (pullback.snd pointedSpacesProjection baseChange)
    let h := IsPullback.of_hasPullback p q
    ∃ (hp : rightFibrations p) (hq : IsCartesianFibration q),
      let hg := rightFibrations.of_isPullback h hp
      let hT := isCartesianFibration_composite_rightFibration hg hq
      let m := diagonal.map (Functor.whiskerRight (Functor.whiskerLeft stdSimplex.op
        (relativeDiagramCoreProductsComparison h hp hq hT)) (Over.forget W))
      IsIso (m ≫ relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq) := by
  intro W q p h
  let : W.Quasicategory := HigherToposTheory.quasicategory_op
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (product_isPullback_terminal W W)
      (MarkedSSet.isCartesianFibration_toPoint W)
  have hp : rightFibrations p :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  exact ⟨hp, hq, isIso_relativeDiagramCoreProductDiagonal_toRightFibrationPullback h hp hq⟩
