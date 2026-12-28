module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowCommaTargetChart
import HigherToposTheory.Chapter6.EtaleSliceFibration

/-! The single target chart on the actual empty-to-point compact probe. -/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

/-- The target chart takes the moving compact display to a Cartesian slice
square over the product target and detects the changed compact domain. -/
theorem moving_arrowPointCommaTargetChart :
    ∃ (r : Y ⟶ sliceOver F)
      (q : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj (sliceOver F)),
      IsCartesianEdge (arrowEndpoint (sliceOver F) 1) q ∧
      q ≫ arrowEndpoint (sliceOver F) 1 = baseChange ≫ r ∧
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ q ≫
        arrowEndpoint (sliceOver F) 0 ≫ sliceProj F) ≠ A := by
  obtain ⟨e, _, hbase, _, hpb, hmove, _⟩ := moving_cartesian_transport
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory (SSet.const F)
  obtain ⟨π, hπ, _⟩ := isInfinityTopos_spaces.exists_geometricMorphism_slice F
  obtain ⟨_, _, _, _, _, H, _, hsource, htarget, hcart⟩ :=
    exists_arrowPointCommaTargetChart isInfinityTopos_spaces F π.inverseImage hπ
  let i : compactArrowPointComma Y F ⟶ arrowPointComma F :=
    pullback.lift (compactArrowPointCommaEval Y F) (compactArrowPointCommaSlice Y F)
      (indexedArrowPointCommaEval_arrowEndpoint_zero L F)
  have hiEval : i ≫ arrowPointCommaEval F = compactArrowPointCommaEval Y F :=
    pullback.lift_fst _ _ _
  have hiSlice : i ≫ arrowPointCommaSlice F = compactArrowPointCommaSlice Y F :=
    pullback.lift_snd _ _ _
  have hiBase : i ≫ arrowPointCommaBase F = compactArrowPointCommaBase Y F := by
    change i ≫ arrowPointCommaEval F ≫ arrowEndpoint Y 1 = _
    rw [← Category.assoc, hiEval, indexedArrowPointCommaEval_arrowEndpoint_one]
  have he : IsCartesianEdge (arrowEndpoint Y 1) ((e ≫ i) ≫ arrowPointCommaEval F) := by
    rw [Category.assoc, hiEval, isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    exact hpb
  let j := horizontalArrowDiagram (H.h ≫ arrowPointCommaSlice F)
  let q := (e ≫ i) ≫ j
  have hqSource : q ≫ arrowEndpoint (sliceOver F) 0 = e ≫ compactArrowPointCommaSlice Y F := by
    dsimp only [q]
    rw [Category.assoc, hsource, Category.assoc, hiSlice]
  refine ⟨π.inverseImage, q, hcart (e ≫ i) he, ?_, ?_⟩
  · dsimp only [q]
    rw [Category.assoc, htarget, Category.assoc, ← Category.assoc i, hiBase, ← Category.assoc, hbase]
  · rw [← Category.assoc q, hqSource, Category.assoc]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ compactArrowPointCommaSource Y F) ≠ A
    rwa [← Category.assoc, SSet.yonedaEquiv_comp]

end HigherToposTheory.Examples.CompactArrowPointComma
