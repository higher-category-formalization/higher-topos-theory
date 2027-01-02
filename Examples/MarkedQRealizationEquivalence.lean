module

import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev markedEdge := MarkedSSet.sharp.obj (Δ[1] : SSet.{0})
private abbrev unmarkedEdge := MarkedSSet.flat.obj (Δ[1] : SSet.{0})
private abbrev longEdge : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ 1
private abbrev markedTriangle := MarkedSSet.ofEdges (Δ[2] : SSet.{0}) {longEdge}
private def markInclusion : markedEdge ⟶ markedTriangle :=
  MarkedSSet.sharpEdge longEdge (Or.inl rfl)

example : liftJoinedEdge (𝟙 (Δ[1] : SSet.{0})) ∈ (markedPointStraightening markedEdge).marked :=
  (markedPointStraightening_mem_iff markedEdge _).2
    ⟨𝟙 _, MarkedSSet.mem_sharp_marked _ _, rfl⟩

example : liftJoinedEdge (𝟙 (Δ[1] : SSet.{0})) ∉ (markedPointStraightening unmarkedEdge).marked := by
  intro he
  have hm := (markedPointStraighteningComparison unmarkedEdge).map_mem he
  have hi : (𝟙 (Δ[1] : SSet.{0})) ∈ unmarkedEdge.marked :=
    (liftJoinedEdge_comparison unmarkedEdge (𝟙 unmarkedEdge.obj)) ▸ hm
  obtain ⟨x, hx⟩ := (MarkedSSet.mem_flat_marked_iff _ _).1 hi
  have h : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) = stdSimplex.δ 0 := by
    calc
      _ = stdSimplex.δ (1 : Fin 2) ≫ (SSet.const x : (Δ[1] : SSet.{0}) ⟶ Δ[1]) := by
        rw [hx, Category.comp_id]
      _ = stdSimplex.δ (0 : Fin 2) ≫ (SSet.const x : (Δ[1] : SSet.{0}) ⟶ Δ[1]) := by
        rw [SSet.comp_const, SSet.comp_const]
      _ = _ := by rw [hx, Category.comp_id]
  have h' := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] ↦
    (SSet.yonedaEquiv f : (Δ[1] : SSet.{0}) _⦋0⦌) 0) h
  change (0 : Fin 2) = 1 at h'
  exact Fin.zero_ne_one h'

example : IsIso (markedPointStraighteningComparison markedEdge) :=
  isIso_markedPointStraighteningComparison_of_le_one markedEdge 1 le_rfl (Iso.refl _)

example : IsIso (markedPointStraighteningComparison unmarkedEdge) :=
  isIso_markedPointStraighteningComparison_of_le_one unmarkedEdge 1 le_rfl (Iso.refl _)

example :
    markedPointStraighteningFunctor.map markInclusion ≫
      markedPointStraighteningComparisonNat.app markedTriangle =
    markedPointStraighteningComparisonNat.app markedEdge ≫ markInclusion :=
  markedPointStraighteningComparisonNat.naturality markInclusion

example : MarkedSSet.absoluteCartesianEquivalences (markedPointStraighteningComparison markedTriangle) :=
  markedPointStraighteningComparison_cartesianEquivalence markedTriangle
