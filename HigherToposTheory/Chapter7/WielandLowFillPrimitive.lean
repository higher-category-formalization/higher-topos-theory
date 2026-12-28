module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import HigherToposTheory.Foundations.EilenbergMacLaneComparison

/-!
# Vertex potentials as simplicial cochains
-/

public section

namespace HigherToposTheory.WielandTower.LowFill

open CategoryTheory SSet Simplicial SimplicialEilenbergMacLane

/-- Every vertex function defines a normalized zero-cochain whose coboundary
on an edge is the value at its target minus the value at its source. -/
theorem exists_primitive {X : SSet.{0}} (p : X _⦋0⦌ → ZMod 2) :
    ∃ u : X ⟶ cochains (ZMod 2) 0, ∀ e : X _⦋1⦌,
      emEval (u ≫ coboundaryToCocycles (ZMod 2) 0) e = p (X.δ 0 e) - p (X.δ 1 e) := by
  refine ⟨homOfCochain p ?_, ?_⟩
  · intro k y α hα
    exact (hα (SimplexCategory.mono_iff_injective.mpr fun i j _ ↦
      Subsingleton.elim (α := Fin 1) i j)).elim
  · intro e
    change cobdry (m := 0) (fun α ↦ p (X.map α.op e)) (𝟙 ⦋1⦌) = _
    simp [cobdry, Fin.sum_univ_two, sub_eq_add_neg, SimplicialObject.δ]

end HigherToposTheory.WielandTower.LowFill
