module

public import HigherToposTheory.Chapter7.WielandGridCycleReduce
public import HigherToposTheory.Chapter7.WielandBoundaryEvaluation

/-!
# Coboundaries of reduced cochains

For the grid cycle, the two endomorphisms project onto the axes. The evaluation
formula itself holds for arbitrary endomorphisms, even when they do not commute.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridCycle

open SimplicialEilenbergMacLane

variable {Z : SSet.{0}} {m : ℕ}

/-- Evaluate the coboundary of a mod-two cochain on a simplex. -/
def de (c : C Z m) (w : Z _⦋m + 1⦌) : ZMod 2 :=
  emEval (c ≫ coboundaryToCocycles (ZMod 2) m) w

/-- Reduction adds the evaluations on the two images and their composite. -/
theorem de_red (A B : Z ⟶ Z) (c : C Z m) (w : Z _⦋m + 1⦌) :
    de (red A B c) w = de c w + de c (A.app _ w) + de c (B.app _ w) +
      de c (B.app _ (A.app _ w)) := by
  simp only [de, boundary_evaluation, red_apply, A.naturality_apply, B.naturality_apply,
    Finset.sum_add_distrib]

end HigherToposTheory.WielandTower.GridCycle
