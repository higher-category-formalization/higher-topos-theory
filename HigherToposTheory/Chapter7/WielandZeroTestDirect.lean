module

public import HigherToposTheory.Chapter7.WielandGridCycleAW

/-!
# External cup products on a simplex paired with a vertex

These evaluations give the two summands for the mixed-degree test in the
Wieland example of HTT Warning 7.2.2.31.
-/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.ZeroTest

open GridPath GridCycle SimplicialSteenrod

variable {X Y : SSet.{0}} {p n : ℕ}

/-- In projection order both faces evaluate on the original simplices. -/
theorem direct (f : X ⟶ EM p) (g : Y ⟶ EM 0) (u : X _⦋p⦌) (v : Y _⦋0⦌) :
    emEval (cupKCocycles (fst X Y ≫ f) (snd X Y ≫ g))
      (shuffle (p := p) (q := 0) u v (first p 0)) = emEval f u * emEval g v := by
  rw [eval_cup, (first_faces p 0).1, (first_faces p 0).2]
  rfl

/-- In reverse order the positive-dimensional front face projects to a vertex. -/
theorem swapped (f : Y ⟶ EM (n + 1)) (g : X ⟶ EM 0) (u : X _⦋n + 1⦌) (v : Y _⦋0⦌) :
    emEval (cupKCocycles (snd X Y ≫ f) (fst X Y ≫ g))
      (shuffle (p := n + 1) (q := 0) u v (first (n + 1) 0)) = 0 := by
  rw [eval_swap]
  apply mul_eq_zero_of_left
  exact (f.app _ v).val.property _ fun hm =>
    (Nat.not_succ_le_zero n) (SimplexCategory.le_of_mono
      (frontFace (n + 1) 0 ≫ right (first (n + 1) 0)))

end HigherToposTheory.WielandTower.ZeroTest
