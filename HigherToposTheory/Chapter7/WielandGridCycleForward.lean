module

public import HigherToposTheory.Chapter7.WielandGridCycleAW

/-! # Evaluation of the external cup product on the shuffle sum -/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath SimplicialSteenrod

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Only the path taking all horizontal steps first contributes in projection order. -/
theorem forward (f : X ⟶ EM p) (g : Y ⟶ EM q) (u : X _⦋p⦌) (v : Y _⦋q⦌) :
    ∑ a : Grid p q, emEval (cupKCocycles (fst X Y ≫ f) (snd X Y ≫ g)) (shuffle u v a) =
      emEval f u * emEval g v := by
  rw [Fintype.sum_eq_single (first p q)]
  · rw [eval_cup, (first_faces p q).1, (first_faces p q).2]
    rfl
  · intro a ha
    rw [eval_cup, (f.app _ u).val.property _ (not_first a ha), zero_mul]

end HigherToposTheory.WielandTower.GridCycle
