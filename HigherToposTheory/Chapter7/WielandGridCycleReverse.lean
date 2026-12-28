module

public import HigherToposTheory.Chapter7.WielandGridCycleAW

/-! # External cup products in reversed projection order -/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath SimplicialSteenrod

variable {X Y : SSet.{0}} {p : ℕ}

/-- In equal degrees only the path taking all right steps first can contribute. -/
theorem reverse (f : Y ⟶ EM p) (g : X ⟶ EM p) (u : X _⦋p⦌) (v : Y _⦋p⦌) :
    ∑ a : Grid p p, emEval (cupKCocycles (snd X Y ≫ f) (fst X Y ≫ g)) (shuffle u v a) =
      emEval f v * emEval g u := by
  classical
  simp_rw [eval_swap]
  rw [Fintype.sum_eq_single (lastPath p p)]
  · have hf : frontFace p p ≫ right (lastPath p p) = 𝟙 _ := by
      ext (i : Fin (p + 1))
      exact min_eq_left (Nat.le_of_lt_succ i.isLt)
    have hb : backFace p p ≫ left (lastPath p p) = 𝟙 _ := by
      ext (i : Fin (p + 1))
      exact Nat.add_sub_cancel_left p i.val
    rw [hf, hb]
    rfl
  · intro a ha
    have hn : ¬ Mono (frontFace p p ≫ right a) := by
      intro hm
      apply ha
      apply (last_iff a).mpr
      exact congrArg (fun t : ⦋p⦌ ⟶ ⦋p⦌ => (t.toOrderHom (Fin.last p)).val)
        (SimplexCategory.eq_id_of_mono (frontFace p p ≫ right a))
    rw [(f.app _ v).val.property _ hn, zero_mul]

end HigherToposTheory.WielandTower.GridCycle
