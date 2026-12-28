module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Top-dimensional simplices of the mod-two Eilenberg–MacLane complex

The identity is the only nondegenerate `n`-simplex of the standard `n`-simplex.
-/

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

/-- An `n`-simplex of `EM n` is determined by its value on the identity, even for `n = 0`. -/
lemma top_simplex_ext {n : ℕ} (x y : (EM n) _⦋n⦌)
    (h : x.val.val (𝟙 _) = y.val.val (𝟙 _)) : x = y := by
  refine Subtype.ext (Subtype.ext (funext fun α ↦ ?_))
  by_cases hα : Mono α
  · obtain rfl := SimplexCategory.eq_id_of_mono α
    exact h
  · exact (x.val.property α hα).trans (y.val.property α hα).symm

end HigherToposTheory.WielandTower
