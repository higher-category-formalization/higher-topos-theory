module

public import HigherToposTheory.Chapter7.WielandGridPathSimplex
public import HigherToposTheory.Chapter7.WielandGridPathFront
public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-! # The first grid path in the Alexander–Whitney cup product -/

public section

open CategoryTheory SSet Simplicial
open HigherToposTheory.SimplicialSteenrod

namespace HigherToposTheory.WielandTower.GridPath

/-- The first path traverses each factor on its corresponding face. -/
theorem first_faces (p q : ℕ) :
    frontFace p q ≫ left (first p q) = 𝟙 _ ∧ backFace p q ≫ right (first p q) = 𝟙 _ := by
  constructor
  · ext (i : Fin (p + 1))
    exact min_eq_left (Nat.le_of_lt_succ i.isLt)
  · ext (j : Fin (q + 1))
    exact Nat.add_sub_cancel_left p j.val

/-- Every other path has a degenerate left projection on the front face. -/
theorem not_first {p q : ℕ} (a : Grid p q) (h : a ≠ first p q) :
    ¬ Mono (frontFace p q ≫ left a) := by
  intro hm
  apply h
  apply (first_iff a).mpr
  exact congrArg (fun f : ⦋p⦌ ⟶ ⦋p⦌ => (f.toOrderHom (Fin.last p)).val)
    (SimplexCategory.eq_id_of_mono (frontFace p q ≫ left a))

end HigherToposTheory.WielandTower.GridPath
