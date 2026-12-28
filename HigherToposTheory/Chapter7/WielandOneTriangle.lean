module

public import HigherToposTheory.Chapter7.WielandEMAdd

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod SimplexCategory

/-- A degree-one cocycle adds along the two successive edges of any triangle. -/
theorem one_triangle {k : ℕ} (x : (EM 1) _⦋k⦌) (a b c : Fin (k + 1)) (h : a ≤ b) (g : b ≤ c) :
    x.1.1 (SimplexCategory.mkOfLe a c (h.trans g)) =
      x.1.1 (SimplexCategory.mkOfLe a b h) + x.1.1 (SimplexCategory.mkOfLe b c g) := by
  let τ := mkOfLeComp a b c h g
  have hx := congrFun ((mem_cocycles_iff x.val).mp x.property) τ
  rw [cobdry_zmod2_apply, Fin.sum_univ_three, Pi.zero_apply,
    show SimplexCategory.δ 0 ≫ τ = mkOfLe b c g from Hom.ext_one_left _ _,
    show SimplexCategory.δ 1 ≫ τ = mkOfLe a c (h.trans g) from Hom.ext_one_left _ _,
    show SimplexCategory.δ 2 ≫ τ = mkOfLe a b h from Hom.ext_one_left _ _] at hx
  apply add_right_cancel (b := x.1.1 (mkOfLe a b h) + x.1.1 (mkOfLe b c g))
  rw [zmod2_add_self, ← hx]
  ac_rfl

/-- Every constant edge of a degree-one cocycle has value zero. -/
theorem one_loop {k : ℕ} (x : (EM 1) _⦋k⦌) (a : Fin (k + 1)) :
    x.1.1 (SimplexCategory.mkOfLe a a le_rfl) = 0 := by
  exact (one_triangle x a a a le_rfl le_rfl).trans (zmod2_add_self _)

end HigherToposTheory.WielandTower
