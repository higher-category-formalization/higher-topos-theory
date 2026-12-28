module

public import HigherToposTheory.Chapter7.WielandUniversalAdem

/-!
# Elimination in the last three binomial sum comparisons
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- Eliminate the first two entries of the triangular system in characteristic two. -/
theorem tri_linear (x y z u v : G) (a c d e f : ZMod 2)
    (hx : x = v) (hy : y + a • x = c • v)
    (hz : z + (a + 1) • y + d • x = u + e • v)
    (hp : e + (a + 1) * (c + a) + d = f) : z = u + f • v := by
  subst x
  have hy' : y = (c + a) • v := by
    rw [add_smul, ← ZModModule.sub_eq_add, eq_sub_iff_add_eq]
    exact hy
  rw [hy', ← mul_smul, add_assoc, ← add_smul] at hz
  rw [← hp, add_assoc e, add_smul, ← add_assoc, ← ZModModule.sub_eq_add,
    eq_sub_iff_add_eq]
  exact hz

end HigherToposTheory.WielandTower
