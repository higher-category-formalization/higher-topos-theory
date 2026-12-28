module

public import HigherToposTheory.Chapter7.WielandTriLow
public import HigherToposTheory.Chapter7.WielandTriMirror

/-!
# Initial vanishing from symmetry of the binomial sums
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

/-- Before index `r`, the reflected sum lies strictly above degree `2 * n`.
Inductively the only remaining term on the low side is the diagonal entry. -/
theorem tri_initial (T : ℕ → G) (n r : ℕ) (hn : 2 ≤ n)
    (ht : ∀ s, n < s → T s = 0) (hs : TriSymmetry T n (r + 2)) :
    ∀ s, s < r → T s = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hsr
    have hz : ∀ t, t < s → T t = 0 := fun t h => ih t h (h.trans hsr)
    rw [← triSum_low T s hz, hs s (by omega)]
    exact triSum_high T n _ ht (by omega)

end HigherToposTheory.WielandTower
