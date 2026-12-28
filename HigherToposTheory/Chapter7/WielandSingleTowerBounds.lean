module

public import HigherToposTheory.Chapter7.WielandStartTowerSeed

/-!
# Bounds from a single homogeneous class

For HTT Warning 7.2.2.31, uniqueness of a nonzero homogeneous class supplies
both bounds for cyclic nullity in the unshifted comparison tower.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open StartTower

private theorem grade_bounds {G : ℕ → Type} [∀ k, Zero (G k)] (i : Σ k, G k)
    (hu : ∀ j : Σ k, G k, j.2 ≠ 0 → j = i) :
    (∀ k, Finite (G k)) ∧ ∀ k, i.1 < k → Subsingleton (G k) := by
  constructor
  · intro k
    refine Finite.of_injective (fun x : G k => x = 0) ?_
    intro x y h
    by_cases hx : x = 0
    · exact hx.trans ((Iff.of_eq h).mp hx).symm
    · have hy : y ≠ 0 := mt (Iff.of_eq h).mpr hx
      exact sigma_mk_injective ((hu ⟨k, x⟩ hx).trans (hu ⟨k, y⟩ hy).symm)
  · intro k hk
    have vanish (x : G k) : x = 0 := by
      by_contra hx
      exact hk.ne' (congrArg Sigma.fst (hu ⟨k, x⟩ hx))
    exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩

/-- If all nonzero homogeneous elements equal `i`, each input grade is finite
and every grade above the degree of `i` vanishes. -/
public theorem bounds {Z : SSet.{0}} {z : Z _⦋0⦌} (i : Σ k, (input z 0).grade k)
    (hu : ∀ j : Σ k, (input z 0).grade k, j.2 ≠ 0 → j = i) :
    (∀ k, Finite ((input z 0).grade k)) ∧
      ∀ k, i.1 < k → Subsingleton ((input z 0).grade k) :=
  grade_bounds i hu

end HigherToposTheory.WielandTower.SingleTower
