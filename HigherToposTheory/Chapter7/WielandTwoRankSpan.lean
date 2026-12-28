module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic

/-!
# A generator for the spherical restriction image

For the degree-two test in HTT Warning 7.2.2.31, vanishing of the two-by-two
minors suffices even when the family of spherical simplices is infinite.
-/

namespace HigherToposTheory.WielandTower.TwoRank

/-- An image vector with a nonzero coordinate generates the image when all
two-by-two minors vanish. In the zero case we use the zero vector. -/
public theorem one_generator {V I : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (L : V →ₗ[ZMod 2] (I → ZMod 2))
    (h : ∀ a b i j, L a i * L b j = L a j * L b i) :
    ∃ a : V, ∀ b : V, ∃ c : ZMod 2, L b = c • L a := by
  by_cases hp : ∃ a i, L a i = 1
  · obtain ⟨a, i, hi⟩ := hp
    refine ⟨a, fun b => ⟨L b i, ?_⟩⟩
    funext j
    simpa only [hi, one_mul, Pi.smul_apply, smul_eq_mul, mul_comm (L b i)] using h a b i j
  · refine ⟨0, fun b => ⟨0, ?_⟩⟩
    rw [zero_smul]
    funext j
    exact (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) (L b j) fun hj => hp ⟨b, j, hj⟩

end HigherToposTheory.WielandTower.TwoRank
