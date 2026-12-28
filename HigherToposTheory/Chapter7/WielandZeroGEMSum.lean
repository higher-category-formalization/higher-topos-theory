module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Basic

/-!
# Interpolation on the vertices of a degree-zero product

For the degree-zero calculation in HTT Warning 7.2.2.31, it suffices to
realize point indicators away from the basepoint and to add them.
-/

public section

namespace HigherToposTheory.WielandTower.ZeroGEM

/-- Every pointed Boolean function on a finite set is the sum of the indicators
of the points in its support. -/
theorem interpolate {V : Type} [Finite V] (o : V) (P : (V → ZMod 2) → Prop)
    (hz : P 0) (ha : ∀ f g, P f → P g → P (f + g))
    (hd : ∀ x : V, x ≠ o → ∃ f, P f ∧ f x = 1 ∧ ∀ y, y ≠ x → f y = 0)
    (f : V → ZMod 2) (hf : f o = 0) : P f := by
  classical
  let := Fintype.ofFinite V
  rw [← Finset.univ_sum_single f, ← Finset.sum_filter_ne_zero]
  refine Finset.sum_induction _ P ha hz ?_
  intro x hx
  have hfx : f x ≠ 0 := by
    intro h
    exact (Finset.mem_filter.mp hx).2 (by simp [h])
  obtain ⟨g, hg, h1, h0⟩ := hd x (fun e => hfx (e ▸ hf))
  have hone := ((show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (f x)).resolve_left hfx
  have he : Pi.single x (f x) = g := by
    funext y
    by_cases hy : y = x
    · subst y
      exact (Pi.single_eq_same x _).trans (hone.trans h1.symm)
    · exact (Pi.single_eq_of_ne hy _).trans (h0 y hy).symm
  exact he.symm ▸ hg

end HigherToposTheory.WielandTower.ZeroGEM
