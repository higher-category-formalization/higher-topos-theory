module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Insert

/-!
# Finite constraints on degree-zero evaluations

A product retains the points where both factors evaluate to one. Adding the
first factor back retains the points where only the first evaluates to one.
This lets us impose either value without a unit in the pointed cohomology.
-/

public section

namespace HigherToposTheory.WielandTower.VertexMix

/-- Refine a witness for a nonzero character so that every point where the
refinement evaluates to one agrees with the character on a given finite set. -/
theorem filter_one {A V : Type} [Add A] (m : A → A → A) (e : A → V → ZMod 2) (u : A → ZMod 2)
    (ea : ∀ a b x, e (a + b) x = e a x + e b x) (em : ∀ a b x, e (m a b) x = e a x * e b x)
    (ua : ∀ a b, u (a + b) = u a + u b) (um : ∀ a b, u (m a b) = u a * u b)
    (a : A) (ha : u a = 1) (s : Finset A) :
    ∃ c, u c = 1 ∧ ∀ x, e c x = 1 → ∀ b ∈ s, e b x = u b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a, ha, by simp⟩
  | @insert b s _ ih =>
    obtain ⟨c, hc, hs⟩ := ih
    suffices ∃ d, u d = 1 ∧ ∀ x, e d x = 1 → e c x = 1 ∧ e b x = u b by
      obtain ⟨d, hd, h⟩ := this
      refine ⟨d, hd, fun x hx t ht => ?_⟩
      obtain ⟨hcx, hbx⟩ := h x hx
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hbx
      · exact hs x hcx t ht
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (u b) with hb | hb
    · refine ⟨c + m c b, by rw [ua, um, hc, hb, mul_zero, add_zero], fun x => ?_⟩
      rw [ea, em, hb]
      exact (show ∀ p q : ZMod 2, p + p * q = 1 → p = 1 ∧ q = 0 by decide) _ _
    · refine ⟨m c b, by rw [um, hc, hb, mul_one], fun x => ?_⟩
      rw [em, hb]
      exact (show ∀ p q : ZMod 2, p * q = 1 → p = 1 ∧ q = 1 by decide) _ _

end HigherToposTheory.WielandTower.VertexMix
