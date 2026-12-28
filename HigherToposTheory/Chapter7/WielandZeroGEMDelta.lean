module

public import Mathlib.Data.ZMod.Basic

public section

namespace HigherToposTheory.WielandTower.ZeroGEM

/-- A separating family of Boolean functions vanishing at the basepoint contains
every other point indicator if it is closed under addition and multiplication. -/
theorem delta {V : Type} [Finite V] (o : V) (P : (V → ZMod 2) → Prop)
    (ha : ∀ f g, P f → P g → P (f + g))
    (hm : ∀ f g, P f → P g → P (f * g))
    (hs : ∀ x y : V, x ≠ y → ∃ f, P f ∧ f x ≠ f y)
    (ho : ∀ f, P f → f o = 0) (x : V) (hx : x ≠ o) :
    ∃ f, P f ∧ f x = 1 ∧ ∀ y, y ≠ x → f y = 0 := by
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have isolate (s : Set V) (h : s.Finite) (hx' : x ∉ s) :
      ∃ f, P f ∧ f x = 1 ∧ ∀ y ∈ s, f y = 0 := by
    induction s, h using Set.Finite.induction_on with
    | empty =>
      obtain ⟨f, hf, hne⟩ := hs x o hx
      rw [ho f hf] at hne
      exact ⟨f, hf, (binary _).resolve_left hne, by simp⟩
    | @insert y s _ _ ih =>
      rw [Set.mem_insert_iff, not_or] at hx'
      obtain ⟨f, hf, hfx, hzero⟩ := ih hx'.2
      obtain ⟨g, hg, hne⟩ := hs x y hx'.1
      -- Multiply by the separator or its complement without requiring a constant one.
      rcases binary (g x) with hgx | hgx
      · have hgy := (binary (g y)).resolve_left (hgx ▸ hne.symm)
        refine ⟨f + f * g, ha _ _ hf (hm _ _ hf hg), by simp [hfx, hgx], ?_⟩
        rintro z (rfl | hz)
        · simp [hgy, show ∀ a : ZMod 2, a + a = 0 by decide]
        · simp [hzero z hz]
      · have hgy := (binary (g y)).resolve_right (hgx ▸ hne.symm)
        refine ⟨f * g, hm _ _ hf hg, by simp [hfx, hgx], ?_⟩
        rintro z (rfl | hz)
        · simp [hgy]
        · simp [hzero z hz]
  exact isolate {y | y ≠ x} (Set.toFinite _) (by simp)

end HigherToposTheory.WielandTower.ZeroGEM
