module

public import HigherToposTheory.Chapter7.WielandCartanScalar
import all HigherToposTheory.Chapter7.WielandCartanScalar
import HigherToposTheory.Chapter7.WielandCartanBasis

/-!
# Recovering the Cartan substitution from the Adem relations

For a fixed total increment `h`, the Adem relations determine the coefficients
past `h / 3`. The triangular basis realizes every choice of the initial coefficients
by a sequence satisfying the substitution identity.
-/

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

private theorem cartan_interpolate (h : ℕ) (c : ℕ → F) (n : ℕ) (hn : n ≤ h / 3 + 1) :
    ∃ e, CartanSubst h e ∧ ∀ q < n, c q = e q := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_, by simp⟩
    simp [CartanSubst, cartanEval]
  | succ k ih =>
    obtain ⟨e, he, hce⟩ := ih (by omega)
    have hb := cartanBasis_subst (h := h) (k := k) (by omega)
    refine ⟨_, he.add (hb.smul (c k - e k)), ?_⟩
    intro q hq
    change c q = e q + (c k - e k) * cartanBasis h k q
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
    · simp [cartanBasis, Nat.not_le.mpr hlt, hce q hlt]
    · simp [cartanBasis]

/-- The mod-two Adem relations imply the Bullett–MacDonald substitution identity. -/
public theorem CartanRel.subst {h : ℕ} {c : ℕ → F} (hc : CartanRel h c) : CartanSubst h c := by
  obtain ⟨e, he, hce⟩ := cartan_interpolate h c (h / 3 + 1) le_rfl
  have hagree := hc.ext he.rel fun q hq => hce q (Nat.lt_succ_of_le hq)
  have eval_eq (A B : Polynomial F) : cartanEval h c A B = cartanEval h e A B := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hagree q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  unfold CartanSubst
  rw [eval_eq, eval_eq]
  exact he

end HigherToposTheory.WielandUnstableSquares
