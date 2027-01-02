module

import HigherToposTheory.Chapter7.WeakOrderPatterns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set Topology HigherToposTheory.WeakOrderPatterns

namespace WeakOrderPatternMoving

private noncomputable def low : Fin 3 → ℝ := ![0,0,2]
private noncomputable def left : Fin 3 → ℝ := ![0,1,2]
private noncomputable def right : Fin 3 → ℝ := ![1,0,2]
private noncomputable def wrong : Fin 3 → ℝ := ![2,1,0]

-- The actual upper cone is pulled back to an open locus.
example : IsOpen ((pattern (I := Fin 3)) ⁻¹' Ici (pattern low)) := by
  have ho : IsOpen (Ici (pattern low)) := fun _ _ hab hx ↦ le_trans hx hab
  exact ho.preimage continuous_pattern

-- Both strict refinements remain in that locus, the reversed coordinates do not.
example :
    left ∈ (pattern (I := Fin 3)) ⁻¹' Ici (pattern low) ∧
    right ∈ (pattern (I := Fin 3)) ⁻¹' Ici (pattern low) ∧
    wrong ∉ (pattern (I := Fin 3)) ⁻¹' Ici (pattern low) := by
  change strictSet low ⊆ strictSet left ∧ strictSet low ⊆ strictSet right ∧
    ¬ strictSet low ⊆ strictSet wrong
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ hij
    fin_cases i <;> fin_cases j <;> norm_num [strictSet, low, left] at *
  · rintro ⟨i,j⟩ hij
    fin_cases i <;> fin_cases j <;> norm_num [strictSet, low, right] at *
  · intro h
    have bad := h (show ((0,2) : Fin 3 × Fin 3) ∈ strictSet low by
      norm_num [strictSet, low])
    norm_num [strictSet, wrong] at bad

-- Exact forward and inverse readbacks of the canonical order isomorphism.
example (p : Pattern (Fin 3)) :
    ((genericPatternOrderIso (I := Fin 3)) p).val = closure ({p} : Set (Pattern (Fin 3))) := rfl

example (p : Pattern (Fin 3)) :
    (genericPatternOrderIso (I := Fin 3)).symm ((genericPatternOrderIso (I := Fin 3)) p) = p :=
  (genericPatternOrderIso (I := Fin 3)).symm_apply_apply p

-- Distinct original labels do not get identified by the order-isomorphism.
example :
    (genericPatternOrderIso (I := Fin 3)) (pattern left) ≠
      (genericPatternOrderIso (I := Fin 3)) (pattern right) := by
  intro h
  have e := (genericPatternOrderIso (I := Fin 3)).injective h
  have heq := congrArg Pattern.rel e
  have hp : ((0,1) : Fin 3 × Fin 3) ∈ (pattern left).rel := by
    norm_num [pattern, strictSet, left]
  rw [heq] at hp
  norm_num [pattern, strictSet, right] at hp

-- Actual finite strict chains: the new argument retains the original claimed bound.
example : ¬ ∃ f : Fin 5 → Pattern (Fin 4), StrictMono f := by
  rintro ⟨f, hf⟩
  have h := strict_chain_length_le f hf
  norm_num [Nat.card_fin] at h

example : ∃ f : Fin 4 → Pattern (Fin 4), StrictMono f := ⟨_, cap_strictMono _⟩

end WeakOrderPatternMoving
