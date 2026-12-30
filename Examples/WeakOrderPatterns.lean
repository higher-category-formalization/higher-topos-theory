module

import HigherToposTheory.Chapter7.WeakOrderPatterns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set Topology HigherToposTheory.WeakOrderPatterns
namespace WeakOrderPatternExamples

/-- The frontier really branches: two adjacent orders merge to the same
middle tie; a total order placing coordinate 2 below that tied pair cannot. -/
def leftTuple : Fin 3 → ℝ := ![0,1,2]
def rightTuple : Fin 3 → ℝ := ![1,0,2]
def tieTuple : Fin 3 → ℝ := ![0,0,2]
def flippedTuple : Fin 3 → ℝ := ![1,2,0]

theorem incident_orders : tieTuple ∈ closure (chamber leftTuple) ∧
    tieTuple ∈ closure (chamber rightTuple) ∧ tieTuple ∉ closure (chamber flippedTuple) := by
  simp only [mem_closure_chamber]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,j⟩ h
    fin_cases i <;> fin_cases j <;> norm_num [strictSet,leftTuple,tieTuple] at *
  · rintro ⟨i,j⟩ h
    fin_cases i <;> fin_cases j <;> norm_num [strictSet,rightTuple,tieTuple] at *
  · intro h
    have := h (show ((0,2) : Fin 3 × Fin 3) ∈ strictSet tieTuple by norm_num [strictSet,tieTuple])
    norm_num [strictSet,flippedTuple] at this

/-- Two strict patterns that differ by a transposition do not specialize to
each other even if they have a common limit with a tie. -/
example : pattern leftTuple ∉ closure ({pattern rightTuple} : Set _) := by
  rw [mem_closure_pattern]
  intro h
  have := (le_iff _ _).mp h (show ((0,1) : Fin 3 × Fin 3) ∈ (pattern leftTuple).rel by
    norm_num [pattern,strictSet,leftTuple])
  norm_num [pattern,strictSet,rightTuple] at this

example : IsQuotientMap (pattern (I:=Fin 3)) := quotient_pattern
example : ¬ ∃ f : Fin 4 → Pattern (Fin 3), StrictMono f := by
  rintro ⟨f,hf⟩
  have h := strict_chain_length_le f hf
  norm_num [Nat.card_fin] at h

example : ∃ f : Fin 3 → Pattern (Fin 3), StrictMono f := ⟨_,cap_strictMono _⟩
example : IsGreatest {m : ℕ | ∃ f : Fin m → Pattern (Fin 1), StrictMono f} 1 := greatest_chain_length 0
example (p q : Pattern (Fin 0)) : p = q := Subsingleton.elim _ _

example (K : Set (Pattern (Fin 3))) (hi : IsIrreducible K) (hc : IsClosed K) :
    ∃! p, closure ({p} : Set (Pattern (Fin 3))) = K :=
  existsUnique_genericPattern K hi hc

example : IsGreatest {m : ℕ | ∃ f : Fin m →
    {K : Set (Pattern (Fin 3)) // IsIrreducible K ∧ IsClosed K}, StrictMono f} 3 :=
  greatest_irreducibleClosed_chain_length 2

end WeakOrderPatternExamples
