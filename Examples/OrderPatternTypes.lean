module

import HigherToposTheory.Chapter7.ParameterFreeOrderTypes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Set Topology HigherToposTheory.WeakOrderPatterns HigherToposTheory.OrderPatternTypes

namespace OrderPatternTypeExamples

def p : Fin 3 → ℕ := ![10, 3, 3]
def q : Fin 3 → ℚ := ![9/2, -1, -1]

theorem mixed_model_tie : Agree p q := by
  apply (agree_iff_lt _ _).mpr
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [p,q]

example : ¬ Agree p (![(-1 : ℚ), 9/2, -1] : Fin 3 → ℚ) := by
  intro h
  have hh := ((agree_iff_lt _ _).mp h 1 0).mp (by norm_num [p])
  norm_num at hh

example : ∃ r : Fin 3 → ℝ, Agree p r := real_representative p

/-- Specialized universal quantification preserves a genuinely mixed
old/witness weak-order implication with repeated parameters. -/
example (ab : Across ℚ ℝ) (ba : Across ℝ ℚ)
    (r : Fin 2 → ℚ) (s : Fin 2 → ℝ) (h : Agree r s) :
    (∀ z : ℚ, r 0 ≤ z → z < r 1) ↔ ∀ w : ℝ, s 0 ≤ w → w < s 1 := by
  let P (v : Fin 2 → ℚ) (xs : Fin 1 → ℚ) := v 0 ≤ xs (Fin.last 0) → xs (Fin.last 0) < v 1
  let Q (v : Fin 2 → ℝ) (xs : Fin 1 → ℝ) := v 0 ≤ xs (Fin.last 0) → xs (Fin.last 0) < v 1
  have main := forall_snoc (m:=0) ab ba (P:=P) (Q:=Q) (fun a u b v hv ↦
    imp_congr (le_iff_le_of_cmp_eq_cmp (hv (.inl 0) (.inr (Fin.last 0))))
      (lt_iff_lt_of_cmp_eq_cmp (hv (.inr (Fin.last 0)) (.inl 1)))) (joint_zero r s Fin.elim0 Fin.elim0 h)
  simpa only [P,Q,Fin.snoc_last] using main

noncomputable def actual_receiver (n : ℕ) : Pattern (Fin n) ≃ₜ Pattern (Fin n) :=
  orderTypeHomeomorph pattern pattern_surjective continuous_pattern (fun _ _ ↦ Iff.rfl)
    (fun i j ↦ {p | (i,j) ∈ p.rel})
    (fun _ _ _ _ h hx ↦ h hx) (fun _ _ _ ↦ Iff.rfl)

example : IsGreatest {m : ℕ | ∃ f : Fin m →
    {K : Set (Pattern (Fin 3)) // IsIrreducible K ∧ IsClosed K}, StrictMono f} 3 :=
  receiver_chain_length 2 (actual_receiver 3)

end OrderPatternTypeExamples

namespace HigherToposTheory.Examples.ParameterFreeOrderTypes

open FirstOrder Language Language.Theory
open scoped FirstOrder
open HigherToposTheory.ParameterFreeOrderTypes
open HigherToposTheory.FormulaLoci

local instance : Language.order.Structure ℚ := Language.orderStructure ℚ
local instance : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
local instance : (ℚ : Type) ⊨ DLO := Language.model_dlo
local instance : Language.order.Structure ℝ := Language.orderStructure ℝ
local instance : Language.order.OrderedStructure ℝ := ⟨fun _ ↦ Iff.rfl⟩
local instance : (ℝ : Type) ⊨ DLO := Language.model_dlo

noncomputable section

private def rationalTuple : Fin 3 → ℚ := ![9 / 2, -1, -1]
private def realTuple : Fin 3 → ℝ := ![10, 3, 3]

private theorem agree_mixed_models : Agree rationalTuple realTuple := by
  apply (agree_iff_lt _ _).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [rationalTuple, realTuple]

/-- Tuples with mixed strict comparisons and a tie determine the same complete type across
actual rational and real models. -/
example : DLO.typeOf rationalTuple = realType (Fin 3) realTuple :=
  (typeOf_eq_iff_agree _ _).mpr agree_mixed_models

/-- This actual first-order formula says every element above the first coordinate is also above
the second. It tests the last bound-variable slot together with two old free-variable slots. -/
private def quantifiedComparison : Language.order.Formula (Fin 3) :=
  BoundedFormula.all (BoundedFormula.imp
    (BoundedFormula.rel Language.leSymb ![Term.var (.inl 0), Term.var (.inr 0)])
    (BoundedFormula.rel Language.leSymb ![Term.var (.inl 1), Term.var (.inr 0)]))

example : quantifiedComparison.Realize rationalTuple ↔ quantifiedComparison.Realize realTuple :=
  transfer dloAcross dloAcross quantifiedComparison agree_mixed_models

example : quantifiedComparison.Realize rationalTuple := by
  change ∀ z : ℚ, rationalTuple 0 ≤ z → rationalTuple 1 ≤ z
  intro z hz
  exact le_trans (by norm_num [rationalTuple]) hz

example : ¬ quantifiedComparison.Realize (![(-1 : ℚ), 9 / 2, -1] : Fin 3 → ℚ) := by
  change ¬ (∀ z : ℚ, -1 ≤ z → 9 / 2 ≤ z)
  intro h
  have h' := h (-1) (le_refl _)
  norm_num at h'

private def ascending : Fin 2 → ℝ := ![0, 1]
private def descending : Fin 2 → ℝ := ![1, 0]
private def tie : Fin 2 → ℝ := fun _ ↦ 0

/-- The two strict orders in arity two do not specialize to each other. -/
example :
    let := coarse (Fin 2)
    ¬ realType (Fin 2) ascending ⤳ realType (Fin 2) descending ∧
      ¬ realType (Fin 2) descending ⤳ realType (Fin 2) ascending :=
  opposedComparisons_not_specialize _ _ _ 0 1 (by norm_num [ascending]) (by norm_num [descending])

/-- The equality pattern is a distinct specialization of both strict orders in the coarse topology. -/
example :
    let := coarse (Fin 2)
    realType (Fin 2) ascending ⤳ realType (Fin 2) tie ∧
      realType (Fin 2) descending ⤳ realType (Fin 2) tie ∧
      realType (Fin 2) ascending ≠ realType (Fin 2) tie := by
  let : TopologicalSpace (Types (Fin 2)) := coarse (Fin 2)
  have hle (x : Fin 2 → ℝ) : pattern tie ≤ pattern x := by
    apply (WeakOrderPatterns.le_iff _ _).mpr
    intro ij h
    exact False.elim ((lt_irrefl (0 : ℝ)) h)
  refine ⟨specializes_iff_mem_closure.mpr ((realType_mem_closure_iff _ tie ascending).mpr (hle _)),
    specializes_iff_mem_closure.mpr ((realType_mem_closure_iff _ tie descending).mpr (hle _)), ?_⟩
  intro h
  have hp := (realType_eq_iff _ ascending tie).mp h
  have ha : (0, 1) ∈ (pattern ascending).rel := by norm_num [pattern, strictSet, ascending]
  rw [hp] at ha
  exact (lt_irrefl (0 : ℝ)) ha

example : Unique (Types (Fin 0)) := uniqueEmptyType

/-- Three-variable actual complete types have a sharp chain of three irreducible closed sets. -/
example :
    let := coarse (Fin 3)
    IsGreatest {m : ℕ | ∃ f : Fin m → {K : Set (Types (Fin 3)) //
      IsIrreducible K ∧ IsClosed K}, StrictMono f} 3 := coarse_closed_chains 2

end

end HigherToposTheory.Examples.ParameterFreeOrderTypes
