module

import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete

/-! The narrow import exposes HTT 5.5.7.9 and is enough to use it at a concrete cardinal. -/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories (Idem)
open scoped Cardinal

universe u

-- `Idem` is a countable shape which is not finite.
example : HasCardinalLT (Idem.{u}).N ℵ₁ ∧ ¬ HasCardinalLT (Idem.{u}).N ℵ₀ :=
  ⟨hasCardinalLT_idem_N_iff.2 Cardinal.aleph0_lt_aleph_one,
    fun h ↦ lt_irrefl _ (hasCardinalLT_idem_N_iff.1 h)⟩

-- Countable colimits suffice, with the cardinal in a universe unrelated to that of `C`.
example {C : SSet.{u}} (hC : IsKappaClosed C ℵ₁) : IsIdempotentComplete C :=
  hC.isIdempotentComplete Cardinal.aleph0_lt_aleph_one

example : List Lean.Name :=
  [ ``IsKappaClosed.essentiallySmall_and_isIdempotentComplete_iff
  , ``IsKappaClosed.of_categoricalEquivalences
  , ``IsIdempotentCompletion.categoricalEquivalences_of_isKappaClosed
  , ``IsIdempotentCompletion.isKappaClosed
  ]
