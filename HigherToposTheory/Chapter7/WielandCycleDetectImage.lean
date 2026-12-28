module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# Simplex coordinates of mod-two cocycles

The image of evaluation is a submodule in every degree. Its elements retain
the values of a representative on all simplices of that degree.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleDetect

/-- The functions on degree-`k` simplices obtained by evaluating maps to `EM k`. -/
def coords (X : SSet.{0}) (k : ℕ) : Submodule (ZMod 2) (X _⦋k⦌ → ZMod 2) where
  carrier := {v | ∃ f : X ⟶ EM k, v = emEval f}
  zero_mem' := ⟨emZero k, (funext (emEval_emZero k)).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨emAdd f g, (funext (emEval_emAdd f g)).symm⟩
  smul_mem' := by
    intro a v hv
    have cases₂ : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases cases₂ a with rfl | rfl
    · rw [zero_smul]
      exact ⟨emZero k, (funext (emEval_emZero k)).symm⟩
    · rwa [one_smul]

variable {X : SSet.{0}} {k : ℕ}

theorem mem_iff (v : X _⦋k⦌ → ZMod 2) :
    v ∈ coords X k ↔ ∃ f : X ⟶ EM k, v = emEval f := Iff.rfl

/-- The evaluation vector of a map to `EM k`. -/
def vec (f : X ⟶ EM k) : coords X k := ⟨emEval f, f, rfl⟩

@[simp]
lemma vec_val (f : X ⟶ EM k) : (vec f).val = emEval f := rfl

end HigherToposTheory.WielandTower.CycleDetect
