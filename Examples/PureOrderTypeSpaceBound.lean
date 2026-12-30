module

import HigherToposTheory.Chapter7.PureOrderTypeSpaceBound
import Mathlib.Algebra.Order.Field.Rat

/-!
# Public API and non-vacuity checks for pure DLO type-space Heyting dimension

Exercises:
1. Two nested binders via `OrderFormulaBinders.step`, verifying that `freeVals` preserves the
   original valuation while `boundVals` appends witnesses in `Fin.snoc` order (`z` then `w`).
2. Real `FirstOrder.Language.order` formulas combining `≤`, `=`, `→`, `⊥`, and `∀` via
   `PureOrderFormulaLoci.formula_locus`.
3. Non-vacuous instantiation of `PureOrderTypeSpaceBound.pureOrder_typeSpace_dimLE` and
   `FormulaLoci.typesOfModelsOfDLO_areHeyting` on `T := FirstOrder.Language.order.dlo` for all `n`.
4. Explicit model witness `ℚ ⊨ Language.order.dlo` producing distinct complete types in
   `(Language.order.dlo).CompleteType (Fin 2)`.
-/

open Set FirstOrder Language
open HigherToposTheory HigherToposTheory.FormulaLoci
open HigherToposTheory.OrderComparisonFrontiers HigherToposTheory.OrderComparisonProjection
open HigherToposTheory.OrderFormulaBinders HigherToposTheory.PureOrderFormulaLoci
open HigherToposTheory.PureOrderTypeSpaceBound

namespace PureOrderTypeSpaceBoundExamples

/-- Two nested binders preserve the free valuation and append witnesses last (`z` then `w`). -/
example {I M α : Type*} (σ : Env I M α 0) (x : I → M) (z w : M) :
    freeVals (step (step σ)) (extend (extend x z) w) = freeVals σ x ∧
    boundVals (step (step σ)) (extend (extend x z) w) 0 = z ∧
    boundVals (step (step σ)) (extend (extend x z) w) 1 = w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [free_step, free_step]
  · rw [bound_step, show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, Fin.snoc_castSucc,
      bound_step]
    simp [Fin.snoc]
  · rw [bound_step]
    simp [Fin.snoc]

/-- A real Mathlib `Language.order` formula with universal quantification, implication, weak order,
and equality realizes to an `OrderCut` in any model with finite gap realization. -/
example {M : Type*} [LinearOrder M] [Language.order.Structure M] [Language.order.OrderedStructure M]
    (gap : GapRealization M) :
    let φ : Language.order.Formula (Fin 2) :=
      BoundedFormula.all
        (BoundedFormula.imp
          (BoundedFormula.rel Language.leSymb ![Term.var (.inl 0), Term.var (.inr 0)])
          (BoundedFormula.imp
            (BoundedFormula.equal (Term.var (.inr 0)) (Term.var (.inl 1)))
            BoundedFormula.falsum))
    OrderCut (Fin 2) M {x | φ.Realize x} :=
  formula_locus gap _

/-- Concrete non-vacuous instantiation on `T = Language.order.dlo`: every model of `dlo` satisfies
`dlo`, so the coarse type space `(Language.order.dlo).CompleteType (Fin n)` is a Heyting space of
Heyting dimension at most `n`. -/
example (n : ℕ) :
    let h : ∀ M : Models.{0, 0, 0} Language.order.dlo, (M : Type _) ⊨ Language.order.dlo :=
      fun M => M.is_model
    let _ := coarseTypes Language.order.dlo h (α := Fin n)
    IsHeytingSpace (Language.order.dlo.CompleteType (Fin n)) ∧
      HasHeytingDimLE (Language.order.dlo.CompleteType (Fin n))
        ((n : Ordinal.{0}) : WithBot Ordinal) := by
  intro h
  exact ⟨typesOfModelsOfDLO_areHeyting Language.order.dlo h,
    pureOrder_typeSpace_dimLE Language.order.dlo n h⟩

/-- The type space `(Language.order.dlo).CompleteType (Fin 2)` is genuinely nontrivial: `ℚ` models
`Language.order.dlo`, and the tuples `(0, 1)` and `(1, 0)` realize distinct complete types. -/
example :
    ∃ p q : Language.order.dlo.CompleteType (Fin 2), p ≠ q := by
  let : Language.order.Structure ℚ := Language.orderStructure ℚ
  let : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  let : (ℚ : Type) ⊨ Language.order.dlo := Language.model_dlo
  let M : Models.{0, 0, 0} Language.order.dlo := Theory.ModelType.of Language.order.dlo ℚ
  let a₁ : Fin 2 → M := ![(0 : ℚ), (1 : ℚ)]
  let a₂ : Fin 2 → M := ![(1 : ℚ), (0 : ℚ)]
  refine ⟨Language.order.dlo.typeOf a₁, Language.order.dlo.typeOf a₂, ?_⟩
  intro heq
  let φ : Language.order.Formula (Fin 2) :=
    BoundedFormula.rel Language.leSymb ![Term.var (.inl 0), Term.var (.inl 1)]
  have h1 : Language.order.dlo.typeOf a₁ ∈ U Language.order.dlo φ := by
    rw [mem_U_typeOf]
    change (0 : ℚ) ≤ (1 : ℚ)
    norm_num
  have h2 : Language.order.dlo.typeOf a₂ ∈ U Language.order.dlo φ := by
    rwa [← heq]
  rw [mem_U_typeOf] at h2
  change (1 : ℚ) ≤ (0 : ℚ) at h2
  norm_num at h2

end PureOrderTypeSpaceBoundExamples
