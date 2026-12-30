module

public import HigherToposTheory.Chapter7.OrderFormulaBinders
public import HigherToposTheory.Chapter7.DenseOrderProjection
public import Mathlib.ModelTheory.Order

/-!
# Realization of Mathlib pure-order formulas as finite comparison cuts

Interprets Mathlib's pure weak-order language `FirstOrder.Language.order` into
`OrderComparisonFrontiers.OrderCut` for any ordered structure satisfying finite gap realization.
Covers function-free terms, equality, the binary weak-order relation, implication, and universal
quantification (with `Fin.snoc`).

Source: Lurie, *Higher Topos Theory* (IAS April 2017), Example 7.2.4.21, printed p. 748 /
PDF p. 766. Source handoff: Hub #3760. Applies only to `Language.order`, not arbitrary o-minimal
expansions.
-/

@[expose] public section

open Set FirstOrder Language
open HigherToposTheory.OrderComparisonFrontiers HigherToposTheory.OrderComparisonProjection
open HigherToposTheory.OrderFormulaBinders

namespace HigherToposTheory.PureOrderFormulaLoci

universe u v w
variable {α : Type w} {I : Type u} {M : Type v}

private def varOf {J : Type*} : Language.order.Term J → J
  | .var i => i
  | .func f _ => nomatch f

private theorem realize_varOf [Language.order.Structure M] {J : Type*}
    (t : Language.order.Term J) (x : J → M) : t.realize x = x (varOf t) := by
  cases t with
  | var => rfl
  | func f _ => exact nomatch f

variable [LinearOrder M] [Language.order.Structure M] [Language.order.OrderedStructure M]

/-- Realization of any `Language.order.BoundedFormula` under arbitrary coordinate or named-parameter
substitutions belongs to `OrderCut`. The language's binary relation is weak order (`≤`), and each
newly bound variable is appended last by `Fin.snoc`. -/
theorem bounded_locus (gap : GapRealization M) {n : ℕ}
    (φ : Language.order.BoundedFormula α n) (σ : Env I M α n) :
    OrderCut I M {x | φ.Realize (freeVals σ x) (boundVals σ x)} := by
  induction φ generalizing I with
  | falsum =>
    convert (OrderCut.empty : OrderCut I M ∅) using 1
    ext x; exact Iff.rfl
  | equal t u =>
    convert cutEq (σ (varOf t)) (σ (varOf u)) using 1
    ext x
    simp only [mem_ofPred_eq, BoundedFormula.Realize, realize_varOf, env_val]
  | rel R ts =>
    cases R with
    | le =>
      convert cutLE (σ (varOf (ts 0))) (σ (varOf (ts 1))) using 1
      ext x
      change Language.Structure.RelMap (Language.leSymb : Language.order.Relations 2) _ ↔ _
      rw [Language.relMap_leSymb]
      simp only [mem_ofPred_eq, realize_varOf, env_val]
  | imp f g ih jh => exact cutImp (ih σ) (jh σ)
  | all f ih =>
    exact cutAll gap σ (fun v xs ↦ f.Realize v xs) (ih (step σ))

theorem formula_locus (gap : GapRealization M) (φ : Language.order.Formula α) :
    OrderCut α M {x | φ.Realize x} := by
  let σ : Env α M α 0 := Sum.elim Sum.inl Fin.elim0
  have hv (x : α → M) : freeVals σ x = x := rfl
  have hb (x : α → M) : boundVals σ x = default := Subsingleton.elim _ _
  convert bounded_locus gap φ σ using 1
  ext x
  simp only [mem_ofPred_eq, Formula.Realize, hv, hb]

end HigherToposTheory.PureOrderFormulaLoci
