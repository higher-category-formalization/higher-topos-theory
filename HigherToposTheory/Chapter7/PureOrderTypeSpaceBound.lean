module

public import HigherToposTheory.Chapter7.RelativeFrontierRank
public import HigherToposTheory.Chapter7.PureOrderFormulaLoci

/-!
# Heyting dimension upper bound for pure DLO type spaces (HTT Example 7.2.4.21, prerequisite)

Connects the pure weak-order formula realization (`PureOrderFormulaLoci.formula_locus`), finite-arity
comparison frontier rank (`OrderComparisonFrontiers.rank`), and dense-order gap realization
(`DenseOrderProjection.dlo_gap`) to the coarse complete-type topology receiver
(`FormulaLoci.typeSpace_dimLE_of_modelwise_rank`).

Proves that for any theory `T` in Mathlib's pure order language `FirstOrder.Language.order` whose
models satisfy `Language.order.dlo`, the complete-type space `T.CompleteType (Fin n)` equipped with
its coarse uniformly-open topology has Heyting dimension at most `n`.

Source: Lurie, *Higher Topos Theory* (IAS April 2017), Example 7.2.4.21, printed p. 748 /
PDF p. 766. Source handoff: Hub #3760. Pure DLO specialization only (note that any satisfiable
pure-order theory `T` whose models satisfy `dlo` is equivalent to `dlo`, and the upper bound `≤ n`
is not sharp for `n ≥ 1`, where `T.CompleteType (Fin n)` has Heyting dimension `n - 1`); does not
cover arbitrary o-minimal expansions, exact dimension equality for all theories, or the real-variety
clause.
-/

@[expose] public section

open Set Topology FirstOrder Language
open HigherToposTheory HigherToposTheory.FormulaLoci
open HigherToposTheory.OrderComparisonFrontiers HigherToposTheory.OrderComparisonProjection
open HigherToposTheory.PureOrderFormulaLoci

namespace HigherToposTheory.PureOrderTypeSpaceBound

/-- Pure DLO specialization: for any pure-order theory `T` whose models satisfy `dlo`, the
coarse type space `T.CompleteType (Fin n)` has Heyting dimension `≤ n`. Not a result about
arbitrary o-minimal expansions or exact equality for all theories. -/
theorem pureOrder_typeSpace_dimLE (T : Language.order.Theory) (n : ℕ)
    (h : ∀ M : Models.{0, 0, 0} T, (M : Type _) ⊨ Language.order.dlo) :
    let := coarseTypes T h (α := Fin n)
    HasHeytingDimLE (T.CompleteType (Fin n)) ((n : Ordinal.{0}) : WithBot Ordinal) := by
  classical
  refine typeSpace_dimLE_of_modelwise_rank T h (fun _ ↦ rank) ?_ ?_ n ?_
  · intro M κ
    exact rank_zero_iff _
  · intro M κ φ
    let : (M : Type _) ⊨ Language.order.dlo := h M
    let := modelOrderFromDLO T h M
    let : Language.order.OrderedStructure M := by
      change @Language.order.OrderedStructure M _ (Language.order.leOfStructure M) _
      infer_instance
    let : NoBotOrder M := Language.noBotOrder_of_dlo (L := Language.order) (M := (M : Type _))
    let : NoTopOrder M := Language.noTopOrder_of_dlo (L := Language.order) (M := (M : Type _))
    let : NoMinOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_ge x⟩
    let : NoMaxOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_le x⟩
    let : DenselyOrdered M :=
      Language.denselyOrdered_of_dlo (L := Language.order) (M := (M : Type _))
    let : TopologicalSpace M := Preorder.topology M
    let : OrderTopology M := ⟨rfl⟩
    dsimp only
    intro _ hk
    exact (formula_locus (M := (M : Type _)) dlo_gap φ).rank_strict_drop (locus T κ M) hk
  · intro M
    simpa using (rank_univ_le (I := Fin n) (M := (M : Type _)))

end HigherToposTheory.PureOrderTypeSpaceBound
