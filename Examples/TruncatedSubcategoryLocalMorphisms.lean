module

import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SheafLimits

/-!
Examples and boundary counterexamples for
`HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms`
(HTT Proposition 6.4.4.7, Hub `#3994` / `#3940`).

Highlights:
1. **Positive witness in `spaces.{0}` at `n = 0`, `k = -2`**:
   - Applying `IsInfinityTopos.truncatedArrowClass_sub_two_pullback isInfinityTopos_spaces 0`
     identifies both the Cartesian arrow fibration `O_{τ≤0 spaces.{0}}^{(-2)} ⟶ τ≤0 spaces.{0}`
     and its pullback-square right subfibration `O_{τ≤0 spaces.{0}}^{(-2),cart} ⟶ τ≤0 spaces.{0}`
     as literal pullbacks from `spaces.{0}`.
   - Over the terminal vertex `pt₀ ∈ τ≤0 spaces.{0}`, both fibers identify literally with the
     corresponding fibers in `spaces.{0}` (`truncatedArrowClassFiberIso`,
     `truncatedArrowClassCartFiberIso`), and `Edge.id pt₀` is `(-2)`-truncated in both
     `τ≤0 spaces.{0}` and `spaces.{0}` (`isTruncatedMorphism_truncatedObjects_iff`).
2. **Positive witness in `spaces.{0}` at `n = 1`, `k = -1`**:
   - Applying `IsInfinityTopos.truncatedArrowClass_sub_two_pullback isInfinityTopos_spaces 1`
     gives the literal pullback isomorphisms for monomorphisms (`(-1)`-truncated morphisms) in the
     `1`-topos `τ≤1 spaces.{0}`, together with literal fiber identifications over `pt₁`.
3. **Sharp boundary control (`k = n + 1` breaks domain `n`-truncation stability)**:
   - At `n = -1`, `k = 0`, the collapse morphism `discreteKan Bool ⟶ Δ[0]` in `spaces.{0}` is
     `0`-truncated (`IsTruncatedMorphism 0`) with `(-1)`-truncated target `Δ[0]`, yet its source
     `discreteKan Bool` is **not** `(-1)`-truncated (`¬ IsTruncatedObject (-1)`).
   - Lifting this collapse morphism into `τ≤0 spaces.{0}` gives a concrete non-identity morphism
     that is `0`-truncated in `τ≤0 spaces.{0}` (by `isTruncatedMorphism_truncatedObjects_iff`)
     but **not** `(-1)`-truncated in `τ≤0 spaces.{0}` (by `isTruncatedMorphism_truncatedObjects_iff`
     combined with `isTruncatedObject_source_of_isTruncatedMorphism`).
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.TruncatedSubcategoryLocalMorphisms
open LeanFormalizations.Quasicategories (kanComplex_standardPoint)
open scoped Simplicial

namespace TruncatedSubcategoryLocalMorphismsExamples

noncomputable section

private abbrev discreteBool : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj Bool

private theorem isHomotopyTruncated_point (k : ℤ) :
    letI : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
    IsHomotopyTruncated k (Δ[0] : SSet.{0}) := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  exact isHomotopyTruncated_of_isTerminal stdSimplex.isTerminalObj₀ k

private theorem isTruncatedObject_point_spaces (k : ℤ) :
    letI : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
    IsTruncatedObject k (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  exact (isTruncatedObject_spaces_iff k (Δ[0] : SSet.{0})).2 (isHomotopyTruncated_point k)

private def ptInTruncatedSpaces (n : ℤ) :
    (truncatedObjects n spaces.{0} : SSet.{1}) _⦋0⦌ :=
  letI : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  ⟨spaces.ofKan (KanCat.of (Δ[0] : SSet.{0})),
    (mem_fullSubcategory_obj_zero _ _).2 (isTruncatedObject_point_spaces n)⟩

private def boolInZeroSpaces :
    (truncatedObjects 0 spaces.{0} : SSet.{1}) _⦋0⦌ :=
  ⟨spaces.ofKan (discreteKan Bool),
    (mem_fullSubcategory_obj_zero _ _).2
      ((isTruncatedObject_spaces_iff 0 (discreteKan Bool).obj).2
        (isHomotopyTruncated_zero_const Bool))⟩

private theorem not_isHomotopyTruncated_neg_one_bool :
    ¬ IsHomotopyTruncated (-1) (discreteKan Bool).obj := by
  intro h
  have h₀ : Subsingleton (ZerothHomotopy |discreteBool|) := by
    change IsHomotopyTruncated (-1) discreteBool at h
    unfold IsHomotopyTruncated at h
    rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
    exact h.1 (by decide)
  let e := realizationComponentEquiv discreteBool
  let label : π₀ discreteBool → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
    a.src_eq.symm.trans a.tgt_eq
  have eq := e.injective (h₀.elim (e (π₀.mk false)) (e (π₀.mk true)))
  exact Bool.false_ne_true (congrArg label eq)

/-- Positive witness 1 (`n = 0`, `k = -2` in `spaces.{0}`):
`O_{τ≤0 spaces.{0}}^{(-2)}` and `O_{τ≤0 spaces.{0}}^{(-2),cart}` are Cartesian / right fibrations
literally isomorphic to the corresponding pullbacks from `spaces.{0}`, their fibers over the point
`pt₀` identify literally with the ambient fibers, and `Edge.id pt₀` is `(-2)`-truncated in both
`τ≤0 spaces.{0}` and `spaces.{0}`. -/
theorem spaces_zero_truncated_sub_two_witness :
    letI : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let pt₀ := ptInTruncatedSpaces 0
    IsCartesianFibration
        (arrowClassTarget
          (truncatedArrowClass (-2) (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}))) ∧
      IsRightFibration
        (arrowClassPullbackTarget
          (truncatedArrowClass (-2) (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}))) ∧
      Nonempty
        ((arrowClassFullSubcategory
            (truncatedArrowClass (-2) (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1})) :
            SSet.{1}) ≅
          pullback (arrowClassTarget (truncatedArrowClass (-2) spaces.{0}))
            (truncatedObjects (0 : ℤ) spaces.{0}).ι) ∧
      Nonempty
        (pullback
            (arrowClassTarget
              (truncatedArrowClass (-2) (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1})))
            (SSet.const pt₀ : (Δ[0] : SSet.{1}) ⟶ (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1})) ≅
          pullback (arrowClassTarget (truncatedArrowClass (-2) spaces.{0}))
            (SSet.const pt₀.val : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) ∧
      Nonempty
        (pullback
            (arrowClassPullbackTarget
              (truncatedArrowClass (-2) (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1})))
            (SSet.const pt₀ : (Δ[0] : SSet.{1}) ⟶ (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1})) ≅
          pullback (arrowClassPullbackTarget (truncatedArrowClass (-2) spaces.{0}))
            (SSet.const pt₀.val : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) ∧
      IsTruncatedMorphism (-2) (SSet.Edge.id pt₀) ∧
      IsTruncatedMorphism (-2) ((SSet.Edge.id pt₀).map (truncatedObjects (0 : ℤ) spaces.{0}).ι) := by
  let : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let pt₀ := ptInTruncatedSpaces 0
  have hTopos := IsInfinityTopos.truncatedArrowClass_sub_two_pullback isInfinityTopos_spaces.{0} 0
  have hId : IsTruncatedMorphism (-2) (SSet.Edge.id pt₀) := by
    rw [isTruncatedMorphism_neg_two_iff_isIso, SSet.HomotopyCategory.homMk_id]
    infer_instance
  refine ⟨hTopos.1, hTopos.2.1, hTopos.2.2.1,
    ⟨truncatedArrowClassFiberIso admitsFiniteColimits_op_spaces.{0}
      (by omega : (-2 : ℤ) ≤ 0) pt₀⟩,
    ⟨truncatedArrowClassCartFiberIso admitsFiniteColimits_op_spaces.{0}
      (by omega : (-2 : ℤ) ≤ 0) pt₀⟩,
    hId,
    (isTruncatedMorphism_truncatedObjects_iff admitsFiniteColimits_op_spaces.{0}
      (SSet.Edge.id pt₀)).1 hId⟩

/-- Positive witness 2 (`n = 1`, `k = -1` in `spaces.{0}`):
for monomorphisms (`(-1)`-truncated morphisms) in the `1`-topos `τ≤1 spaces.{0}`, both arrow
fibrations literally pull back from `spaces.{0}` and their fibers over the point `pt₁` identify
literally with the ambient fibers in `spaces.{0}`. -/
theorem spaces_one_truncated_monomorphism_witness :
    letI : (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let pt₁ := ptInTruncatedSpaces 1
    IsCartesianFibration
        (arrowClassTarget
          (truncatedArrowClass (-1) (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}))) ∧
      IsRightFibration
        (arrowClassPullbackTarget
          (truncatedArrowClass (-1) (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}))) ∧
      Nonempty
        ((arrowClassPullbackSubcategory
            (truncatedArrowClass (-1) (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1})) :
            SSet.{1}) ≅
          pullback (arrowClassPullbackTarget (truncatedArrowClass (-1) spaces.{0}))
            (truncatedObjects (1 : ℤ) spaces.{0}).ι) ∧
      Nonempty
        (pullback
            (arrowClassTarget
              (truncatedArrowClass (-1) (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1})))
            (SSet.const pt₁ : (Δ[0] : SSet.{1}) ⟶ (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1})) ≅
          pullback (arrowClassTarget (truncatedArrowClass (-1) spaces.{0}))
            (SSet.const pt₁.val : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) ∧
      Nonempty
        (pullback
            (arrowClassPullbackTarget
              (truncatedArrowClass (-1) (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1})))
            (SSet.const pt₁ : (Δ[0] : SSet.{1}) ⟶ (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1})) ≅
          pullback (arrowClassPullbackTarget (truncatedArrowClass (-1) spaces.{0}))
            (SSet.const pt₁.val : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) := by
  let : (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let pt₁ := ptInTruncatedSpaces 1
  have hTopos := IsInfinityTopos.truncatedArrowClass_sub_two_pullback isInfinityTopos_spaces.{0} 1
  exact ⟨hTopos.1, hTopos.2.1, hTopos.2.2.2,
    ⟨truncatedArrowClassFiberIso admitsFiniteColimits_op_spaces.{0}
      (by omega : (-1 : ℤ) ≤ 1) pt₁⟩,
    ⟨truncatedArrowClassCartFiberIso admitsFiniteColimits_op_spaces.{0}
      (by omega : (-1 : ℤ) ≤ 1) pt₁⟩⟩

/-- Negative boundary control (`k = n + 1` breaks domain `n`-truncation stability):
at `n = -1`, `k = 0`, the collapse morphism `discreteKan Bool ⟶ Δ[0]` in `spaces.{0}` is
`0`-truncated with `(-1)`-truncated target `Δ[0]`, yet its source `discreteKan Bool` is **not**
`(-1)`-truncated. Moreover, its lift to a non-identity edge in `τ≤0 spaces.{0}` is `0`-truncated
in `τ≤0 spaces.{0}` but **not** `(-1)`-truncated in `τ≤0 spaces.{0}`. -/
theorem boundary_control_bool_collapse_in_spaces :
    letI : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
    letI : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let p : (discreteKan Bool).obj ⟶ (Δ[0] : SSet.{0}) :=
      SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let e : SSet.Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) :=
      spacesEdge p
    IsTruncatedObject (-1) (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) ∧
      IsTruncatedMorphism 0 e ∧
      ¬ IsTruncatedObject (-1) (spaces.ofKan (discreteKan Bool)) ∧
      ∃ e₀ : SSet.Edge boolInZeroSpaces (ptInTruncatedSpaces 0),
        IsTruncatedMorphism 0 e₀ ∧ ¬ IsTruncatedMorphism (-1) e₀ := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let : (truncatedObjects (0 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let p : (discreteKan Bool).obj ⟶ (Δ[0] : SSet.{0}) :=
    SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let e : SSet.Edge (spaces.ofKan (discreteKan Bool)) (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) :=
    spacesEdge p
  have hTgtNegOne : IsTruncatedObject (-1) (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) :=
    isTruncatedObject_point_spaces (-1)
  have hTgtZero : IsTruncatedObject 0 (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0}))) :=
    isTruncatedObject_point_spaces 0
  have hSrcZero : IsTruncatedObject 0 (spaces.ofKan (discreteKan Bool)) :=
    (isTruncatedObject_spaces_iff 0 (discreteKan Bool).obj).2 (isHomotopyTruncated_zero_const Bool)
  have heZero : IsTruncatedMorphism 0 e :=
    (isTruncatedObject_source_iff_isTruncatedMorphism hTgtZero e).1 hSrcZero
  have hNotSrcNegOne : ¬ IsTruncatedObject (-1) (spaces.ofKan (discreteKan Bool)) := by
    rw [isTruncatedObject_spaces_iff (-1) (discreteKan Bool).obj]
    exact not_isHomotopyTruncated_neg_one_bool
  -- Lift `e` to an edge `e₀` in `τ≤0 spaces.{0}` since both endpoints are `0`-truncated.
  have hEdgeMem : e.edge ∈ (truncatedObjects 0 spaces.{0}).obj (op ⦋1⦌) := by
    have hRange : Subcomplex.range (SSet.yonedaEquiv.symm e.edge) ≤ truncatedObjects 0 spaces.{0} := by
      apply range_le_fullSubcategory_of_vertices (truncatedObjectProperty 0 spaces.{0})
      intro v
      rcases Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv v) with h0 | ⟨j, hj⟩
      · have hv : v = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.{1}.injective
            (h0.trans (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (0 : Fin 2)).symm)
        subst hv
        have hEval : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            spaces.ofKan (discreteKan Bool) := by
          have h1 := congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
          rwa [show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) =
            stdSimplex.obj₀Equiv.symm 0 from stdSimplex.obj₀Equiv.injective rfl] at h1
        change IsTruncatedObject 0 _
        rwa [hEval]
      · fin_cases j
        have hv : v = stdSimplex.obj₀Equiv.symm 1 :=
          stdSimplex.obj₀Equiv.{1}.injective
            (hj.trans (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (1 : Fin 2)).symm)
        subst hv
        have hEval : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            spaces.ofKan (KanCat.of (Δ[0] : SSet.{0})) := by
          have h0' := congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h0'
          rwa [show SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) =
            stdSimplex.obj₀Equiv.symm 1 from stdSimplex.obj₀Equiv.injective rfl] at h0'
        change IsTruncatedObject 0 _
        rwa [hEval]
    exact hRange (op ⦋1⦌) ⟨SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})), by
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge) = e.edge
      exact Equiv.apply_symm_apply _ _⟩
  let e₀ : SSet.Edge boolInZeroSpaces (ptInTruncatedSpaces 0) :=
    SSet.Edge.mk ⟨e.edge, hEdgeMem⟩
      (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq)
  have hMap : e₀.map (truncatedObjects 0 spaces.{0}).ι = e := SSet.Edge.ext rfl
  refine ⟨hTgtNegOne, heZero, hNotSrcNegOne, e₀, ?_, ?_⟩
  · exact (isTruncatedMorphism_truncatedObjects_iff admitsFiniteColimits_op_spaces.{0} e₀).2
      (hMap ▸ heZero)
  · intro hNegOne
    have hAmb : IsTruncatedMorphism (-1) e :=
      hMap ▸ (isTruncatedMorphism_truncatedObjects_iff admitsFiniteColimits_op_spaces.{0} e₀).1 hNegOne
    exact hNotSrcNegOne (isTruncatedObject_source_of_isTruncatedMorphism (le_refl (-1 : ℤ))
      hTgtNegOne hAmb)

end

end TruncatedSubcategoryLocalMorphismsExamples
