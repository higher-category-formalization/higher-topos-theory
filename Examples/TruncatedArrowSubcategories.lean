module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration

/-! Witnesses for HTT Notation 6.4.4.2 and Example 6.4.4.3.

In `Δ[1]` the nondegenerate arrow `0 → 1` is an object of `O^∞` but not of `O^0`, so it is not
final in its fiber of target evaluation. In the walking isomorphism the non-identity arrow is an
equivalence, so it is an object of `O^0` and is final in its fiber. The walking isomorphism has
pullbacks, so its subcategories `O^n` and `O^(n)` have Cartesian and right fibrant target
projections. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.TruncatedArrowSubcategories

noncomputable section

/-! ### The nondegenerate arrow of `Δ[1]` -/

private theorem noDescendingEdge {a b : (Δ[1] : SSet.{0}) _⦋0⦌} (e : Edge a b)
    (ha : a 0 = 1) (hb : b 0 = 0) : False := by
  have hs : e.edge 0 = 1 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.src_eq).trans ha
  have ht : e.edge 1 = 0 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.tgt_eq).trans hb
  have le : e.edge 0 ≤ e.edge 1 := stdSimplex.monotone_apply e.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

private theorem identity_not_mem_zero : 𝟙 (Δ[1] : SSet.{0}) ∉ truncatedArrows Δ[1] 0 := by
  rw [mem_truncatedArrows_zero_iff, isIso_homMk_iff_nonempty_invStruct]
  rintro ⟨I⟩
  exact noDescendingEdge I.inv rfl rfl

/-- The arrow `0 → 1` of `Δ[1]` is `∞`-truncated but not an equivalence: the classes for
`n = 0` and `n = ∞` differ. -/
example : 𝟙 (Δ[1] : SSet.{0}) ∈ truncatedArrows Δ[1] ⊤ ∧
    𝟙 (Δ[1] : SSet.{0}) ∉ truncatedArrows Δ[1] 0 :=
  ⟨by simp, identity_not_mem_zero⟩

/-- Its vertex of `O_{Δ[1]}` is not final in the fiber of target evaluation over `1`. -/
example : ¬ IsFiberFinal (arrowEndpoint (Δ[1] : SSet.{0}) 1)
    ((arrowVertexEquiv Δ[1]).symm (𝟙 (Δ[1] : SSet.{0}))) := by
  rw [← mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal]
  intro h
  have h' := (mem_fullSubcategory_obj_zero _ _).1 h
  change arrowVertexEquiv _ ((arrowVertexEquiv _).symm _) ∈ _ at h'
  rw [Equiv.apply_symm_apply] at h'
  exact identity_not_mem_zero h'

/-! ### The walking isomorphism -/

private abbrev walk := coherentIso.{0}

private def walkEdge : (Δ[1] : SSet.{0}) ⟶ walk := yonedaEquiv.symm coherentIso.hom.edge

private theorem walkEdge_mem_zero : walkEdge ∈ truncatedArrows walk 0 := by
  rw [mem_truncatedArrows_zero_iff, walkEdge, Equiv.apply_symm_apply]
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom.ofEq rfl⟩

/-- The non-identity arrow of the walking isomorphism is final in its fiber of target
evaluation. -/
example : IsFiberFinal (arrowEndpoint walk 1) ((arrowVertexEquiv walk).symm walkEdge) := by
  rw [← mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal]
  refine (mem_fullSubcategory_obj_zero _ _).2 ?_
  change arrowVertexEquiv _ ((arrowVertexEquiv _).symm _) ∈ _
  rw [Equiv.apply_symm_apply]
  exact walkEdge_mem_zero

private theorem walk_pullbacks :
    ∀ p : (Λ[2, 2] : SSet.{0}) ⟶ walk, ∃ c, IsInfinityLimit p c := by
  let : walk.KanComplex := coherentIso_kanComplex
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.1
  apply isCartesianFibration_of_quasicategoryIsofibrations_of_kanComplex
  rw [← show arrowEndpoints walk ≫ snd walk walk = arrowEndpoint walk 1 from lift_snd _ _]
  exact SSet.quasicategoryIsofibrations.comp_mem _ _ (quasicategoryIsofibrations_arrowEndpoints _)
    (SSet.quasicategoryIsofibrations.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct walk walk)
        terminalIsTerminal) (SSet.quasicategoryIsofibrations_terminal_from walk))

/-- The walking isomorphism has pullbacks, so for every `n` target evaluation is Cartesian on
`O^n` and right fibrant on `O^(n)`. -/
example (n : ℕ∞) : IsCartesianFibration (arrowClassTarget (truncatedArrows walk n)) ∧
    IsRightFibration (arrowClassPullbackTarget (truncatedArrows walk n)) :=
  ⟨isCartesianFibration_truncatedArrowTarget n walk_pullbacks,
    isRightFibration_truncatedArrowPullbackTarget n walk_pullbacks⟩

end

end HigherToposTheory.Examples.TruncatedArrowSubcategories
