module

import HigherToposTheory.Chapter7.FiniteLimitProductKan
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import Mathlib.Data.Fintype.Order
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (isFinal_stdSimplexOne_one)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.FiniteLimitProductKanExamples

open FiniteLimitProductKan

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem hasLimits_nerve {U : Type u} [CompleteLattice U] : admitsFiniteLimits (nerve U) := by
  intro K _ p
  let a := sInf (Set.range (posetNerveEval p))
  let w : (Δ[0] : SSet.{u}) ⟶ nerve U := SSet.const (nerveEquiv.symm a)
  have hw (x : (Δ[0] : SSet.{u}) _⦋0⦌) : posetNerveEval w x = a := by
    change a = a
    rfl
  let pq : { pq : ((Δ[0] : SSet.{u}) ⟶ nerve U) × (K ⟶ nerve U) //
      ∀ x y, posetNerveEval pq.1 x ≤ posetNerveEval pq.2 y } :=
    ⟨(w, p), fun x y ↦ by rw [hw]; exact sInf_le ⟨y, rfl⟩⟩
  let c := (nervePosetJoinHomEquiv Δ[0] K U).symm pq
  have hi : simplicialJoinInl Δ[0] K ≫ c = w := nervePosetJoinHomEquiv_symm_inl pq
  have hj : simplicialJoinInr Δ[0] K ≫ c = p := nervePosetJoinHomEquiv_symm_inr pq
  refine ⟨c, hj, (isLimitDiagram_nerve_iff c).2 ?_⟩
  have hv : leftConeApex c = a := by
    change posetNerveEval (simplicialJoinInl Δ[0] K ≫ c) (stdSimplex.obj₀Equiv.symm 0) = a
    rw [hi, hw]
  rw [hj, hv]
  exact isGLB_sInf _

private theorem hasLimits_of_iso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (e : A ≅ B) (h : admitsFiniteLimits B) :
    admitsFiniteLimits A := by
  intro K _ p
  obtain ⟨c, hc, hl⟩ := h K (p ≫ e.hom)
  refine ⟨c ≫ e.inv, ?_, (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hl⟩
  rw [← Category.assoc, hc, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem walkingHasLimits : admitsFiniteLimits (Δ[1] : SSet.{0}) := by
  let : CompleteLattice (ULift.{0} (Fin 2)) := Fintype.toCompleteLattice _
  exact hasLimits_of_iso (stdSimplex.isoNerve 1) hasLimits_nerve

private theorem squareHasLimits : admitsFiniteLimits ((Δ[1] : SSet.{0}) ⊗ Δ[1]) := by
  let : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).Quasicategory := quasicategory_tensor _ _
  let : CompleteLattice (ULift.{0} (Fin 2 × Fin 2)) := Fintype.toCompleteLattice _
  exact hasLimits_of_iso (prodStdSimplex.isoNerve 1 1) hasLimits_nerve

private abbrev walkingArrow : SSet.{0} := Δ[1]
private abbrev square : SSet.{0} := walkingArrow ⊗ walkingArrow
private abbrev arrow : walkingArrow ⟶ walkingArrow := 𝟙 walkingArrow

private theorem source_eq_zero : arrowSource arrow = stdSimplex.obj₀Equiv.symm 0 := by
  rw [arrowSource, Category.comp_id, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]

private theorem target_eq_one : arrowTarget arrow = stdSimplex.obj₀Equiv.symm 1 := by
  rw [arrowTarget, Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]

private theorem arrowSource_ne_target : arrowSource arrow ≠ arrowTarget arrow := by
  rw [source_eq_zero, target_eq_one]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  exact fun h ↦ hn (stdSimplex.obj₀Equiv.symm.injective h)

private theorem squareQuasicategory : square.Quasicategory := quasicategory_tensor _ _

/-- Both nonidentity legs of the lower corner move exactly one coordinate. -/
example :
    arrowSource arrow ≠ arrowTarget arrow ∧
    firstProductLeg ≫ productCone (𝟙 square) arrow arrow =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) arrow ∧
    secondProductLeg ≫ productCone (𝟙 square) arrow arrow =
      lift arrow (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  have hlegs := productCone_legs (𝟙 square) arrow arrow
  exact ⟨arrowSource_ne_target, by simpa only [Category.comp_id, source_eq_zero] using hlegs⟩

/-- The identity on the square satisfies the product test at the two walking
arrows and the right Kan condition in their original outgoing comma. -/
example :
    IsLimitDiagram (productCone (𝟙 square) arrow arrow) ∧
    IsLimitDiagram (axisCommaCone (𝟙 square) (squareSource arrow arrow)) := by
  let : square.Quasicategory := squareQuasicategory
  have ht := finiteLimitProductKan_tfae walkingHasLimits walkingHasLimits squareHasLimits (𝟙 square)
  have h₁ : preservesFiniteLimits (𝟙 square) := by
    intro K _ c hc
    rwa [Category.comp_id]
  have h₂ := (ht.out 1 2).1 h₁
  have h₃ := (ht.out 1 3).1 h₁
  have hf : LeanFormalizations.Quasicategories.IsFinal walkingArrow (arrowTarget arrow) :=
    target_eq_one.symm ▸ isFinal_stdSimplexOne_one
  exact ⟨h₂.2 arrow arrow hf hf,
    h₃.2 (squareSource arrow arrow)⟩

end
end HigherToposTheory.FiniteLimitProductKanExamples
