module

import HigherToposTheory.Chapter2.NerveSimplices
import all HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # Marked vertices in the banded-gerbe pullback -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.GerbeCohomologyClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem point_functorOfMapToNerve {A : SSet.{u + 1}} {B : Type (u + 1)}
    [Category.{u + 1} B] (χ : A ⟶ nerve B) (v : A _⦋0⦌) :
    SSet.const v ≫ χ =
      NerveSimplices.point ((functorOfMapToNerve χ).obj (HomotopyCategory.mk v)) := by
  apply NerveSimplices.pointEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change (SSet.yonedaEquiv (SSet.const v ≫ χ)).obj 0 = _
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

private noncomputable def bandedGerbeVertexOfMark
    {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B]
    {c₀ : B} (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B)
    (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
    (μ : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) ⟶ c₀) :
    (bandedGerbesPullback n χ (Over.forget c₀)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const f) (NerveSimplices.point (Over.mk μ)) (by
    rw [point_functorOfMapToNerve, NerveSimplices.point_map]
    rfl))

private theorem bandedGerbeVertexOfMark_fst
    {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B] {c₀ : B}
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B)
    (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
    (μ : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) ⟶ c₀) :
    (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) (bandedGerbeVertexOfMark χ f μ) = f := by
  unfold bandedGerbeVertexOfMark
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]

private theorem bandedGerbeVertexOfMark_snd
    {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B] {c₀ : B}
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B)
    (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌)
    (μ : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) ⟶ c₀) :
    ((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌)
      (bandedGerbeVertexOfMark χ f μ)).obj 0 = Over.mk μ := by
  unfold bandedGerbeVertexOfMark
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact nerveEquiv.apply_symm_apply (Over.mk μ)

end HigherToposTheory.RelativeBandFunctor
