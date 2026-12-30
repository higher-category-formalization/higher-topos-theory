module

import HigherToposTheory.Chapter5.PresheafRestrictionYoneda
import all Examples.PresheafRestrictionAdjunction
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PresheafYonedaChange
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaComparison
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaCone
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedYonedaFamilyComparison

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgePointedLift

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.presheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

open PresheafRestrictionWitness
private abbrev x₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev x₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
example : ¬ Mono collapse.{u} := PresheafRestrictionWitness.collapse_not_mono

example : x₀.{u} ≠ x₁.{u} := by
  intro h
  have he := congrArg stdSimplex.obj₀Equiv h
  simp only [x₀, x₁, Equiv.apply_symm_apply] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

example : collapse.{u}.app (op ⦋0⦌) x₀ = collapse.{u}.app (op ⦋0⦌) x₁ := by
  apply stdSimplex.objEquiv.injective
  exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

example :
    uncurry (printedYonedaChange collapse.{u}).h =
      (α_ ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op)
        ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u})) (Δ[1] : SSet.{u + 1})).inv ≫
        printedYonedaHomPrism collapse.{u} :=
  printedYonedaChange_uncurry collapse

example :
    HEq ((homMap collapse.{u} (originalPairObject x₁ x₁)).app (op ⦋0⦌) (printedYonedaIdentity x₁))
      (printedYonedaIdentity (collapse.{u}.app (op ⦋0⦌) x₀)) := by
  have h : collapse.{u}.app (op ⦋0⦌) x₁ = collapse.{u}.app (op ⦋0⦌) x₀ := by
    apply stdSimplex.objEquiv.injective
    exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
  rw [← h]
  exact printedYonedaHomPrism_identity collapse x₁

private abbrev d : (Δ[0] : SSet.{u}) _⦋0⦌ := collapse.{u}.app (op ⦋0⦌) x₀

private def collapseCommaIdentity : (Δ[0] : SSet.{u + 1}) ⟶ originalComma collapse.{u} d :=
  pullback.lift (SSet.const (printedYonedaEvaluationVertex x₁))
    (actualPointOvercategoryIdentity (printedYonedaEvaluationVertex d)) (by
      rw [SSet.const_comp, imageEvaluationVertex, actualPointOvercategoryIdentity_projection]
      congr 1)

set_option backward.isDefEq.respectTransparency false in
example :
    lift (SSet.const (yonedaEquiv collapseCommaIdentity.{u})) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        printedCommaShortSource collapse.{u} x₀ d =
      lift (SSet.const (printedYonedaEvaluationVertex x₁, ULift.up x₀)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        printedYonedaHomPrism collapse.{u} := by
  have h : collapseCommaIdentity.{u} ≫ commaProjection collapse d =
      SSet.const (printedYonedaEvaluationVertex x₁) := pullback.lift_fst _ _ _
  have hc : (SSet.const (yonedaEquiv collapseCommaIdentity.{u}) : (Δ[1] : SSet.{u + 1}) ⟶ _) ≫
      commaProjection collapse d = SSet.const (printedYonedaEvaluationVertex x₁) := by
    rw [SSet.const_comp, ← yonedaEquiv_comp, h, yonedaEquiv_const]
  rw [printedCommaShortSource, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst, hc]
      rfl
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      rfl
  · simp

example : List Lean.Name :=
  [``pushforward, ``pushforwardUnit, ``pushforwardCounit, ``printedYonedaChange,
   ``printedYonedaExtensionFamily, ``printedYonedaCommaBase_identity_pointed,
   ``exists_printedCommaStrictCone, ``printedCommaCone_identity_pointed,
   ``exists_printedCommaIdentityTransport, ``PointwiseFamily.exists_sourceFixedComparison]

/-- The two distinct original inputs of a nonmonic map admit the literal
pointed bridge lifts into their shared chosen image identity. -/
example : ¬ Mono collapse.{u} ∧ x₀.{u} ≠ x₁.{u} ∧
    ∃ (l₀ l₁ : (Δ[1] : SSet.{u + 1}) ⟶ pointedSpaces.{u}),
      l₀ ≫ pointedSpacesProjection = identityBridge collapse.{u} x₀ ∧
      l₁ ≫ pointedSpacesProjection = identityBridge collapse.{u} x₁ ∧
      stdSimplex.δ (1 : Fin 2) ≫ l₀ = targetClassifierPoint x₀ ∧
      stdSimplex.δ (1 : Fin 2) ≫ l₁ = targetClassifierPoint x₁ ∧
      stdSimplex.δ (0 : Fin 2) ≫ l₀ = targetClassifierPoint d.{u} ∧
      stdSimplex.δ (0 : Fin 2) ≫ l₁ = targetClassifierPoint d.{u} := by
  have hd : imageVertex collapse.{u} x₁ = d.{u} := by
    apply stdSimplex.objEquiv.injective
    exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm
  obtain ⟨l₀, hb₀, hs₀, ht₀⟩ := printedCommaIdentityBridgeLift_original collapse.{u} x₀
  obtain ⟨l₁, hb₁, hs₁, ht₁⟩ := printedCommaIdentityBridgeLift_original collapse.{u} x₁
  refine ⟨collapse_not_mono, ?_, l₀, l₁, hb₀, hb₁, hs₀, hs₁, ht₀, ht₁.trans ?_⟩
  · intro h
    have he := congrArg stdSimplex.obj₀Equiv h
    simp only [x₀, x₁, Equiv.apply_symm_apply] at he
    exact (by decide : (0 : Fin 2) ≠ 1) he
  · exact congrArg targetClassifierPoint hd


end
end HigherToposTheory.presheaves
