module

import HigherToposTheory.Chapter6.GroupoidResolutionMappings
import LeanFormalizations.Quasicategories.JoinExtensions

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.GroupoidResolutionMappings

open HigherToposTheory.GroupoidResolution
open LeanFormalizations.Quasicategories
  (simplicialJoinStdIso_zero_zero_inl simplicialJoinStdIso_zero_zero_inr)

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev C := (Δ[1] : SSet.{0})
private abbrev K := (simplexCategoryNerve.{0}).op

private def zero : C _⦋0⦌ := SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2))

/-- The ordinary diagram stays at vertex zero, with the actual augmentation at vertex one. -/
private def movingCone : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ C :=
  simplicialJoinBifunctor.map (SSet.stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom

private def moving : AugmentedSimplicialObjectIn C :=
  (augmentedSimplicialObjectConeEquiv C).symm movingCone

private theorem movingCone_eq : augmentedSimplicialObjectConeEquiv C moving = movingCone :=
  (augmentedSimplicialObjectConeEquiv C).apply_symm_apply movingCone

private theorem moving_forget : moving.forget = SSet.const zero := by
  rw [← augmentedSimplicialObjectConeEquiv_inl, movingCone_eq, movingCone, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc]
  have h : simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :=
    by
      change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ _ = _
      exact simplicialJoinStdIso_zero_zero_inl
  have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) = SSet.const zero := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [h, hδ, SSet.comp_const]

example : moving.augmentationVertex = (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  rw [← augmentedSimplicialObjectConeEquiv_inr, movingCone_eq, movingCone, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp]
  change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ _ = _
  exact simplicialJoinStdIso_zero_zero_inr

private theorem moving_groupoid : IsGroupoidObject moving.forget := by
  rw [moving_forget]
  exact isGroupoidObject_const zero

-- The proof uses a realization of the constant groupoid underlying the moving
-- target. Its original augmentation goes to the other endpoint of the interval.
example : ∃ (V : AugmentedSimplicialObjectIn C)
    (f : (Δ[1] : SSet.{0}) ⟶ augmentedSimplicialObjectCategory C),
    IsGeometricRealization moving.forget V ∧ ExhibitsGroupoidResolution f ∧
      IsIso (precomposition f (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C moving)) := by
  obtain ⟨V, hV, _⟩ := isEffectiveGroupoid_const zero
  have hR : IsGeometricRealization moving.forget V := ⟨hV.1.trans moving_forget.symm, hV.2⟩
  have hG : IsGroupoidResolution V := by
    refine ⟨hR.2, ?_⟩
    rw [hR.1]
    exact moving_groupoid
  let f : (Δ[1] : SSet.{0}) ⟶ augmentedSimplicialObjectCategory C :=
    SSet.const (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C V)
  have hEnd (i : Fin 2) : endpointDiagram f i = V := by
    unfold endpointDiagram
    dsimp only [f]
    rw [SSet.comp_const, SSet.yonedaEquiv_const, Equiv.symm_apply_apply]
  have hf : ExhibitsGroupoidResolution f := by
    refine ⟨?_, ?_, fun W _ ↦ isIso_precomposition_const _ _⟩
    · rw [hEnd]
      exact hG.1
    · rw [hEnd]
      exact hG
  exact ⟨V, f, hR, hf, hf.isIso_precomposition_of_realization moving V moving_groupoid hR⟩

end

end HigherToposTheory.Examples.GroupoidResolutionMappings
