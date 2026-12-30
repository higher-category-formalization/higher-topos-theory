module

import HigherToposTheory.Chapter6.UniversalColimitsTheorem

/-!
# Narrow-import public API and multi-step composition tests for `UniversalColimitsTheorem`
-/

namespace UniversalColimitsTheoremImportsTest

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory
open HigherToposTheory.SmallColimitDescent
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

section PublicApiCheck

#check @HigherToposTheory.SmallColimitDescent.prL_admitsSmallLimitsOfSize
#check @HigherToposTheory.SmallColimitDescent.prL_ι_preservesSmallLimitsOfSize
#check @HigherToposTheory.SmallColimitDescent.isLimitDiagram_prL_iff_comp_ι
#check @HigherToposTheory.SmallColimitDescent.isColimitDiagram_largePrLOp_iff_comp_ι
#check @HigherToposTheory.SmallColimitDescent.preservesSmallColimits_largePrLOp_iff_comp_ι
#check @HigherToposTheory.SmallColimitDescent.universalColimits_tfae_prL
#check @HigherToposTheory.SmallColimitDescent.universalColimits_tfae_prL_of_isIndAccessible
#check @HigherToposTheory.SmallColimitDescent.exists_largePrLOp_classifier_of_isInfinityTopos
#check @HigherToposTheory.SmallColimitDescent.universalColimits_conditions_of_isInfinityTopos

end PublicApiCheck

noncomputable section MultiStepDerivations

universe u₁ u₂

/-- Multi-step derivation 1 (in independent universe `u₁`): chaining
`universalColimits_tfae_prL_of_isIndAccessible`,
`preservesSmallColimits_largePrLOp_iff_comp_ι`, and
`isColimitDiagram_largePrLOp_iff_comp_ι` to deduce that for any literally `Ind_κ`-presentable
quasicategory `X` satisfying small-colimit descent, target evaluation `Fun(Δ¹, X) ⟶ X` admits a
classifier `χ : ulift X ⟶ largePrLOp.{u₁}` sending every `u₁`-small colimit cocone `q` in
`ulift X` to a cocone in `largePrLOp.{u₁}` that is a colimit cocone both intrinsically in
`largePrLOp.{u₁}` and in `ambientOppositeCatInfinity.{u₁ + 1}`, while also forcing locality of all
morphisms of `X`. -/
theorem indAccessible_descent_yields_ambient_and_intrinsic_classifier_colimits
    {X : SSet.{u₁ + 1}} [X.Quasicategory]
    (hAcc : IsIndAccessible.{u₁} X)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{u₁, u₁ + 1} X)
    (hDescent : ∀ (K : SSet.{u₁ + 1}) [FunctorToTypes.Small.{u₁} K]
      (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u₁ + 1})).obj X),
      IsColimitDiagram (α ≫ arrowEndpoint X 1) →
      IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
      (IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α)) :
    LocalMorphismClasses.IsLocalMorphismClass.{u₁ + 1, u₁}
        (Set.univ : Set ((Δ[1] : SSet.{u₁ + 1}) ⟶ X)) ∧
      ∃ χ : (SSet.uliftFunctor.{u₁ + 2, u₁ + 1}).obj X ⟶ largePrLOp.{u₁},
        ClassifiesCartesianFibration (arrowEndpoint X 1) (χ ≫ largePrLOp.{u₁}.ι) ∧
        PresheafAmbient.PreservesSmallColimits.{u₁, u₁ + 2} (χ ≫ largePrLOp.{u₁}.ι) ∧
        ∀ {K : SSet.{u₁ + 2}} [FunctorToTypes.Small.{u₁} K]
          (q : simplicialJoin K (Δ[0] : SSet.{u₁ + 2}) ⟶
            (SSet.uliftFunctor.{u₁ + 2, u₁ + 1}).obj X),
          IsColimitDiagram q →
            IsColimitDiagram (q ≫ χ) ∧ IsColimitDiagram ((q ≫ χ) ≫ largePrLOp.{u₁}.ι) := by
  have hTfae := universalColimits_tfae_prL_of_isIndAccessible hAcc hColim
  have h2 : HasSmallUniversalColimits.{u₁ + 1, u₁} X ∧
      LocalMorphismClasses.IsLocalMorphismClass.{u₁ + 1, u₁}
        (Set.univ : Set ((Δ[1] : SSet.{u₁ + 1}) ⟶ X)) :=
    (hTfae.out 4 2).1 hDescent
  have hLoc := h2.2
  obtain ⟨χ, hClass, hPres⟩ := (hTfae.out 4 3).1 hDescent
  have hPresAmb : PresheafAmbient.PreservesSmallColimits.{u₁, u₁ + 2} (χ ≫ largePrLOp.{u₁}.ι) :=
    (preservesSmallColimits_largePrLOp_iff_comp_ι χ).1 hPres
  refine ⟨hLoc, χ, hClass, hPresAmb, fun {_} _ q hq ↦ ?_⟩
  have hAmbCol : IsColimitDiagram ((q ≫ χ) ≫ largePrLOp.{u₁}.ι) := by
    simpa only [Category.assoc] using hPresAmb q hq
  exact ⟨(isColimitDiagram_largePrLOp_iff_comp_ι (q ≫ χ)).2 hAmbCol, hAmbCol⟩

/-- Multi-step derivation 2 (in independent universe `u₂`): chaining
`exists_largePrLOp_classifier_of_isInfinityTopos`, `universalColimits_tfae_prL`,
`prL_admitsSmallLimitsOfSize`, `prL_ι_preservesSmallLimitsOfSize`, and
`isLimitDiagram_prL_iff_comp_ι` to show that every `u₂`-small diagram `d : K ⟶ prL.{u₂}` admits a
limit cone preserved and reflected by `prL.{u₂}.ι`, while any ∞-topos `Y` in `SSet.{u₂ + 1}` gets
Cartesian arrow pushouts and colimit descent by feeding its `largePrLOp.{u₂}`-classifier back
through `universalColimits_tfae_prL`. -/
theorem topos_classifier_roundtrip_and_prL_preserved_reflected_limits
    {Y : SSet.{u₂ + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u₂, u₂ + 1} Y)
    (hYPres : IsPresentableQuasicategory.{u₂, u₂ + 1} Y)
    {K : SSet.{u₂ + 2}} [FunctorToTypes.Small.{u₂} K] (d : K ⟶ prL.{u₂}) :
    HasCartesianArrowPushouts Y ∧
      (∀ (J : SSet.{u₂ + 1}) [FunctorToTypes.Small.{u₂} J]
        (α : simplicialRightCone J ⟶ (ihom (Δ[1] : SSet.{u₂ + 1})).obj Y),
        IsColimitDiagram (α ≫ arrowEndpoint Y 1) →
        IsCartesianTransformation (simplicialRightConeDiagram.app J ≫ α) →
        (IsColimitDiagram (α ≫ arrowEndpoint Y 0) ↔ IsCartesianTransformation α)) ∧
      ∃ q : simplicialLeftCone K ⟶ prL.{u₂},
        simplicialLeftConeDiagram.app K ≫ q = d ∧
        IsLimitDiagram (q ≫ prL.{u₂}.ι) ∧
        ∀ q' : simplicialLeftCone K ⟶ prL.{u₂},
          IsLimitDiagram (q' ≫ prL.{u₂}.ι) → IsLimitDiagram q' := by
  have h3 := exists_largePrLOp_classifier_of_isInfinityTopos hY
  have hTfae := universalColimits_tfae_prL hYPres
  have h1 : HasSmallUniversalColimits.{u₂ + 1, u₂} Y ∧ HasCartesianArrowPushouts Y :=
    (hTfae.out 3 1).1 h3
  have hPush := h1.2
  have hDesc := (hTfae.out 3 4).1 h3
  obtain ⟨q, hqBase, hqLim⟩ := prL_admitsSmallLimitsOfSize.{u₂} d
  have hqLimAmb : IsLimitDiagram (q ≫ prL.{u₂}.ι) :=
    prL_ι_preservesSmallLimitsOfSize.{u₂} q hqLim
  exact ⟨hPush, hDesc, q, hqBase, hqLimAmb,
    fun q' hq' ↦ (isLimitDiagram_prL_iff_comp_ι q').2 hq'⟩

end MultiStepDerivations

end UniversalColimitsTheoremImportsTest
