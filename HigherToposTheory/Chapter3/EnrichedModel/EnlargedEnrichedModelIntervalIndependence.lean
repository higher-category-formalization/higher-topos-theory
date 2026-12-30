module

public import HigherToposTheory.Chapter3.EnrichedModel.EnlargedEnrichedModelLocalizationLimits
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordGluing

import all HigherToposTheory.Chapter3.EnrichedModel.TransportedLocalizationInterval

/-! # Interval independence in an enlarged enriched-category model -/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.WeakExponentialLimit HigherToposTheory.EnrichedFunctorCategory

universe w v u u' a

namespace HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory EnrichedCoproducts.hasCoproducts

private theorem weakEquivalence_sigmaMap_of_under_cofibrations
    {M : Type u} [Category.{w} M] [ModelCategory M]
    {W : Type w} [HasCoproductsOfShape W M]
    {A B₁ B₂ : M} {i₁ : A ⟶ B₁} {i₂ : A ⟶ B₂} [Cofibration i₁] [Cofibration i₂]
    {f : B₁ ⟶ B₂} (hf : i₁ ≫ f = i₂) [WeakEquivalence f] :
    WeakEquivalence (Limits.Sigma.map fun _ : W ↦ f) := by
  let sum := IsPushout.of_hasPushout i₁ i₂
  let d := factorizationData (cofibrations M) (trivialFibrations M)
    (sum.desc f (𝟙 B₂) (by simpa using hf))
  let k₁ := pushout.inl i₁ i₂ ≫ d.i
  let k₂ := pushout.inr i₁ i₂ ≫ d.i
  have h₁ : k₁ ≫ d.p = f := by
    change (pushout.inl i₁ i₂ ≫ d.i) ≫ d.p = f
    rw [Category.assoc, d.fac]
    exact sum.inl_desc _ _ _
  have h₂ : k₂ ≫ d.p = 𝟙 B₂ := by
    change (pushout.inr i₁ i₂ ≫ d.i) ≫ d.p = _
    rw [Category.assoc, d.fac]
    exact sum.inr_desc _ _ _
  have : Cofibration k₁ := (cofibration_iff _).2
    ((cofibrations M).comp_mem _ _ ((cofibrations M).of_isPushout sum (mem_cofibrations i₂)) d.hi)
  have : Cofibration k₂ := (cofibration_iff _).2
    ((cofibrations M).comp_mem _ _ ((cofibrations M).of_isPushout sum.flip (mem_cofibrations i₁)) d.hi)
  have : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have : WeakEquivalence k₁ := weakEquivalence_of_postcomp_of_fac h₁
  have : WeakEquivalence k₂ := weakEquivalence_of_postcomp_of_fac h₂
  have hCoproduct₂ : (Limits.Sigma.map fun _ : W ↦ k₂) ≫ (Limits.Sigma.map fun _ : W ↦ d.p) = 𝟙 _ := by
    refine Limits.Sigma.hom_ext _ _ fun w ↦ ?_
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, ← Category.assoc, h₂,
      Category.id_comp, Category.comp_id]
  have : WeakEquivalence (Limits.Sigma.map fun _ : W ↦ d.p) := weakEquivalence_of_precomp_of_fac hCoproduct₂
  have hCoproduct₁ : (Limits.Sigma.map fun _ : W ↦ k₁) ≫ (Limits.Sigma.map fun _ : W ↦ d.p) =
      (Limits.Sigma.map fun _ : W ↦ f) := by
    refine Limits.Sigma.hom_ext _ _ fun w ↦ ?_
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, ← Category.assoc, h₁,
      Limits.Sigma.ι_map]
  rw [← hCoproduct₁]
  infer_instance

section Comparison

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w, u, w} V)]

/-- A weak equivalence under the walking arrow between two cofibrant
attachments induces a weak equivalence on their actual family pushouts. -/
theorem weakEquivalence_enrichedLocalizationIntervalMap_of_model
    {E₁ E₂ C : EnrichedCat.{w, u, w} V}
    {i₁ : walkingArrow (𝟙_ V) ⟶ E₁} {i₂ : walkingArrow (𝟙_ V) ⟶ E₂}
    [Cofibration i₁] [Cofibration i₂] (f : E₁ ⟶ E₂) (hf : i₁ ≫ f = i₂) [WeakEquivalence f]
    {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C)) :
    WeakEquivalence (enrichedLocalizationIntervalMap f hf ψ) := by
  let F := Limits.Sigma.map fun _ : W ↦ f
  have : WeakEquivalence F := weakEquivalence_sigmaMap_of_under_cofibrations hf
  have hF : (Limits.Sigma.map fun _ : W ↦ i₁) ≫ F = (Limits.Sigma.map fun _ : W ↦ i₂) := by
    refine Limits.Sigma.hom_ext _ _ fun w ↦ ?_
    dsimp only [F]
    rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, ← Category.assoc, hf,
      Limits.Sigma.ι_map]
  apply WalkingWordGluing.under_weak (isPushout_enrichedLocalization i₁ ψ)
    (isPushout_enrichedLocalization i₂ ψ) F hF (enrichedLocalizationIntervalMap f hf ψ) ?_
    (toEnrichedLocalization_intervalMap f hf ψ)
  refine Limits.Sigma.hom_ext _ _ fun w ↦ ?_
  dsimp only [F]
  rw [Limits.Sigma.ι_comp_desc_assoc, enrichedLocalizationCell_intervalMap,
    Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc]

end Comparison

section Diagram

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] [CartesianMonoidalCategory T] [HasInitial T]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
  [ModelCategory (EnrichedCat.{max w v, u', max w v} T)]
  [IsLocallyPresentable.{max w v} (EnrichedCat.{max w v, u', max w v} T)]
  [HasLimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} T)]
  [HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} T)]

/-- The localized restriction diagram has a homotopy limit for one
localization interval exactly when it does for another in the same model. -/
theorem largeLocalizedDiagram_isHomotopyLimit_iff_interval_of_model
    (J : S ⥤ T) [J.LaxMonoidal]
    {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜] (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {I G : MorphismProperty (EnrichedCat.{max w v, u', max w v} T)}
    [IsSmall.{max w v} I] [IsSmall.{max w v} G]
    (hI : I.rlp = trivialFibrations _) (hG : G.rlp = fibrations _)
    (first second : EnrichedLocalizationInterval.{max w v, u'} T) :
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP first.i)) ↔
      IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP second.i)) := by
  let d := factorizationData (cofibrations (EnrichedCat.{max w v, u', max w v} T))
    (trivialFibrations _) (walkingArrowToIsomorphism.{max w v} T)
  have : Cofibration d.i := (cofibration_iff _).2 d.hi
  have : Fibration d.p := (fibration_iff _).2 d.hp.1
  have : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have h (E : EnrichedLocalizationInterval.{max w v, u'} T) :
      IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP E.i)) ↔
        IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP d.i)) := by
    let := E.cof
    let := E.we
    let sq : CommSq d.i E.i d.p E.e := ⟨d.fac.trans E.fac.symm⟩
    have : WeakEquivalence sq.lift := weakEquivalence_of_postcomp_of_fac sq.fac_right
    exact isHomotopyLimit_topCone_iff_lift.{w, v} hI hG
      (largeLocalizedDiagramIntervalComparison.{w, v} J hAe C hP sq.lift sq.fac_left)
      (fun x ↦ weakEquivalence_enrichedLocalizationIntervalMap_of_model sq.lift sq.fac_left
        (largeFamily (𝒜 := 𝒜) J (C.obj x.unop)))
  exact (h first).trans (h second).symm

end Diagram

end HigherToposTheory.EnrichedModel
