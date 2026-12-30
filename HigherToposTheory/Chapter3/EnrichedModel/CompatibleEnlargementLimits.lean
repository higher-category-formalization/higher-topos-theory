module

public import HigherToposTheory.Chapter3.EnrichedModel.BoundedInjectiveReplacement
public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementReflection

/-!
# Homotopy limits under a compatible model enlargement

The shared model presentation gives the actual injective lifting tests at
an original-universe rank and detects preservation of original-small
limits. This gives the top-cone comparison in
[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty Opposite
open HigherToposTheory.WeakExponentialLimit HigherToposTheory.EnrichedFunctorCategory

universe w v u u' a

namespace HigherToposTheory.EnrichedModel.CompatibleModelEnlargement

attribute [local instance] enrichedCategory

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [CartesianMonoidalCategory S] [SymmetricCategory S] [ModelCategory S]
  [CartesianMonoidalCategory S'] [SymmetricCategory S'] [ModelCategory S']
  {hS : IsExcellentModelCategory S} {hS' : IsExcellentModelCategory S'}
  {J : S ⥤ S'} [J.Monoidal] (h : CompatibleModelEnlargement hS hS' J)

include h

/-- Full faithfulness gives the limit universal property on maps from each
old object. The images of the shared generators detect the comparison isomorphism. -/
theorem preservesLimits : PreservesLimitsOfSize.{w, w} J := by
  let := hS.isLocallyPresentable
  let := hS'.isLocallyPresentable
  let : HasLimitsOfSize.{w, w} S := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{max w v, max w v} S' := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{w, w} S' := hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
  let ff := h.core.fullyFaithful
  refine { preservesLimitsOfShape := fun {_} _ ↦ { preservesLimit := fun {D} ↦ ?_ } }
  let k := limit.post D J
  have hbij (X : S) : Function.Bijective (fun f : J.obj X ⟶ J.obj (limit D) ↦ f ≫ k) := by
    constructor
    · intro f g e
      apply ff.homEquiv.symm.injective
      apply limit.hom_ext
      intro i
      apply ff.map_injective
      have hi := congrArg (fun l ↦ l ≫ limit.π (D ⋙ J) i) e
      simpa only [J.map_comp, Functor.FullyFaithful.homEquiv_symm_apply,
        Functor.FullyFaithful.map_preimage, Category.assoc, k, limit.post_π] using hi
    · intro f
      let c : Cone D :=
        { pt := X
          π :=
            { app := fun i ↦ ff.preimage (f ≫ limit.π (D ⋙ J) i)
              naturality := by
                intro i j e
                apply ff.map_injective
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                  J.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc]
                exact congrArg (f ≫ ·) (limit.w (D ⋙ J) e).symm } }
      refine ⟨J.map (limit.lift D c), ?_⟩
      apply limit.hom_ext
      intro i
      rw [Category.assoc, limit.post_π, ← J.map_comp, limit.lift_π]
      exact ff.map_preimage _
  have hgen := h.core.imageGen_isStrongGenerator
  have : Mono k := (hgen.isSeparating.mono_iff k).2 (by
    rintro _ ⟨X⟩
    exact (hbij X.1).1)
  have : IsIso k := hgen.isIso_of_mono k (by
    rintro _ ⟨X⟩
    exact (hbij X.1).2)
  exact preservesLimit_of_isIso_post (F := D) (G := J)

variable
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [(weakEquivalences S').IsMonoidal]

set_option backward.isDefEq.respectTransparency false in
/-- The enlarged injective replacement induces a weak equivalence on strict
limits for the shared model presentation. -/
theorem exists_injectiveFibrantReplacement_changeBaseLift
    {K : Type w} [SmallCategory K] :
    letI := hS.enrichedModel
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    ∀ (P : K ⥤ EnrichedCat.{w, u, w} S), IsInjectivelyFibrant P →
      ∃ T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} J),
        WeakEquivalence (limMap T.hom) := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  let := hS'.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
  let : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
  let := hS.isLocallyPresentable
  let := hS'.isLocallyPresentable
  let := hS.preservesColimits_tensorLeft
  let := hS.preservesColimits_tensorRight
  let := hS'.preservesColimits_tensorLeft
  let := hS'.preservesColimits_tensorRight
  let := hS.isLocallyPresentable_enrichedCat
  let := hS.hasColimitsOfSize_enrichedCat
  let := hS'.hasColimitsOfSize_enrichedCat
  let : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  let : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  let core : SharedSmallCore (changeBaseLift.{w, v} J) := h.core.liftEnriched
  let := core.preservesColimits
  let : Fact (Cardinal.lift.{v} core.rank).IsRegular :=
    ⟨Cardinal.IsRegular.lift core.rank_regular.out⟩
  let := core.isCardinalLocallyPresentable_target
  obtain ⟨μ, hμ, G, _, hG, hBounds⟩ := h.exists_smallPresentable_trivialGenerators_enrichedCat
  let : Fact μ.IsRegular := hμ
  let : Fact (Cardinal.lift.{v} μ).IsRegular := ⟨Cardinal.IsRegular.lift hμ.out⟩
  let ρ := Order.succ (max (max core.rank μ) Cardinal.aleph0)
  let hρ : Fact ρ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  let : Fact (Cardinal.lift.{v} ρ).IsRegular := ⟨Cardinal.IsRegular.lift hρ.out⟩
  have hCoreRank : core.rank ≤ ρ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hBoundRank : μ ≤ ρ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  let := IsCardinalLocallyPresentable.of_le (EnrichedCat.{max w v, u', max w v} S')
    (Cardinal.lift_le.2 hCoreRank)
  let := core.imageGen_small
  have hReflect : (trivialCofibrations (EnrichedCat.{max w v, u', max w v} S')).inverseImage
      (changeBaseLift.{w, v} J) ≤ trivialCofibrations (EnrichedCat.{w, u, w} S) :=
    fun _ _ _ hi ↦ h.trivialCofibrations_of_changeBaseLift hi
  intro P hP
  refine changeBaseLift_exists_replacement_of_boundedModelGenerators J h.core.fullyFaithful ρ G hG
    (fun a ↦ ⟨isCardinalPresentable_monotone _ (Cardinal.lift_le.2 hBoundRank) _ (hBounds a).1,
      isCardinalPresentable_monotone _ (Cardinal.lift_le.2 hBoundRank) _ (hBounds a).2⟩)
    core.imageGen core.imageGen_isStrongGenerator
    (fun X hX ↦ isCardinalPresentable_monotone _ (Cardinal.lift_le.2 hCoreRank) _
      (core.imageGen_presentable X hX)) ?_ hReflect P hP
  rintro _ ⟨a⟩
  exact ⟨a.val, ⟨Iso.refl _⟩⟩

section Limits

variable [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{max w v, max w v} S']

set_option backward.isDefEq.respectTransparency false in
/-- Compatible change of base preserves original-small homotopy limit cones. -/
theorem preservesHomotopyLimit_changeBaseLift
    {K : Type w} [SmallCategory K]
    {D : K ⥤ EnrichedCat.{w, u, w} S} {c : Cone D} :
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    IsHomotopyLimit c → IsHomotopyLimit ((changeBaseLift.{w, v} J).mapCone c) := by
  let := hS.enrichedModel
  let := hS.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
  let := hS'.enrichedModel
  let := hS'.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
  let : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
  let := h.preservesLimits
  refine changeBaseLift_preservesHomotopyLimit_of_compatibleReplacements J ?_
    h.exists_injectiveFibrantReplacement_changeBaseLift
  intro X Y f hf
  rw [weakEquivalence_iff, hS'.enrichedModel_weakEquivalences,
    h.enrichedWeakEquivalences_changeBaseLift_iff, ← hS.enrichedModel_weakEquivalences]
  exact (weakEquivalence_iff f).1 hf

/-- The original-small top-cone comparison for the compatible enlargement. -/
theorem preservesHomotopyLimit_topCone_changeBaseLift
    {A : Type w} [PartialOrder A] [OrderTop A] :
    letI := hS.enrichedModel
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    ∀ (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S), IsHomotopyLimit (topCone D) →
      IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} J)) := by
  intro D hD
  rw [← topCone_mapCone]
  exact h.preservesHomotopyLimit_changeBaseLift hD

/-- The localized top cone is a homotopy limit for a compatible enlargement
and any chosen enlarged localization interval. -/
theorem largeLocalizedDiagram_isHomotopyLimit_of_interval_of_preservesLimits
    [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
    [MonoidalClosed S]
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E' : EnrichedCat.{max w v, u', max w v} S'}
    (i' : walkingArrow (𝟙_ S') ⟶ E') (e' : E' ⟶ walkingIsomorphism.{max w v} S')
    (he' : i' ≫ e' = walkingArrowToIsomorphism.{max w v} S')
    (hi' : letI := hS'.enrichedModel; Cofibration i')
    (hwe' : letI := hS'.enrichedModel; WeakEquivalence e')
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    letI := hS'.hasColimitsOfSize_enrichedCat
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP i')) := by
  exact h.largeLocalizedDiagram_isHomotopyLimit_of_interval 𝒜 hA hAe C hP i' e' he' hi' hwe' hb
    h.preservesHomotopyLimit_topCone_changeBaseLift

end Limits

end HigherToposTheory.EnrichedModel.CompatibleModelEnlargement
