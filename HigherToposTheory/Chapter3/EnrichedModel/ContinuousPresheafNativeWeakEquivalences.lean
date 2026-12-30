module

public import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafLocalizationLimits
public import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.NativeEnrichedModelComparison

/-! # Native enriched weak equivalences in the Cartesian presheaf enlargement -/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian
open HigherToposTheory.PresentableUniverseCartesianColimits
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

universe w u a

namespace HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [(weakEquivalences S).IsMonoidal]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]

/-- For the Cartesian continuous-presheaf enlargement of an excellent source, the
generated enriched weak equivalences are native enriched weak equivalences computed
in the actual generated base model. The shared enriched core can be the one used
for the generated localized limits. -/
theorem IsExcellentModelCategory.imageModelStructure_weakEquivalences_le_enrichedWeakEquivalences_continuousPresheaves
    (hS : IsExcellentModelCategory S)
    (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable S ρ]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S) :
    let V := (isContinuous.{w, max (w + 1) a} S ρ).FullSubcategory
    let F := toContinuousPresheaves.{w, max (w + 1) a} S ρ
    let M := EnrichedCat.{max (w + 1) a, (max (w + 1) a) + 1, max (w + 1) a} V
    letI := hS.isLocallyPresentable
    letI := hS.isLocallyPresentable_enrichedCat
    letI := hS.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{w, a} S ρ
    letI := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, a} hS ρ
    letI := (sharedSmallCore.{w, a} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    letI : (weakEquivalences V).IsMonoidal :=
      imageModelStructure_weakEquivalences_isMonoidal ρ
        hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
        κ hκ G hG hleft hright hI hJ
    ∀ (core : SharedSmallCore.{w, max (w + 1) a} (changeBaseLift.{w, max (w + 1) a} F))
      (μ : Cardinal.{w}) [Fact μ.IsRegular] (hμ : core.rank ≤ μ)
      (H : Bool → MorphismProperty (EnrichedCat.{w, u, w} S))
      (hH : ∀ b, Small.{w} (H b).toSet)
      (hL : ∀ b (g : (H b).toSet), IsCardinalPresentable g.1.left μ)
      (hR : ∀ b (g : (H b).toSet), IsCardinalPresentable g.1.right μ)
      (hI' : (H true).rlp = trivialFibrations (EnrichedCat.{w, u, w} S))
      (hJ' : (H false).rlp = fibrations (EnrichedCat.{w, u, w} S)),
      letI := core.imageModelStructure μ hμ H hH hL hR hI' hJ'
      weakEquivalences M ≤ enrichedWeakEquivalences V := by
  dsimp only
  let V := (isContinuous.{w, max (w + 1) a} S ρ).FullSubcategory
  let F := toContinuousPresheaves.{w, max (w + 1) a} S ρ
  let := hS.isLocallyPresentable
  let := hS.isLocallyPresentable_enrichedCat
  let := hS.enrichedModel
  let := isLocallyPresentable_continuousPresheaves.{w, a} S ρ
  let := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, a} hS ρ
  let base := sharedSmallCore.{w, a} S ρ
  let := base.imageModelStructure κ hκ G hG hleft hright hI hJ
  let : (weakEquivalences V).IsMonoidal :=
    imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
  let := base.imageModelStructure_weakEquivalences_filtered κ hκ G hG hleft hright hI hJ
    hS.weakEquivalences_isStableUnderFilteredColimits
  let (X : V) := preservesColimitsOfSize_tensorLeft.{w, a} S ρ hS.preservesColimits_tensorLeft X
  let (X : V) := preservesColimitsOfSize_tensorRight.{w, a} S ρ hS.preservesColimits_tensorLeft X
  have hF {X Y : S} (f : X ⟶ Y) (hf : WeakEquivalence f) : WeakEquivalence (F.map f) :=
    (weakEquivalence_iff _).2
      ((base.imageModelStructure_map_iff κ hκ G hG hleft hright hI hJ f).1.2
        ((weakEquivalence_iff _).1 hf))
  intro core μ _ hμ H hH hL hR hI' hJ'
  exact core.imageModelStructure_weakEquivalences_le_enrichedWeakEquivalences μ hμ H hH hL hR
    hI' hJ' hF hS.enrichedModel_weakEquivalences

end HigherToposTheory.EnrichedModel
