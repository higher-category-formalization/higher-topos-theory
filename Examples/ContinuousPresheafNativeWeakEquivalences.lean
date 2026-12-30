module

import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafNativeWeakEquivalences
import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityFibrantReduction

/-! The image of the walking-isomorphism collapse is a native weak equivalence. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

namespace HigherToposTheory.Examples.ContinuousPresheafNativeWeakEquivalences

universe w u a

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [(weakEquivalences S).IsMonoidal]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]

/-- The lifted collapse of the walking isomorphism to the point is a native weak
equivalence. Its object map identifies the images of the two distinct objects. -/
example (hS : IsExcellentModelCategory S)
    (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable S ρ]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S) :
    let V := (isContinuous.{w, max (w + 1) a} S ρ).FullSubcategory
    let F := toContinuousPresheaves.{w, max (w + 1) a} S ρ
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
      (μ : Cardinal.{w}) [Fact μ.IsRegular] (_ : core.rank ≤ μ)
      (H : Bool → MorphismProperty (EnrichedCat.{w, u, w} S))
      (_ : ∀ b, Small.{w} (H b).toSet)
      (_ : ∀ b (g : (H b).toSet), IsCardinalPresentable g.1.left μ)
      (_ : ∀ b (g : (H b).toSet), IsCardinalPresentable g.1.right μ)
      (_ : (H true).rlp = trivialFibrations (EnrichedCat.{w, u, w} S))
      (_ : (H false).rlp = fibrations (EnrichedCat.{w, u, w} S)),
      let lift := (changeBaseLift.{w, max (w + 1) a} F).map (walkingIsomorphismToPoint S)
      enrichedWeakEquivalences V lift ∧ ¬ Function.Injective lift.obj := by
  dsimp only
  intro core μ _ hμ H hH hL hR hI' hJ'
  let := hS.isLocallyPresentable_enrichedCat
  let := isLocallyPresentable_enrichedContinuousPresheaves.{w, u, a} hS ρ
  let := hS.enrichedModel
  have hCollapse : WeakEquivalence (walkingIsomorphismToPoint S) :=
    weakEquivalence_walkingIsomorphismToPoint hS.enrichedModel_weakEquivalences
  have hLift :=
    (core.imageModelStructure_map_iff μ hμ H hH hL hR hI' hJ' (walkingIsomorphismToPoint S)).1.2
      ((weakEquivalence_iff _).1 hCollapse)
  refine ⟨hS.imageModelStructure_weakEquivalences_le_enrichedWeakEquivalences_continuousPresheaves
    ρ κ hκ G hG hleft hright hI hJ core μ hμ H hH hL hR hI' hJ' _ hLift, fun hinj ↦ ?_⟩
  exact walkingIsomorphism_source_ne_target S
    (congrArg ULift.down
      (@hinj (ULift.up WalkingIsomorphismObject.source) (ULift.up WalkingIsomorphismObject.target) rfl))

end HigherToposTheory.Examples.ContinuousPresheafNativeWeakEquivalences
