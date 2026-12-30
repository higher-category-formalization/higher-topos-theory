module

import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafNativeGenerators
import HigherToposTheory.Chapter3.EnrichedModel.ContinuousPresheafNativeModel
import HigherToposTheory.Chapter1.HomotopyLimitFinalDiagram
import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityFibrantReduction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone

/-! The bounded native tests on an empty-to-point arrow and a moving cospan. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel HigherToposTheory.PresentableUniverseCore
  HigherToposTheory.PresentableUniverseCartesian HigherToposTheory.PresentableUniverseCartesianColimits
open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

universe w u v

namespace HigherToposTheory.Examples.ContinuousPresheafNativeGenerators

attribute [local instance] enrichedCategory

variable {S : Type u} [Category.{w} S] [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [(weakEquivalences S).IsMonoidal]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]

/-- An arrow that adds the first object cannot lie in the weak saturation
of the bounded native tests. Its old source has no object that could witness
essential surjectivity. -/
example (hS : IsExcellentModelCategory S)
    (ρ : Cardinal.{w}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable S ρ]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty S) (hG : ∀ b, Small.{w} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.1.right κ)
    (hI : (G true).rlp = trivialFibrations S) (hJ : (G false).rlp = fibrations S) :
    let V := (isContinuous.{w, max (w + 1) v} S ρ).FullSubcategory
    let F := toContinuousPresheaves.{w, max (w + 1) v} S ρ
    let M := EnrichedCat.{max (w + 1) v, (max (w + 1) v) + 1, max (w + 1) v} V
    let L := changeBaseLift.{w, max (w + 1) v} F
    letI := hS.isLocallyPresentable
    letI := hS.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{w, v} S ρ
    letI := (sharedSmallCore.{w, v} S ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := imageModelStructure_weakEquivalences_isMonoidal ρ
      hS.weakEquivalences_isStableUnderFilteredColimits hS.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
    letI := preservesColimit_empty_tensorLeft.{w, v} S ρ hS.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{w, v} S ρ hS.preservesColimits_tensorLeft
    ∀ (native : ModelCategory M)
      (_ : letI := native; cofibrations M = enrichedCofibrations V)
      (_ : letI := native; weakEquivalences M = enrichedWeakEquivalences V)
      (μ : Cardinal.{w}) [Fact μ.IsRegular] (_ : ρ ≤ μ)
      (H : MorphismProperty (EnrichedCat.{w, u, w} S)) (_ : Small.{w} H.toSet)
      (_ : H.rlp = fibrations (EnrichedCat.{w, u, w} S))
      (_ : ∀ a : H.toSet, IsCardinalPresentable a.val.left μ ∧ IsCardinalPresentable a.val.right μ),
      ¬ weakSaturation.{max (w + 1) v} (SharedSmallCore.imageGenerators.{w, max (w + 1) v} L H)
        (L.map (addObject S)) := by
  dsimp only
  intro native hC hW μ _ hμ H hH hHr hHp hSat
  let := hS.isLocallyPresentable
  let := hS.enrichedModel
  obtain ⟨_, hSatEq, _⟩ := hS.boundedNativeGenerators_continuousPresheaves.{w, u, v}
    ρ κ hκ G hG hleft hright hI hJ native hC hW μ hμ H hH hHr hHp
  have hOld := hS.reflects_nativeEnrichedTrivialCofibrations_continuousPresheaves.{w, v, u}
    ρ κ hκ G hG hleft hright hI hJ native hC hW (addObject S) (hSatEq.symm ▸ hSat)
  have hWeakOld : enrichedWeakEquivalences S (addObject S) :=
    hS.enrichedModel_weakEquivalences ▸ hOld.2
  obtain ⟨x, _⟩ := hWeakOld.2.mem_essImage
    (homotopyObject (homotopyBase S) (C := EnrichedModel.point S) PUnit.unit)
  exact PEmpty.elim (show PEmpty from x)

/-- Collapsing the walking isomorphism onto the point gives a native weak
equivalence and a homotopy-limit cospan in the generated model. -/
example {T : Type u} [Category.{0} T] [CartesianMonoidalCategory T] [SymmetricCategory T]
    [ModelCategory T] [(weakEquivalences T).IsMonoidal]
    [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
    [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
    (hT : IsExcellentModelCategory T)
    (ρ : Cardinal.{0}) [Fact ρ.IsRegular] [IsCardinalLocallyPresentable T ρ]
    (κ : Cardinal.{0}) [Fact κ.IsRegular] (hκ : ρ ≤ κ)
    (G : Bool → MorphismProperty T) (hG : ∀ b, Small.{0} (G b).toSet)
    (hleft : ∀ b (g : (G b).toSet), IsCardinalPresentable g.val.left κ)
    (hright : ∀ b (g : (G b).toSet), IsCardinalPresentable g.val.right κ)
    (hI : (G true).rlp = trivialFibrations T) (hJ : (G false).rlp = fibrations T) :
    let V := (isContinuous.{0, max 1 v} T ρ).FullSubcategory
    let F := toContinuousPresheaves.{0, max 1 v} T ρ
    let M := EnrichedCat.{max 1 v, (max 1 v) + 1, max 1 v} V
    let L := changeBaseLift.{0, max 1 v} F
    letI := hT.isLocallyPresentable
    letI := hT.isLocallyPresentable_enrichedCat
    letI := hT.enrichedModel
    letI := isLocallyPresentable_continuousPresheaves.{0, v} T ρ
    letI := isLocallyPresentable_enrichedContinuousPresheaves.{0, u, v} hT ρ
    letI : HasLimitsOfSize.{max 1 v, max 1 v} M := hasLimitsOfSize_of_isLocallyPresentable
    letI : HasLimitsOfSize.{0, 0} M := hasLimitsOfSizeShrink.{0, 0, max 1 v, max 1 v} _
    letI := (sharedSmallCore.{0, v} T ρ).imageModelStructure κ hκ G hG hleft hright hI hJ
    letI := imageModelStructure_weakEquivalences_isMonoidal ρ
      hT.weakEquivalences_isStableUnderFilteredColimits hT.preservesColimits_tensorLeft
      κ hκ G hG hleft hright hI hJ
    letI := preservesColimit_empty_tensorLeft.{0, v} T ρ hT.preservesColimits_tensorLeft
    letI := preservesColimit_empty_tensorRight.{0, v} T ρ hT.preservesColimits_tensorLeft
    ∀ (core : SharedSmallCore.{0, max 1 v} L)
      (μ : Cardinal.{0}) [Fact μ.IsRegular] (hμ : core.rank ≤ μ)
      (H : Bool → MorphismProperty (EnrichedCat.{0, u, 0} T))
      (hH : ∀ b, Small.{0} (H b).toSet)
      (hL : ∀ b (g : (H b).toSet), IsCardinalPresentable g.val.left μ)
      (hR : ∀ b (g : (H b).toSet), IsCardinalPresentable g.val.right μ)
      (hI' : (H true).rlp = trivialFibrations (EnrichedCat.{0, u, 0} T))
      (hJ' : (H false).rlp = fibrations (EnrichedCat.{0, u, 0} T)),
      let f := L.map (walkingIsomorphismToPoint T)
      let c := PullbackCone.mk (f := f) (g := f) (𝟙 _) (𝟙 _)
      letI := core.imageModelStructure μ hμ H hH hL hR hI' hJ'
      IsHomotopyLimit c ∧ enrichedWeakEquivalences V f ∧ ¬ Function.Injective f.obj := by
  dsimp only
  intro core μ _ hμ H hH hL hR hI' hJ'
  let V := (isContinuous.{0, max 1 v} T ρ).FullSubcategory
  let M := EnrichedCat.{max 1 v, (max 1 v) + 1, max 1 v} V
  let F := toContinuousPresheaves.{0, max 1 v} T ρ
  let L := changeBaseLift.{0, max 1 v} F
  let := hT.isLocallyPresentable
  let := hT.isLocallyPresentable_enrichedCat
  let := hT.enrichedModel
  let := isLocallyPresentable_enrichedContinuousPresheaves.{0, u, v} hT ρ
  let : HasLimitsOfSize.{max 1 v, max 1 v} M := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{0, 0} M := hasLimitsOfSizeShrink.{0, 0, max 1 v, max 1 v} _
  let := core.imageModelStructure μ hμ H hH hL hR hI' hJ'
  let f := L.map (walkingIsomorphismToPoint T)
  let c := PullbackCone.mk (f := f) (g := f) (𝟙 _) (𝟙 _)
  have hOld := weakEquivalence_walkingIsomorphismToPoint hT.enrichedModel_weakEquivalences
  have : WeakEquivalence f := (weakEquivalence_iff _).2
    ((core.imageModelStructure_map_iff μ hμ H hH hL hR hI' hJ' _).1.2
      ((weakEquivalence_iff _).1 hOld))
  have hTerminal : IsTerminal WalkingCospan.one := by
    refine IsTerminal.ofUniqueHom (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    cases j with
    | none => exact 𝟙 WalkingCospan.one
    | some j => exact WidePullbackShape.Hom.term j
  have hc : IsHomotopyLimit c := by
    apply isHomotopyLimit_of_isTerminal hTerminal
    intro j
    cases j with
    | none => change WeakEquivalence (𝟙 _ ≫ f); infer_instance
    | some j => cases j <;> change WeakEquivalence (𝟙 _) <;> infer_instance
  obtain ⟨_, hW⟩ := hT.imageModelStructure_nativeClasses_continuousPresheaves.{0, u, v}
    ρ κ hκ G hG hleft hright hI hJ core μ hμ H hH hL hR hI' hJ'
  refine ⟨hc, hW ▸ (weakEquivalence_iff f).1 inferInstance, ?_⟩
  intro hInjective
  exact walkingIsomorphism_source_ne_target T
    (congrArg ULift.down
      (@hInjective (ULift.up WalkingIsomorphismObject.source) (ULift.up WalkingIsomorphismObject.target) rfl))

end HigherToposTheory.Examples.ContinuousPresheafNativeGenerators
