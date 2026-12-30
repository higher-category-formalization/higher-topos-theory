module

import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftWeakEquivalences
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityFibrantReduction
import HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.FilteredUniverse

open CategoryTheory MonoidalCategory HomotopicalAlgebra SSet
open HigherToposTheory.EnrichedModel
open LeanFormalizations.Quasicategories.EnrichedEquivalence
open scoped Simplicial

namespace HigherToposTheory.Examples.ChangeBaseLiftWeakEquivalences

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan
  preservesColimits_tensorLeft_sset preservesColimits_tensorRight_sset

private def pointInWalkingIsomorphism :
    (point SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}) ⟶
      (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0}) :=
  selectObject SSet.{0} WalkingIsomorphismObject.source

private theorem ssetULift_preservesBaseWeakEquivalences {X Y : SSet.{0}} (f : X ⟶ Y)
    (hf : WeakEquivalence f) : WeakEquivalence (SSet.uliftFunctor.{1, 0}.map f) :=
  (weakEquivalence_iff _).2
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{0, 1} f).2
      ((weakEquivalence_iff _).1 hf))

/-- The inclusion of a single object into the walking isomorphism is still an
enriched equivalence after localized change of base and universe enlargement.
The original target object remains outside the literal image of the object map. -/
theorem pointInWalkingIsomorphism_changeBaseLift :
    let L := changeBaseLift.{0, 1} SSet.uliftFunctor.{1, 0}
    IsEquivalence (transport (homotopyBase SSet.{1}) (L.map pointInWalkingIsomorphism)) ∧
      ¬ Function.Surjective (L.map pointInWalkingIsomorphism).obj := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  have : WeakEquivalence (walkingIsomorphismToPoint SSet.{0}) :=
    weakEquivalence_walkingIsomorphismToPoint
      isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences
  have hcomp : pointInWalkingIsomorphism ≫ walkingIsomorphismToPoint SSet.{0} = 𝟙 _ :=
    point_hom_ext rfl
  have h : WeakEquivalence pointInWalkingIsomorphism :=
    weakEquivalence_of_postcomp_of_fac hcomp
  have hOriginal : IsEquivalence (transport (homotopyBase SSet.{0}) pointInWalkingIsomorphism) :=
    (enrichedWeakEquivalences_iff_localizedEnrichedEquivalence _).1
      (isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences ▸
        (weakEquivalence_iff _).1 h)
  refine ⟨localizedEnrichedEquivalence_changeBaseLift SSet.uliftFunctor.{1, 0}
    ssetULift_preservesBaseWeakEquivalences hOriginal, ?_⟩
  intro hSurj
  obtain ⟨⟨⟨⟩⟩, he⟩ := hSurj (ULift.up WalkingIsomorphismObject.target)
  exact walkingIsomorphism_source_ne_target SSet.{0} (congrArg ULift.down he)

end

end HigherToposTheory.Examples.ChangeBaseLiftWeakEquivalences
