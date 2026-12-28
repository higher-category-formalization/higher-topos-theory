module

import HigherToposTheory

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.SliceClassification (sliceOver sliceProj)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : Lean.Name :=
  ``HigherToposTheory.IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover

attribute [local instance] quasicategory_simplicialOvercategory

example {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    {A U : Y _⦋0⦌} (f : Y.Edge A U) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ sliceOver U) (hc : IsColimitDiagram c)
    {t : (sliceOver U) _⦋0⦌} (ht : IsFinal (sliceOver U) t)
    (e : (sliceOver U).Edge (colimitConeApex c) t) (he : IsEffectiveEpimorphism e)
    (hCharts : ∀ k : K _⦋0⦌,
      let V := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
      ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver V) (sliceOver U))
        (_ : IsQuasicategoryLeftAdjoint (sliceProj V) π.inverseImage),
        IsEtaleLocallyConstantCompact (π.inverseImage.app (op ⦋0⦌) (overcategoryVertex f))) :
    IsEtaleLocallyConstantCompact (overcategoryVertex f) :=
  IsEtaleLocallyConstantCompact.of_effectiveEpimorphicCover
    (isInfinityTopos_simplicialOvercategory hY U) c hc ht e he hCharts
