import HigherToposTheory

/-! Check the actual geometric localization, its tensor and the functor hF. -/

open CategoryTheory MonoidalCategory HigherToposTheory LeanFormalizations.Quasicategories

universe u v w t

namespace GeometricHomotopyEnrichmentTests

example : toGeometricHomotopyCategory.{u}.IsLocalization cgWeakEquivalences := inferInstance
noncomputable example : toGeometricHomotopyCategory.{u}.Monoidal := inferInstance

example {X Y X' Y' : CompactlyGeneratedWeakHausdorff.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : IsWeakHomotopyEquivalence (cgContinuousMap f))
    (hg : IsWeakHomotopyEquivalence (cgContinuousMap g)) :
    IsIso (toGeometricHomotopyCategory.map (f ⊗ₘ g)) :=
  Localization.inverts _ cgWeakEquivalences _ (cgWeakEquivalences_tensor f g hf hg)

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
  {E : TopologicalCategory.{u, t}}

example (C : TopologicalCategory.{u, v}) :
    geometricHomotopyFunctor (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} C) =
      EnrichedFunctor.id _ (geometricHomotopyEnrichment C) :=
  enrichedFunctorTransport_id _

example (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    (G : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} D E) :
    geometricHomotopyFunctor (EnrichedFunctor.comp _ F G) =
      EnrichedFunctor.comp _ (geometricHomotopyFunctor F) (geometricHomotopyFunctor G) :=
  enrichedFunctorTransport_comp _ F G

example (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)
    (x y : C) (h : IsWeakHomotopyEquivalence (cgContinuousMap (F.map x y))) :
    IsIso ((geometricHomotopyFunctor F).map x y) :=
  isIso_geometricHomotopyFunctor_map F x y h

-- Empty tensor factors need no choice of base point.
private def emptyCG : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Fin 0), isWeakHausdorff_of_t2 _⟩

example (Y : CompactlyGeneratedWeakHausdorff.{0}) :
    IsEmpty (ZerothHomotopy (emptyCG ⊗ Y).obj) := by
  constructor
  intro z
  induction z with
  | mk z => exact Fin.elim0 z.1

#print axioms HigherToposTheory.cgTensor_components_bijective
#print axioms HigherToposTheory.cgTensor_homotopyGroup_bijective
#print axioms HigherToposTheory.cgWeakEquivalences_tensor
#print axioms HigherToposTheory.isIso_geometricHomotopyFunctor_map

end GeometricHomotopyEnrichmentTests
