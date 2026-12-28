module

public import HigherToposTheory.Chapter7.CalibratedValuativeQuotient
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.ProperDirectImage

import HigherToposTheory.Chapter7.CoherentSpaceProperGlobalSections
import HigherToposTheory.Chapter7.LocallyCompactProductToposPullback
import HigherToposTheory.Chapter7.ProperGeometricMorphismComposition
import HigherToposTheory.Chapter7.ProperTopologicalMaps
import HigherToposTheory.Chapter7.SpectralValuativeCellLike

/-!
# Proper direct images from coherent spaces

A continuous map from a small coherent space to a locally compact Hausdorff space
induces a proper geometric morphism on sheaves of spaces. The graph is a closed
embedding. Projection away from the coherent factor is proper by the product
pullback in `RTop` and properness of coherent global sections.

This is the graph and projection argument of
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=803)
for the properness clause, with a specialization to the calibrated valuation map.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace Topology SSet NNReal
open LeanFormalizations.Quasicategories
  (ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open scoped Simplicial
open HigherToposTheory.ProperGeometricMorphisms

universe u

namespace HigherToposTheory

/-- A continuous map from a small coherent space to a locally compact Hausdorff space
induces a proper geometric morphism on space-valued sheaves. -/
theorem isProperGeometricMorphism_coherent_to_locallyCompactHausdorff
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} Y] [CompactSpace X] [QuasiSeparatedSpace X]
    [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y] (p : C(X, Y)) :
    IsProperGeometricMorphism (sheafGeometricMorphism.{u} p) := by
  have hY : IsLocallyCompactHTT Y := (isLocallyCompactHTT_iff_locallyCompactSpace Y).2 inferInstance
  obtain ⟨σ, hTop, _, _, hBottom, hPB⟩ :=
    LocallyCompactProductToposPullback.exists_isPullbackSquare_locallyCompactProduct_spaces
      (X := Y) (Y := X) hY
  have hπ : IsProperGeometricMorphism
      (sheafGeometricMorphism.{u} (ContinuousMap.fst : C(Y × X, Y))) := by
    let b := (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom
    refine isProperGeometricMorphism_of_isPullbackSquare (b ≫ σ) ((isPullbackSquare_swap σ).2 hPB)
      ?_ ?_ (CoherentSpaceProperGlobalSections.isProperGeometricMorphism_of_sheavesOfSpace_to_spaces X
        (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism X))
    · simpa only [squareLeftEdge, squareTopEdge, b, ← ι₀_braiding_eq_leftCylinderEndpoint,
        Category.assoc, SymmetricCategory.symmetry_assoc] using hTop
    · simpa only [squareRightEdge, squareBottomEdge, b, ← ι₁_braiding_eq_leftCylinderEndpoint,
        Category.assoc, SymmetricCategory.symmetry_assoc] using hBottom
  let g : C(X, Y × X) := p.prodMk (ContinuousMap.id X)
  have hg : IsClosedEmbedding g := by
    refine ⟨(Homeomorph.prodComm X Y).isEmbedding.comp (isEmbedding_graph p.continuous), ?_⟩
    have hr : Set.range g = Set.ofPred (fun z : Y × X ↦ z.1 = p z.2) := by
      ext ⟨y, x⟩
      constructor
      · rintro ⟨a, ha⟩
        change (p a, a) = (y, x) at ha
        exact (congrArg Prod.fst ha).symm.trans (congrArg (p ∘ Prod.snd) ha)
      · intro h
        exact ⟨x, Prod.ext h.symm rfl⟩
    rw [hr]
    exact isClosed_eq continuous_fst (p.continuous.comp continuous_snd)
  let gₘ := sheafGeometricMorphism.{u} g
  let πₘ := sheafGeometricMorphism.{u} (ContinuousMap.fst : C(Y × X, Y))
  let c := GeometricMorphism.comp.{u, u + 1} gₘ πₘ
  have hc : IsProperGeometricMorphism c :=
    ProperGeometricMorphismComposition.isProperGeometricMorphism_comp (p := gₘ) (q := πₘ)
      (ProperTopologicalMaps.isProperGeometricMorphism_of_isClosedEmbedding_small hg) hπ
  apply (isProperGeometricMorphism_iff_of_areHomotopic
    (p := c) (p' := sheafGeometricMorphism.{u} p) ?_).1 hc
  change AreHomotopic (sheafDirectImage g spaces.{u} ≫
    sheafDirectImage (ContinuousMap.fst : C(Y × X, Y)) spaces.{u}) (sheafDirectImage p spaces.{u})
  rw [← sheafDirectImage_comp]
  exact AreHomotopic.refl _

namespace CalibratedValuativeQuotient.CalibrationData

open BoundedSpectrum

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A] [TopologicalSpace X]
  [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]
  [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)

/-- The calibrated valuation map of a coherent rational-topology family induces a proper
geometric direct image on sheaves of spaces. -/
theorem isProperGeometricMorphism_pointMap
    (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v) :
    IsProperGeometricMorphism (sheafGeometricMorphism.{u} (uliftContinuousMap.{u, u + 1} (D.pointMap hTop))) :=
  SpectralValuativeCellLike.isProperGeometricMorphism_of_coherent_to_locallyCompact_t2
    (D.pointMap hTop)

end CalibratedValuativeQuotient.CalibrationData
end HigherToposTheory
