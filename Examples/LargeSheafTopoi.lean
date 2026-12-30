module

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.LargeSheafTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Large stalks

Every point `p` of an ∞-topos `X` extends to a point of the ∞-topos `Shv_{Ŝ}(X)` in the larger
universe: the stalk functor `p^* : X ⟶ 𝒮` extends to a left exact functor `Shv_{Ŝ}(X) ⟶ Ŝ` which
preserves the colimits of the larger universe. This combines HTT Remarks 6.3.5.17 and 6.3.5.18 with
the equivalence `Shv_{Ŝ}(𝒮) ≃ Ŝ`.

The example is the stalk at `0` of the sheaves on the real line. The inverse image of the resulting
large point extends the stalk functor, preserves colimits indexed by simplicial sets of the larger
universe, and is left exact. The theorems of `Chapter6/LargeUniverseToposSheaves.lean` on ∞-topoi of
presheaves and on inverse images with a left adjoint are not used for the real line.
-/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open scoped Simplicial

universe u

private theorem exists_largePoint {X : SSet.{u + 1}} [X.Quasicategory] (p : InfinityToposPoint X) :
    ∃ q : InfinityToposPoint.{u + 1} (largeSheaves.{u} X : SSet.{u + 2}),
      AreHomotopic (smallToLargeSheaves.{u} X ≫ q.inverseImage)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map p.inverseImage ≫
          smallToLargeSheaves.{u} spaces.{u} ≫ spacesLargeSheavesRestriction.{u}) := by
  let ρ := spacesLargeSheavesRestriction.{u}
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse ρ).1
    categoricalEquivalences_spacesLargeSheavesRestriction
  obtain ⟨φ, hφ, h₃, -⟩ := exists_geometricMorphism_of_equivalence isInfinityTopos_spaces.{u + 1}
    isInfinityTopos_largeSheaves_spaces.{u} ((categoricalEquivalences_iff_exists_inverse s).2
      ⟨ρ, h₂, h₁⟩)
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h₁
  have h₄ : AreHomotopic φ.inverseImage ρ := by
    have h := (h₁.comp_right φ.inverseImage).symm.trans ((Category.assoc ρ s _) ▸ h₃.comp_left ρ)
    rwa [Category.id_comp, Category.comp_id] at h
  refine ⟨φ.comp (largeGeometricMorphism p), ?_⟩
  change AreHomotopic (_ ≫ (largeGeometricMorphism p).inverseImage ≫ φ.inverseImage) _
  rw [← Category.assoc, ← Category.assoc]
  exact ((areHomotopic_smallToLargeSheaves_largeGeometricMorphism p).comp_right _).trans
    (h₄.comp_left _)

/-- The stalk at `0` of sheaves of large spaces on the ∞-topos of sheaves of spaces on `ℝ`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} ℝ) spaces.{0}
    let : X.Quasicategory := (isInfinityTopos_sheavesOfSpace (ULift.{1} ℝ)).quasicategory
    ∃ T : (largeSheaves.{0} X : SSet.{2}) ⟶ spaces.{1},
      PresheafAmbient.PreservesSmallColimits.{1} T ∧ IsLeftExact T ∧
        AreHomotopic (smallToLargeSheaves.{0} X ≫ T)
          ((SSet.uliftFunctor.{2, 1}).map (pointOfSpace (X := ULift.{1} ℝ) ⟨0⟩).inverseImage ≫
            smallToLargeSheaves.{0} spaces.{0} ≫ spacesLargeSheavesRestriction.{0}) := by
  intro X _
  obtain ⟨q, hq⟩ := exists_largePoint (pointOfSpace (X := ULift.{1} ℝ) ⟨0⟩)
  exact ⟨q.inverseImage, fun c hc ↦ q.adjunction.isColimitDiagram_comp c hc, q.leftExact, hq⟩
