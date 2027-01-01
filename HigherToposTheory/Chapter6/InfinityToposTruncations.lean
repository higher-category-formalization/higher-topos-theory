module

public import HigherToposTheory.Chapter6.MoorePostnikovTruncation
public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.InfinityToposConnectivity

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.DiagramsIntoTruncated
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-!
# Bounded-dimension lifting

An input for the proof of HTT Proposition 6.3.6.6 that is not specific to it.

## Main results

- `hasLiftingProperty_of_mono_of_hasDimensionLE`: a map with the right lifting property against
  `(∂Δ[k]).ι` for all `k ≤ m` has the right lifting property against every monomorphism whose target
  has dimension `≤ m`.

That `spaces.{u}` and presheaf ∞-categories are ∞-topoi is taken from
`HigherToposTheory.Chapter7.InfinityToposPoints` (`isInfinityTopos_spaces`,
`isInfinityTopos_of_iso_presheaves`).

Truncations with connective units in an ∞-topos are taken from
`HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity`
(`IsInfinityTopos.exists_isLocalizationMorphism_truncated`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  exists_edge_of_homotopyCategory_hom
  isIso_toKanHomotopyCategory_map_iff_of_kan quasicategory_op
  simplicialJoin simplicialJoinBifunctor simplicialJoinInl simplicialJoinInr
  simplicialJoinInl_naturality simplicialJoinInr_naturality
  simplicialJoinUnderLeftAdjunction simplicialJoinStdIso simplicialJoinAssociator)

noncomputable section

/-! ### Section 1: Lifting against monomorphisms of bounded dimension -/

section BoundedDimensionLifting

/-- A map `p : X ⟶ Y` that has the right lifting property against `(∂Δ[k]).ι` for all `k ≤ m`
has the right lifting property against any monomorphism `i : A ⟶ B` whose target `B` has
dimension `≤ m`. -/
theorem hasLiftingProperty_of_mono_of_hasDimensionLE
    {X Y A B : SSet.{u}} (p : X ⟶ Y) (m : ℕ)
    (hp : ∀ k : ℕ, k ≤ m → HasLiftingProperty (boundary.{u} k).ι p)
    (i : A ⟶ B) [Mono i] [B.HasDimensionLE m] :
    HasLiftingProperty i p := by
  let W : MorphismProperty SSet.{u} := fun _ _ j ↦ HasLiftingProperty j p
  let R := SSet.relativeCellComplexOfMono i
  -- Only cells actually attached by i must have the lifting property.
  have hCell (s : R.Cells) : W (boundary.{u} s.j).ι := by
    let c : SSet.relativeCellComplexOfMono.Cell i s.j := s.k
    exact hp s.j (B.dim_le_of_nonDegenerate ⟨c.simplex, c.nonDegenerate⟩ m)
  have hW : W.rlp p := fun _ _ _ h ↦ h
  exact MorphismProperty.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u}
    W ℕ i ⟨R.transfiniteCompositionOfShape' hCell⟩ p hW

end BoundedDimensionLifting

end

end HigherToposTheory
