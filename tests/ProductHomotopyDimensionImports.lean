module

import HigherToposTheory.Chapter5.ProductPresheaves
import HigherToposTheory.Chapter7.ProductHomotopyDimension

open CategoryTheory Limits HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``isQuasicategoryLeftAdjoint_piMap,
  ``isFullyFaithful_piMap,
  ``factorInclusion,
  ``isQuasicategoryLeftAdjoint_π,
  ``isLimitDiagram_pi_iff,
  ``isFinal_pi_iff,
  ``isLeftExact_pi_iff,
  ``isInfinityTopos_pi,
  ``isLeftExact_π,
  ``productGeometricMorphism,
  ``presheavesSmallSigmaIso_hom_π,
  ``isLeftExact_and_preservesColimits_pi_iff,
  ``isEffectiveEpimorphism_pi_iff,
  ``hasTrivialHomotopyGroup_pi_iff,
  ``isNConnective_pi_iff,
  ``ConnectivityAmbient.isNConnective_id,
  ``hasHomotopyDimensionLE_pi_iff_of_connectivityAmbient,
  ``IsInfinityTopos.hasHomotopyDimensionLE_pi_iff]

/-- The inverse image and the pushforward are visible outside the defining module. -/
example {ι : Type (u + 1)} [Small.{u} ι] {X : ι → SSet.{u + 1}}
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) {t : ∀ j, X j _⦋0⦌}
    (ht : ∀ j, IsFinal (X j) (t j)) (i : ι) :
    (productGeometricMorphism hX ht i).inverseImage = Pi.π X i ∧
      (productGeometricMorphism hX ht i).pushforward = factorInclusion t i := by
  simp
