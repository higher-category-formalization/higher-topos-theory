module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Assembly
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechExistence
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.NormalizedUnitCylinder

import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechExistence
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution

/-!
# The ambient inputs of HTT 6.5.3.9 from limits and countable colimits

HTT 6.5.3.9 assumes that `X` is an ∞-topos. By Theorem 6.1.0.6 an ∞-topos is presentable
and its colimits are universal (Giraud axioms (i) and (ii)). A presentable ∞-category admits
all small colimits by definition (Definition 5.5.0.1) and all small limits by
Corollary 5.5.2.4.

The finite matching chain of the induction uses three further ambient inputs: Čech nerves
of edges, geometric realizations, and pushouts of horns in the opposite quasicategory
(pullbacks in `X`). Each is derived here from countable limits or from countable colimits.

The limit hypothesis is `AdmitsCountableLimits` rather than `AdmitsSmallLimits`: the latter
quantifies over all simplicial sets in the universe of `X` and so, by Freyd's argument, holds
only for thin `X`. Countable limits are implied by small limits in the source sense.
-/

public section

open CategoryTheory HigherToposTheory HigherToposTheory.SimplicialCoskeleton SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

/-- Small limits give in particular all countable limits. -/
theorem admitsCountableLimits_of_admitsSmallLimits {X : SSet.{u}} (hX : AdmitsSmallLimits X) :
    AdmitsCountableLimits X :=
  fun _ d ↦ hX d

/-- **Čech nerves from countable limits** (HTT 6.1.2.11). Every edge of a quasicategory with
countable limits has a Čech nerve: the outgoing comma shapes of the degree-zero truncation of
the augmented simplex category are countable. -/
theorem exists_cechNerveOf_of_admitsCountableLimits {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) {a b : X _⦋0⦌} (e : SSet.Edge a b) :
    ∃ W : AugmentedSimplicialObjectIn X, IsCechNerveOf W e :=
  exists_cechNerveOf_of_zeroTruncationLimits (fun x d ↦ hX (countablySmall_rightCommaLink
    AugmentedParallelPair.countablySmall_augmentedIndex _ x) d) e

/-- **Geometric realizations from countable colimits.** The opposite simplex nerve is
countable, so every simplicial object of a quasicategory with countable colimits has a
colimit. -/
theorem exists_isInfinityColimit_of_admitsCountableColimits {X : SSet.{u}}
    (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (d : (simplexCategoryNerve.{u}).op ⟶ X) : ∃ c, IsInfinityColimit d c := by
  obtain ⟨c, hc, hCol⟩ := hCol countablySmall_simplexCategoryNerve_op d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩, ?_⟩
  rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]

/-- **HTT Lemma 6.5.3.9** with the ∞-topos replaced by the inputs it uses. Let `X` be a
quasicategory with countable limits and countable colimits whose geometric realizations are
universal; every ∞-topos is one (Theorem 6.1.0.6 (3)(i),(ii), Corollary 5.5.2.4). For any
choice `R` of the coskeleton adjunctions, every `n`-coskeletal hypercovering `U•` of `X` is
effective: it has a geometric realization whose apex is final. -/
theorem exists_finalGeometricRealization_of_universalColimits {X : SSet.{u}}
    [X.Quasicategory] (hX : AdmitsCountableLimits X)
    (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) U) (hCover : IsHypercover R U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) :=
  exists_finalGeometricRealization_of_coskeletal_hypercover hX hCol hUniv
    (exists_isInfinityColimit_of_admitsCountableColimits hCol)
    (exists_cechNerveOf_of_admitsCountableLimits hX)
    (FiniteMatchingComparison.hPush_of_admitsCountableLimits hX)
    R n U hU hCover

end HigherToposTheory.CoskeletalHypercoverEffectivity
