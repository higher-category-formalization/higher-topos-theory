module

import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.ToposInputs
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.CoskeletalBridge

/-! HTT Lemma 6.5.3.9 from countable limits, countable colimits and universal geometric
realizations is available from the topos-inputs module, together with the derived inputs. -/

open CategoryTheory HigherToposTheory HigherToposTheory.SimplicialCoskeleton
open HigherToposTheory.CoskeletalHypercoverEffectivity

universe u

example : List Lean.Name :=
  [``exists_finalGeometricRealization_of_universalColimits,
    ``admitsCountableLimits_of_admitsSmallLimits, ``exists_cechNerveOf_of_admitsCountableLimits,
    ``exists_isInfinityColimit_of_admitsCountableColimits,
    ``FiniteMatchingComparison.hPush_of_admitsCountableLimits,
    ``FiniteMatchingComparison.isCoskeletal_coskeleton,
    ``FiniteMatchingComparison.isCoskeletal_simplexIndex_iff_isPointwiseRightKan,
    ``FiniteMatchingComparison.exists_stageChain_homotopic_coskeletonUnit]

/-- The printed conclusion: an `n`-coskeletal hypercovering is effective. -/
example {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X)
    (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) U) (hCover : IsHypercover R U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) :=
  exists_finalGeometricRealization_of_universalColimits hX hCol hUniv R n U hU hCover

/-- The raised components of an `(n+1)`-coskeletal hypercovering are effective epimorphisms,
with the horn pushouts of the opposite quasicategory supplied by countable limits. -/
example {X : SSet.{u}} [X.Quasicategory] (hX : AdmitsCountableLimits X)
    (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost ((n + 1 : ℕ) : WithBot ℕ)) U)
    (hCover : IsHypercover R U) (m : ℕ) :
    IsEffectiveEpimorphism ((R (n : ℕ)).raisedComponent U m) :=
  isEffectiveEpimorphism_raisedComponent hUniv
    (exists_isInfinityColimit_of_admitsCountableColimits hCol)
    (exists_cechNerveOf_of_admitsCountableLimits hX)
    (FiniteMatchingComparison.hPush_of_admitsCountableLimits hX) R n U hU hCover m
