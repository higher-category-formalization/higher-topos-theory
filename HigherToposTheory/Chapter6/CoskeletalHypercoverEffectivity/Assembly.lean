module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Predecessor
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.RetainedDegree
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.RaisedComponent

/-!
# Coskeletal hypercovers are effective

HTT 6.5.3.9: an `n`-coskeletal hypercovering has a geometric realization whose apex is
final. The induction of `hasFinalColimit_of_successorMatchingAssertions` takes three
assertions about the actual coskeleton unit `f• : U• → cosk_n U•`: the coskeleton is again a
hypercover (`predecessor_isHypercover`), each `fₘ` is an effective epimorphism
(`isEffectiveEpimorphism_raisedComponent`), and `fₘ` is an equivalence for `m ≤ n`
(`isIso_raisedComponent_of_lt_succ`).
-/

public section

open CategoryTheory HigherToposTheory HigherToposTheory.SimplicialCoskeleton SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

/-- The single remaining finite-matching premise for the original induction.
It names the exact evaluated original unit used by the Čech construction. -/
theorem exists_finalGeometricRealization_of_degreewiseMatchingComparison
    {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (R : ∀ k, MatchingAdjunction k X)
    (hFinite : ∀ (n : ℕ) (U : SimplicialObjectIn X),
      IsPointwiseRightKan (diagramDegreeAtMost ((n + 1 : ℕ) : WithBot ℕ)) U →
      IsHypercover R U → ∀ m : ℕ, IsEffectiveEpimorphism ((R (n : ℕ)).raisedComponent U m))
    (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) U) (hCover : IsHypercover R U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) := by
  apply HasFinalColimit.exists_geometricRealization
  apply hasFinalColimit_of_successorMatchingAssertions hX hCol R _ n U hU hCover
  intro n U hU hCover
  exact ⟨predecessor_isHypercover hX R n U hCover,
    hFinite n U hU hCover, fun _ hm ↦ isIso_raisedComponent_of_lt_succ (R (n : ℕ)) U hm⟩

/-- **HTT 6.5.3.9.** An `n`-coskeletal hypercover `U` has a geometric realization whose apex
is final. The hypotheses on `X` are the properties of an ∞-topos used in the proof: small
limits, countable colimits, colimits of simplicial objects which are universal, Čech nerves
and pullbacks. -/
theorem exists_finalGeometricRealization_of_coskeletal_hypercover {X : SSet.{u}}
    [X.Quasicategory] (hX : AdmitsCountableLimits X)
    (hCol : AugmentedParallelPair.AdmitsCountableColimits X)
    (hUniv : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit d c)
    (hCech : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b),
      ∃ W : AugmentedSimplicialObjectIn X, IsCechNerveOf W e)
    (hPush : ∀ d : (Λ[2, 0] : SSet.{u}) ⟶ X.op,
      ∃ q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ X.op,
        simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q)
    (R : ∀ k, MatchingAdjunction k X) (n : ℕ) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (diagramDegreeAtMost (n : ℕ)) U) (hCover : IsHypercover R U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) :=
  exists_finalGeometricRealization_of_degreewiseMatchingComparison hX hCol R
    (isEffectiveEpimorphism_raisedComponent hUniv hColim hCech hPush R) n U hU hCover

end HigherToposTheory.CoskeletalHypercoverEffectivity
