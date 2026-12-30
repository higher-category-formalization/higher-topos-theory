module

public import HigherToposTheory.Chapter6.ObjectClassifierToposCharacterization
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter5.PresheafPresentability
public import Examples.RelativeCompactClassifierDescent

/-!
# Examples for HTT Theorem 6.1.6.8

Examples for `HigherToposTheory.Chapter6.ObjectClassifierToposCharacterization`
([HTT Theorem 6.1.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=588)).

* **Positive witness (spaces).** The ∞-topos `spaces.{0}` has universal colimits and, under the
  two hypotheses of the forward direction, classifying objects for the relatively `τ`-compact
  morphisms at all sufficiently large sharp ranks. Conversely, the backward direction recovers
  that `spaces.{0}` is an ∞-topos from these classifiers.
* **Negative control (sets).** The nerve `setNerve` of the category of sets is not an ∞-topos,
  since Cartesian transformations in `Fun(Δ¹, setNerve)` are not stable under pushouts
  (`not_hasCartesianArrowPushouts_setNerve`). Hence, by the backward direction, whenever it is
  presentable with universal colimits it has no family of classifiers for the relatively
  `τ`-compact morphisms at the sharply larger ranks, and in particular none at all regular ranks
  above a cutoff.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.RelativeCompactClassifierDescent (setNerve
  not_hasCartesianArrowPushouts_setNerve)
open scoped Simplicial

namespace HigherToposTheory.Examples.ObjectClassifierToposCharacterization

/-- In `spaces.{0}`, the forward direction of HTT 6.1.6.8 applies: colimits are universal and,
given HTT Lemmas 6.1.6.6 and 6.1.3.7 as hypotheses, the relatively `τ`-compact morphisms have
classifying objects at all sufficiently large sharp ranks. -/
theorem spaces_universal_and_sharpRelativelyCompactClassifiers
    (h6166 : HasSmallUniversalColimits.{1, 0} spaces.{0} → ∀ κ τ : Cardinal.{0},
      IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} κ → τ.IsRegular → κ < τ →
      IsPullbackClosedCompactObjects spaces.{0} τ →
      RelativeCompactCartesianPushoutHypothesis spaces.{0} τ)
    (h6137 : HasSmallUniversalColimits.{1, 0} spaces.{0} → ∀ τ : Cardinal.{0}, τ.IsRegular →
      ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ)) :
    HasSmallUniversalColimits.{1, 0} spaces.{0} ∧
      ∃ κ σ : Cardinal.{0}, IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} κ ∧
        ∀ τ : Cardinal.{0}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
          HasSharpCardinalBound κ τ →
          ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows spaces.{0} τ) y :=
  (isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers
    isPresentableQuasicategory_spaces h6166 h6137).1 isInfinityTopos_spaces

/-- The round trip in `spaces.{0}`: the classifiers produced by the forward direction give back,
through the unconditional backward direction, that `spaces.{0}` is an ∞-topos. -/
theorem spaces_isInfinityTopos_of_classifiers
    (h6166 : HasSmallUniversalColimits.{1, 0} spaces.{0} → ∀ κ τ : Cardinal.{0},
      IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} κ → τ.IsRegular → κ < τ →
      IsPullbackClosedCompactObjects spaces.{0} τ →
      RelativeCompactCartesianPushoutHypothesis spaces.{0} τ)
    (h6137 : HasSmallUniversalColimits.{1, 0} spaces.{0} → ∀ τ : Cardinal.{0}, τ.IsRegular →
      ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ)) :
    IsInfinityTopos.{0, 1} spaces.{0} :=
  let h := spaces_universal_and_sharpRelativelyCompactClassifiers h6166 h6137
  isInfinityTopos_of_sharpRelativelyCompactClassifiers isPresentableQuasicategory_spaces h.1 h.2

/-- The nerve of the category of sets is not an ∞-topos. -/
theorem not_isInfinityTopos_setNerve : ¬ IsInfinityTopos.{0, 1} setNerve := fun h ↦
  not_hasCartesianArrowPushouts_setNerve h.hasCartesianArrowPushouts

/-- Negative control for the backward direction: if `setNerve` is presentable with universal
colimits, it has no family of classifiers for the relatively `τ`-compact morphisms at the sharply
larger ranks. -/
theorem setNerve_not_sharpRelativelyCompactClassifiers
    (hX : IsPresentableQuasicategory.{0, 1} setNerve)
    (hU : HasSmallUniversalColimits.{1, 0} setNerve) :
    ¬ ∃ κ σ : Cardinal.{0}, IsKappaAccessibleQuasicategory.{1, 0, 0} setNerve κ ∧
      ∀ τ : Cardinal.{0}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : setNerve _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows setNerve τ) y :=
  fun h ↦ not_isInfinityTopos_setNerve (isInfinityTopos_of_sharpRelativelyCompactClassifiers hX hU h)

/-- The printed form of the same negative control: no classifiers at all regular ranks above a
cutoff. -/
theorem setNerve_not_relativelyCompactClassifiers
    (hX : IsPresentableQuasicategory.{0, 1} setNerve)
    (hU : HasSmallUniversalColimits.{1, 0} setNerve) (κ₀ : Cardinal.{0}) :
    ¬ ∀ κ : Cardinal.{0}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : setNerve _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows setNerve κ) y :=
  fun h ↦ not_isInfinityTopos_setNerve (isInfinityTopos_of_relativelyCompactClassifiers hX hU κ₀ h)

end HigherToposTheory.Examples.ObjectClassifierToposCharacterization
