module

public import HigherToposTheory.Chapter6.CompactLocalClassifierExistence
public import HigherToposTheory.Chapter4.SpacesColimitExistence
public import HigherToposTheory.Chapter5.PresheafPresentability
public import HigherToposTheory.Chapter6.LocalMorphismClasses
public import HigherToposTheory.Chapter6.SpacesUniversalColimits
public import HigherToposTheory.Chapter6.ToposSectionProperties
public import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples: HTT 6.1.3.7 (2) ⇔ (3), 6.1.6.7 and 6.1.6.8 without hypotheses

Examples for `HigherToposTheory.Chapter6.ArrowClassLocalityLimits` and
`HigherToposTheory.Chapter6.CompactLocalClassifierExistence` in `spaces.{0}`, which is
presentable with universal small colimits.

* The classifying presheaves of two different local classes, all morphisms and the equivalences,
  preserve small limits, by HTT Lemma 6.1.3.7 (2) ⇔ (3).
* Above `ℵ₀` there is an uncountable regular rank `τ` at which HTT Lemma 6.1.6.6 holds and the
  class of all relatively `τ`-compact morphisms is local and has a classifying object.
* The relatively `τ`-compact equivalences have a classifying object at every uncountable regular
  `τ ≥ σ` sharply larger than an accessibility rank.
* HTT Theorem 6.1.6.8: the classifiers of `spaces.{0}` at the sharp ranks exist, and they give back
  that `spaces.{0}` is an ∞-topos.
* HTT Lemma 6.1.6.6 and HTT Proposition 6.1.6.7 at every regular rank above a threshold, derived
  from presentability and universality of colimits only (no pullback closure of compact objects):
  for `spaces.{0}` with all morphisms, at a concrete successor-cardinal rank, and for
  `Fun(Δ[1], spaces.{0})` with the equivalences.
* Printed regular-rank forms (no sharpness hypothesis): for both `spaces.{0}` and the arrow
  ∞-topos `Fun(Δ[1], spaces.{0})`, HTT Proposition 6.1.6.7 holds for all regular `τ ≥ κ₀` (in
  particular for `equivalenceArrows`), and HTT Theorem 6.1.6.8 holds in its exact printed form
  `isInfinityTopos_iff_universal_and_relativelyCompactClassifiers`.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.LocalMorphismClasses (equivalenceArrows isLocalMorphismClass_univ_spaces)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactLocalClassifierExistence

noncomputable section

private theorem presentable_spaces : IsPresentableQuasicategory.{0, 1} spaces.{0} :=
  isPresentableQuasicategory_spaces.{0}

private theorem universal_spaces : HasSmallUniversalColimits.{1, 0} spaces.{0} :=
  fun K _ ↦ @spaces_hasSmallUniversalColimits_original.{0} K _

private theorem local_equivalences :
    LocalMorphismClasses.IsLocalMorphismClass.{1, 0} (equivalenceArrows spaces.{0}) :=
  LocalMorphismClasses.isLocalMorphismClass_equivalenceArrows spaces.{0}

/-- In `spaces.{0}`, the classifying presheaves of the class of all morphisms and of the class of
equivalences preserve small limits. -/
theorem spaces_arrowClassPresheaf_preservesSmallLimits :
    PreservesSmallLimits.{0, 2}
        (arrowClassPresheaf (Set.univ : Set ((Δ[1] : SSet.{1}) ⟶ spaces.{0}))) ∧
      PreservesSmallLimits.{0, 2} (arrowClassPresheaf (equivalenceArrows spaces.{0})) :=
  ⟨(arrowClassLocalityPreservesLimits presentable_spaces.2 universal_spaces
      isLocalMorphismClass_univ_spaces.{0}.1).1 isLocalMorphismClass_univ_spaces.{0},
    (arrowClassLocalityPreservesLimits presentable_spaces.2 universal_spaces
      local_equivalences.1).1 local_equivalences⟩

/-- In `spaces.{0}`, above `ℵ₀` there is an uncountable regular rank `τ` at which HTT Lemma
6.1.6.6 holds and the relatively `τ`-compact morphisms form a local class with a classifying
object. -/
theorem spaces_relativelyCompact_local_and_classified :
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧
      RelativeCompactCartesianPushoutHypothesis spaces.{0} τ ∧
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
        (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) ∧
      ∃ y : spaces.{0} _⦋0⦌,
        IsClassifyingObject (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) y := by
  obtain ⟨κ, τ, -, hτ, -, hκτ, hτ₀, hAcc, -, hPull, hLoc, -, hCl⟩ :=
    exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_presentable
      presentable_spaces universal_spaces isLocalMorphismClass_univ_spaces.{0} Cardinal.aleph0
  exact ⟨τ, hτ, hτ₀,
    relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible presentable_spaces
      universal_spaces hAcc hτ hκτ hPull, hLoc, hCl⟩

/-- In `spaces.{0}`, the relatively `τ`-compact equivalences form a local class with a
classifying object at every uncountable regular `τ ≥ σ` sharply larger than an accessibility
rank `κ`. -/
theorem spaces_equivalenceArrows_classified_at_sharp_ranks :
    ∃ κ σ : Cardinal.{0}, ∀ {τ : Cardinal.{0}}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
      HasSharpCardinalBound κ τ →
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
          (relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) ∧
        ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject
          (relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) y := by
  obtain ⟨κ, σ, -, -, hT⟩ :=
    exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_presentable
      presentable_spaces universal_spaces local_equivalences
  exact ⟨κ, σ, fun hτ hτ₀ hστ hSh ↦
    ⟨(hT hτ hτ₀ hστ hSh).2.2.2.1, (hT hτ hτ₀ hστ hSh).2.2.2.2.2⟩⟩

/-- HTT Theorem 6.1.6.8 for `spaces.{0}`: it has classifying objects for the relatively
`τ`-compact morphisms at all sufficiently large sharp ranks, and these give back that it is an
∞-topos. -/
theorem spaces_sharpRelativelyCompactClassifiers :
    (∃ κ σ : Cardinal.{0}, IsKappaAccessibleQuasicategory.{1, 0, 0} spaces.{0} κ ∧
      ∀ τ : Cardinal.{0}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows spaces.{0} τ) y) ∧
      IsInfinityTopos.{0, 1} spaces.{0} := by
  have h := isInfinityTopos_spaces.exists_sharpRelativelyCompactClassifiers_of_presentable
  exact ⟨h, (isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_presentable
    presentable_spaces).2 ⟨universal_spaces, h⟩⟩

/-- Printed regular-rank HTT Proposition 6.1.6.7 for `spaces.{0}`: the relatively `τ`-compact
equivalences form a local class with a classifying object at every regular cardinal `τ ≥ κ₀`,
without any sharpness hypothesis. -/
theorem spaces_equivalenceArrows_classified_at_all_regular_ranks :
    ∃ κ₀ : Cardinal.{0}, ∀ {τ : Cardinal.{0}}, τ.IsRegular → κ₀ ≤ τ →
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
          (relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) ∧
        ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject
          (relativelyKappaCompactLocalClass spaces.{0} (equivalenceArrows spaces.{0}) τ) y := by
  obtain ⟨κ₀, hκ₀⟩ :=
    isInfinityTopos_spaces.{0}.exists_classifyingObject_relativelyKappaCompactLocalClass_threshold
      local_equivalences
  exact ⟨κ₀, fun hτ hle ↦ ⟨(hκ₀ hτ hle).2.1, (hκ₀ hτ hle).2.2.2⟩⟩

/-- Printed HTT Theorem 6.1.6.8 for `spaces.{0}`: it has classifying objects for the relatively
`κ`-compact morphisms at every regular cardinal `κ ≥ κ₀` (including the successor cardinal
`Order.succ (max ℵ₀ κ₀)`), and these give back that `spaces.{0}` is an ∞-topos. -/
theorem spaces_printed_relativelyCompactClassifiers :
    (∃ κ₀ : Cardinal.{0}, ∀ κ : Cardinal.{0}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows spaces.{0} κ) y) ∧
      IsInfinityTopos.{0, 1} spaces.{0} := by
  have h := isInfinityTopos_spaces.{0}.exists_relativelyCompactClassifiers
  exact ⟨h, (isInfinityTopos_iff_universal_and_relativelyCompactClassifiers
    presentable_spaces).2 ⟨universal_spaces, h⟩⟩

/-- Printed HTT Theorem 6.1.6.8 for the nontrivial arrow ∞-topos `Fun(Δ[1], spaces.{0})`: it has
universal small colimits and classifying objects for the relatively `κ`-compact morphisms at every
regular cardinal `κ ≥ κ₀` (no sharpness hypothesis), and this recovers that it is an ∞-topos. -/
theorem arrowSpaces_printed_relativelyCompactClassifiers :
    HasSmallUniversalColimits.{1, 0} ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) ∧
      (∃ κ₀ : Cardinal.{0}, ∀ κ : Cardinal.{0}, κ.IsRegular → κ₀ ≤ κ →
        ∃ y : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌,
          IsClassifyingObject
            (relativelyKappaCompactArrows ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) κ) y) ∧
      IsInfinityTopos.{0, 1} ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) := by
  have hTop : IsInfinityTopos.{0, 1} ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) :=
    isInfinityTopos_functorSimplicialSet_of_small isInfinityTopos_spaces.{0}
  have hPres := hTop.isPresentableQuasicategory
  obtain ⟨hUniv, hCl⟩ :=
    (isInfinityTopos_iff_universal_and_relativelyCompactClassifiers hPres).1 hTop
  exact ⟨hUniv, hCl,
    (isInfinityTopos_iff_universal_and_relativelyCompactClassifiers hPres).2 ⟨hUniv, hCl⟩⟩

/-- HTT Lemma 6.1.6.6 for `spaces.{0}` at **every** regular rank above an accessibility rank,
with no pullback closure of the compact objects. -/
theorem spaces_relativeCompactCartesianPushout_at_all_regular_ranks :
    ∃ κ : Cardinal.{0}, ∀ {τ : Cardinal.{0}}, τ.IsRegular → κ ≤ τ →
      RelativeCompactCartesianPushoutHypothesis spaces.{0} τ := by
  obtain ⟨κ, hAcc⟩ := presentable_spaces.1.2
  exact ⟨κ, fun hτ hle ↦
    relativeCompactCartesianPushoutHypothesis_of_le presentable_spaces universal_spaces hAcc hτ hle⟩

/-- Printed HTT Proposition 6.1.6.7 for `spaces.{0}` and the class of all morphisms, obtained
from presentability and universality of colimits alone (not from the ∞-topos structure): there is
`κ₀` such that at every regular `τ ≥ κ₀`, and in particular at the successor cardinal
`τ = Order.succ (max ℵ₀ κ₀)`, the relatively `τ`-compact morphisms form a local class with
essentially small slices and a classifying object. -/
theorem spaces_relativelyCompactArrows_classified_presentable :
    ∃ κ₀ : Cardinal.{0}, (∀ {τ : Cardinal.{0}}, τ.IsRegular → κ₀ ≤ τ →
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
          (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) ∧
        ∃ y : spaces.{0} _⦋0⦌,
          IsClassifyingObject (relativelyKappaCompactLocalClass spaces.{0} Set.univ τ) y) ∧
      ∃ y : spaces.{0} _⦋0⦌, IsClassifyingObject
        (relativelyKappaCompactLocalClass spaces.{0} Set.univ
          (Order.succ (max Cardinal.aleph0 κ₀))) y := by
  obtain ⟨κ₀, h⟩ := exists_classifyingObject_relativelyKappaCompactLocalClass_threshold
    presentable_spaces universal_spaces isLocalMorphismClass_univ_spaces.{0}
  have hReg : (Order.succ (max Cardinal.aleph0 κ₀)).IsRegular :=
    Cardinal.isRegular_succ (le_max_left _ _)
  have hle : κ₀ ≤ Order.succ (max Cardinal.aleph0 κ₀) :=
    (le_max_right _ _).trans (Order.le_succ _)
  exact ⟨κ₀, fun hτ hτle ↦ ⟨(h hτ hτle).1, (h hτ hτle).2.2⟩, (h hReg hle).2.2⟩

/-- Printed HTT Proposition 6.1.6.7 for the arrow ∞-category `Fun(Δ[1], spaces.{0})` and the
local class of equivalences, from presentability and universality of colimits alone: at every
regular `τ ≥ κ₀` the relatively `τ`-compact equivalences form a local class with a classifying
object. -/
theorem arrowSpaces_equivalenceArrows_classified_presentable :
    ∃ κ₀ : Cardinal.{0}, ∀ {τ : Cardinal.{0}}, τ.IsRegular → κ₀ ≤ τ →
      LocalMorphismClasses.IsLocalMorphismClass.{1, 0}
          (relativelyKappaCompactLocalClass ((ihom (Δ[1] : SSet.{1})).obj spaces.{0})
            (equivalenceArrows ((ihom (Δ[1] : SSet.{1})).obj spaces.{0})) τ) ∧
        ∃ y : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌, IsClassifyingObject
          (relativelyKappaCompactLocalClass ((ihom (Δ[1] : SSet.{1})).obj spaces.{0})
            (equivalenceArrows ((ihom (Δ[1] : SSet.{1})).obj spaces.{0})) τ) y := by
  have hTop : IsInfinityTopos.{0, 1} ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) :=
    isInfinityTopos_functorSimplicialSet_of_small isInfinityTopos_spaces.{0}
  obtain ⟨κ₀, h⟩ := exists_classifyingObject_relativelyKappaCompactLocalClass_threshold
    hTop.isPresentableQuasicategory hTop.hasSmallUniversalColimits
    (LocalMorphismClasses.isLocalMorphismClass_equivalenceArrows _)
  exact ⟨κ₀, fun hτ hle ↦ ⟨(h hτ hle).1, (h hτ hle).2.2⟩⟩

end

end HigherToposTheory.Examples.CompactLocalClassifierExistence
