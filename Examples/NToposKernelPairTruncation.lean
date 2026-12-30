module

import HigherToposTheory.Chapter6.NToposKernelPairTruncation
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.EffectiveGroupoidsInSpaces

/-!
Examples for `HigherToposTheory.Chapter6.NToposKernelPairTruncation`, in the ∞-category of spaces.

Let `p : Bool → *` be the collapse of two points and `V` its Čech nerve, so that `V₁` is the space
of pairs of points of `Bool`. Take for `f` the identity of the point, which is `(-1)`-truncated.
The kernel-pair lemma `IsCechNerveOf.exists_isTruncatedMorphism_degree_one` then gives a
`(-2)`-truncated map, that is an equivalence, from `V₁` to a pullback `Bool ×_* Bool`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (isInfinityTopos_of_iso)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace NToposKernelPairTruncationExamples

noncomputable section

/-- Spaces have pullbacks. -/
private theorem isCartesianFibration_spaces : IsCartesianFibration (arrowEndpoint spaces.{0} 1) :=
  ((isInfinityTopos_of_iso presheaves.pointIso).hasSmallUniversalColimits_anyUniverse
    (Δ[0] : SSet.{1})).1

/-- The identity of a space is `(-1)`-truncated. -/
private theorem isTruncatedMorphism_id (x : spaces.{0} _⦋0⦌) :
    IsTruncatedMorphism (-1) (Edge.id x) :=
  ((isTruncatedMorphism_neg_two_iff_isIso _).2
    (by rw [HomotopyCategory.homMk_id]; infer_instance)).mono (by norm_num)

/-- **The kernel pair of the collapse `Bool → *`.** The term `V₁` of the Čech nerve of the collapse
is equivalent to a pullback `Bool ×_* Bool` of the collapse with itself. -/
example : ∃ V : AugmentedSimplicialObjectIn spaces.{0},
    IsCechNerveOf V EffectiveGroupoidsInSpacesExamples.f ∧
    ∃ (P : spaces.{0} _⦋0⦌) (g : Edge (SSet.yonedaEquiv (V.forget.degree 1)) P),
      IsPullbackObject (homMk EffectiveGroupoidsInSpacesExamples.f)
        (homMk EffectiveGroupoidsInSpacesExamples.f) P ∧ IsIso (homMk g) := by
  obtain ⟨V, hV⟩ := EffectiveGroupoidsInSpacesExamples.exists_collapseCech
  obtain ⟨P, g, hP, hg⟩ := hV.exists_isTruncatedMorphism_degree_one isCartesianFibration_spaces
    le_rfl (isTruncatedMorphism_id _)
  rw [HomotopyCategory.homMk_id, Category.comp_id] at hP
  exact ⟨V, hV, P, g, hP, (isTruncatedMorphism_neg_two_iff_isIso g).1 (by simpa using hg)⟩

/-- **Sections of truncated morphisms.** The identity of the point is a section of the identity,
which is `(-1)`-truncated, so it is `(-2)`-truncated. -/
example (x : spaces.{0} _⦋0⦌) : IsTruncatedMorphism (-2) (Edge.id x) := by
  simpa using isTruncatedMorphism_sub_one_of_section isCartesianFibration_spaces le_rfl
    (isTruncatedMorphism_id x) (by rw [HomotopyCategory.homMk_id, Category.comp_id])

end

end NToposKernelPairTruncationExamples
