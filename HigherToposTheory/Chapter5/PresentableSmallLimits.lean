module

public import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
public import HigherToposTheory.Chapter5.PresheafLocalizationLimits
public import HigherToposTheory.Chapter5.SimpsonPresentability

/-!
# Small limits in presentable quasicategories

[HTT Theorem 5.5.1.1 and Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=475)
for the Book's presentability predicate `IsPresentableQuasicategory`.

- `isPresentableQuasicategory_tfae`: HTT Theorem 5.5.1.1 (Simpson), the six
  printed conditions, with (1) the Book's `IsPresentableQuasicategory`.
- `IsPresentableQuasicategory.hasAccessiblePresheafLocalization`,
  `IsPresentableQuasicategory.hasPresheafLocalization`: the implication
  (1) ⇒ (5) of HTT Theorem 5.5.1.1. A presentable quasicategory is a reflective
  localization of the small-space presheaves on a small quasicategory, and the
  fully faithful right adjoint preserves small `κ`-filtered colimits at a small
  regular rank.
- `IsPresentableQuasicategory.exists_limitDiagram`: HTT Corollary 5.5.2.4. A
  presentable quasicategory admits all small limits.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u w

namespace HigherToposTheory

/-- **HTT Theorem 5.5.1.1 (Simpson)** for the Book's presentability predicate:
the six printed conditions are equivalent. -/
theorem isPresentableQuasicategory_tfae (C : SSet.{max (u + 1) w}) [C.Quasicategory] :
    List.TFAE [
      IsPresentableQuasicategory.{u, max (u + 1) w} C,
      HasColimitsInAllCompactSubcategories.{u, w} C,
      HasColimitsInAccessibleCompactSubcategory.{u, w} C,
      HasKappaClosedIndPresentation.{u, w} C,
      HasKappaContinuousPresheafLocalization.{u, w} C,
      HasCompactColimitGenerators.{u, max (u + 1) w} C] := by
  rw [isPresentableQuasicategory_iff_isIndPresentableQuasicategory]
  exact simpsonPresentability_tfae C

/-- **HTT Theorem 5.5.1.1, (1) ⇒ (5)**, with the continuity of the right adjoint:
a presentable quasicategory is a reflective localization of small-space presheaves
on a small quasicategory, whose fully faithful right adjoint preserves small
`κ`-filtered colimits at a small regular rank. -/
theorem IsPresentableQuasicategory.hasAccessiblePresheafLocalization
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (h : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    HasAccessiblePresheafLocalization.{u, w} C :=
  ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 h).hasAccessiblePresheafLocalization

/-- The reflective-localization part of **HTT Theorem 5.5.1.1, (1) ⇒ (5)**: a
presentable quasicategory is a reflective localization of small-space presheaves on a
small quasicategory. This forgets the accessibility of the localization; the full
clause (5) is `IsPresentableQuasicategory.hasAccessiblePresheafLocalization`. -/
theorem IsPresentableQuasicategory.hasPresheafLocalization
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (h : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    HasPresheafLocalization.{u, w} C := by
  obtain ⟨A, hA, L, G, hAdj, hG, -⟩ := h.hasAccessiblePresheafLocalization
  exact ⟨A, hA, L, G, hAdj, hG⟩

/-- **HTT Corollary 5.5.2.4.** A presentable quasicategory admits all small
limits: every diagram indexed by a simplicial set that is small in the presheaf
value universe extends to a limit cone in the original quasicategory. -/
theorem IsPresentableQuasicategory.exists_limitDiagram {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (h : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    {K : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] (d : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q :=
  h.hasPresheafLocalization.exists_limitDiagram d

/-- A presentable quasicategory has a final vertex (the empty case of HTT
Corollary 5.5.2.4). -/
theorem IsPresentableQuasicategory.exists_final {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (h : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    ∃ x : C _⦋0⦌, IsFinal C x :=
  h.hasPresheafLocalization.exists_final

end HigherToposTheory
