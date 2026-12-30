module

public import HigherToposTheory.Chapter6.PresentableOrdinaryCategories
public import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import HigherToposTheory.Chapter7.GrothendieckAbelianPresentability

/-!
# Grothendieck abelian categories (HTT Example 7.3.4.3)

By [HTT Example 7.3.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787) (April 9, 2017,
printed p. 769), a Grothendieck abelian category is an abelian category `A` such that the ∞-category
`N(A)` is presentable and filtered colimits in `N(A)` are left exact in the sense of HTT Definition
7.3.4.2. We prove that this is the usual notion, which is the class `IsGrothendieckAbelian` of
Mathlib: `A` is locally small and has exact filtered colimits and a separator.

Small means `u`-small. The objects of `A` form a type in the universe `u + 1`. The theorems are
stated for morphisms in the universe `u + 1`, where the smallness of the sets of morphisms is a part
of both conditions, and again for morphisms in the universe `u`, with `largeCategory` in the name.

## Main statements

* `isGrothendieckAbelian_iff_nerve`: the equivalence. Presentable means accessible in the sense of
  HTT Definition 5.4.2.1, with small colimits, which is HTT Definition 5.5.0.1.
* `isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve`: the same with the predicate
  `IsPresentableQuasicategory` of the Book.

## The argument

The ∞-category `N(A)` is presentable if and only if `A` is locally presentable (HTT Remark A.1.1.3).
Filtered colimits in `N(A)` are left exact if and only if filtered colimits in `A` are exact
(`filteredColimitsAreLeftExact_nerve_iff_AB5OfSize`). An abelian category with exact filtered
colimits is locally presentable if and only if it is locally small and has a separator
(`isGrothendieckAbelian_iff_isLocallyPresentable`).
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)

universe u

namespace HigherToposTheory

section Small

variable (A : Type (u + 1)) [SmallCategory A] [Abelian A]

/-- **HTT Example 7.3.4.3**, with the predicate `IsPresentableQuasicategory` of the Book. -/
theorem isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve :
    IsGrothendieckAbelian.{u} A ↔ IsPresentableQuasicategory.{u, u + 1} (nerve A) ∧
      FilteredColimitsAreLeftExact.{u + 1, u} (nerve A) := by
  rw [isPresentableQuasicategory_nerve_iff_isLocallyPresentable]
  constructor
  · intro _
    exact ⟨isLocallyPresentable_of_isGrothendieckAbelian A,
      filteredColimitsAreLeftExact_nerve_iff_AB5OfSize.2 inferInstance⟩
  · rintro ⟨_, h⟩
    have := hasSeparator_of_isLocallyPresentable.{u} A
    have : HasFilteredColimitsOfSize.{u, u} A := ⟨fun J _ _ ↦ inferInstance⟩
    exact { ab5OfSize := filteredColimitsAreLeftExact_nerve_iff_AB5OfSize.1 h }

/-- **HTT Example 7.3.4.3.** An abelian category `A` is a Grothendieck abelian category, that is,
locally small with exact filtered colimits and a separator, if and only if the ∞-category `N(A)` is
presentable, that is, accessible with small colimits, and filtered colimits in it are left exact. -/
theorem isGrothendieckAbelian_iff_nerve :
    IsGrothendieckAbelian.{u} A ↔
      (IsIndAccessible.{u} (nerve A) ∧ AdmitsSmallColimits.{u, u + 1} (nerve A)) ∧
        FilteredColimitsAreLeftExact.{u + 1, u} (nerve A) :=
  (isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve A).trans
    (and_congr_left' isPresentableQuasicategory_iff_isIndAccessible)

end Small

section LargeCategory

variable (A : Type (u + 1)) [Category.{u} A] [Abelian A]

/-- **HTT Example 7.3.4.3** for a category with small sets of morphisms, with the predicate
`IsPresentableQuasicategory` of the Book. -/
theorem isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve_largeCategory :
    IsGrothendieckAbelian.{u} A ↔ IsPresentableQuasicategory.{u, u + 1} (nerve A) ∧
      FilteredColimitsAreLeftExact.{u + 1, u} (nerve A) := by
  rw [isPresentableQuasicategory_nerve_largeCategory_iff_isLocallyPresentable]
  constructor
  · intro _
    exact ⟨isLocallyPresentable_of_isGrothendieckAbelian A,
      filteredColimitsAreLeftExact_nerve_largeCategory_iff_AB5OfSize.2 inferInstance⟩
  · rintro ⟨_, h⟩
    have := hasSeparator_of_isLocallyPresentable.{u} A
    exact { ab5OfSize := filteredColimitsAreLeftExact_nerve_largeCategory_iff_AB5OfSize.1 h }

/-- **HTT Example 7.3.4.3** for a category with small sets of morphisms. -/
theorem isGrothendieckAbelian_iff_nerve_largeCategory :
    IsGrothendieckAbelian.{u} A ↔
      (IsIndAccessible.{u} (nerve A) ∧ AdmitsSmallColimits.{u, u + 1} (nerve A)) ∧
        FilteredColimitsAreLeftExact.{u + 1, u} (nerve A) :=
  (isGrothendieckAbelian_iff_isPresentableQuasicategory_nerve_largeCategory A).trans
    (and_congr_left' isPresentableQuasicategory_iff_isIndAccessible)

end LargeCategory

end HigherToposTheory
