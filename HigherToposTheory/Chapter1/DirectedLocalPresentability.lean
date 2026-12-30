module

public import HigherToposTheory.Chapter1.OrdinaryPresentability
import Mathlib.CategoryTheory.Presentable.Directed

/-!
# Presentable and locally presentable categories

[HTT Remark A.1.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=806) (April 9, 2017,
printed p. 788) notes that the presentable categories of Definition A.1.1.2 are the locally
presentable categories of Adámek and Rosický, the reference [1] of the source.

In [1], a category is locally `κ`-presentable for a regular cardinal `κ` if it is cocomplete and
has a small set of `κ`-presentable objects such that every object is a `κ`-directed colimit of
objects in the set. An object is `κ`-presentable if its hom functor preserves colimits indexed by
`κ`-directed posets, which is the compactness test `IsPosetCompact` of Definition A.1.1.1. The
hom functors of [1] take values in sets; here every hom set is required to be small, as in
condition (4) of Definition A.1.1.2.

Mathlib's `IsCardinalLocallyPresentable` uses `κ`-filtered categories instead of `κ`-directed
posets. A `κ`-filtered category receives a final functor from a `κ`-directed poset, so the two
presentations agree at every regular cardinal. With the comparison
`isOrdinaryPresentable_iff_isLocallyPresentable`, this identifies the presentable categories of
the source with the locally presentable categories in the directed formulation.
-/

public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe w v u

namespace HigherToposTheory

/-- Local `κ`-presentability with `κ`-directed poset colimits: the category has small colimits
and small hom sets, and a small set of objects that are compact for `κ`-directed posets presents
every object as the colimit of a `κ`-directed poset diagram in the set. -/
structure IsDirectedLocallyPresentable (C : Type u) [Category.{v} C] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop where
  /-- All small diagrams admit colimits. -/
  smallColimits : HasColimitsOfSize.{w, w} C
  /-- Every hom set is small. -/
  smallHoms : LocallySmall.{w} C
  /-- A small set of `κ`-compact objects presents every object by a `κ`-directed poset. -/
  directedGenerators : ∃ (P : ObjectProperty C) (_ : ObjectProperty.Small.{w} P),
    (∀ X : C, P X → IsPosetCompact X κ) ∧
      ∀ X : C, ∃ (I : Type w) (_ : PartialOrder I) (_ : IsCardinalFiltered I κ),
        P.colimitsOfShape I X

/-- At each regular cardinal, presentations by `κ`-directed posets and by `κ`-filtered
categories define the same locally `κ`-presentable categories. -/
theorem isDirectedLocallyPresentable_iff_isCardinalLocallyPresentable (C : Type u)
    [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    IsDirectedLocallyPresentable C κ ↔ IsCardinalLocallyPresentable C κ := by
  constructor
  · rintro ⟨_, _, P, _, hcompact, hpresent⟩
    have hP : P.IsCardinalFilteredGenerator κ :=
      { le_isCardinalPresentable := fun X hX ↦
          (isPosetCompact_iff_isCardinalPresentable X κ).1 (hcompact X hX)
        exists_colimitsOfShape := fun X ↦ by
          obtain ⟨I, _, _, hX⟩ := hpresent X
          exact ⟨I, inferInstance, inferInstance, hX⟩ }
    have := hP.hasCardinalFilteredGenerator
    exact {}
  · intro h
    obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
    refine ⟨inferInstance, inferInstance, P, inferInstance, fun X hX ↦
      (isPosetCompact_iff_isCardinalPresentable X κ).2 (hP.le_isCardinalPresentable X hX),
      fun X ↦ ?_⟩
    obtain ⟨J, _, _, hX⟩ := hP.exists_colimitsOfShape X
    obtain ⟨I, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
    exact ⟨I, inferInstance, inferInstance, P.colimitsOfShape_le_of_final F X hX⟩

/-- Mathlib's locally presentable categories are those that are locally `κ`-presentable with
`κ`-directed poset colimits for some regular cardinal `κ`. -/
theorem isLocallyPresentable_iff_exists_isDirectedLocallyPresentable (C : Type u)
    [Category.{v} C] :
    IsLocallyPresentable.{w} C ↔
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsDirectedLocallyPresentable C κ := by
  constructor
  · intro h
    obtain ⟨κ, _, hκ⟩ := h.exists_cardinal
    exact ⟨κ, inferInstance,
      (isDirectedLocallyPresentable_iff_isCardinalLocallyPresentable C κ).2 hκ⟩
  · rintro ⟨κ, _, hκ⟩
    exact ⟨κ, inferInstance,
      (isDirectedLocallyPresentable_iff_isCardinalLocallyPresentable C κ).1 hκ⟩

/-- HTT Remark A.1.1.4. The presentable categories of Definition A.1.1.2 are the locally
presentable categories in the sense of Adámek and Rosický: locally `κ`-presentable with
`κ`-directed poset colimits for some regular cardinal `κ`. -/
theorem isOrdinaryPresentable_iff_exists_isDirectedLocallyPresentable (C : Type u)
    [Category.{v} C] :
    IsOrdinaryPresentable.{w} C ↔
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), IsDirectedLocallyPresentable C κ :=
  (isOrdinaryPresentable_iff_isLocallyPresentable C).trans
    (isLocallyPresentable_iff_exists_isDirectedLocallyPresentable C)

end HigherToposTheory
