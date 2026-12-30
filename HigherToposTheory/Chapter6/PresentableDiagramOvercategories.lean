module

public import HigherToposTheory.Chapter6.OvercategoryAccessibility
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence

/-!
# Presentability of overcategories of small diagrams

[HTT Proposition 5.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487) (April 9,
2017, printed p. 469): let `C` be an ∞-category and let `p : K ⟶ C` be a diagram indexed by a
small simplicial set `K`. If `C` is presentable, then the ∞-category `C_{/p}` is presentable.

## Main statements

* `IsPresentableQuasicategory.simplicialOvercategory_of_small`: the proposition for presentability
  in the sense of `IsPresentableQuasicategory` (HTT Definition 5.5.0.1 with accessibility in the
  form (3) of HTT Proposition 5.4.2.2), for `C` in any universe and the same smallness universe in
  the hypothesis and in the conclusion.
* `isIndAccessible_and_admitsSmallColimits_simplicialOvercategory`: the proposition for `C` in the
  successor universe, with accessibility in the sense of HTT Definition 5.4.2.1.
* `exists_isColimitDiagram_simplicialOvercategory`: a small diagram in `C_{/p}` has a colimit whose
  image in `C` is a colimit of the projected diagram.

## Proof

As in the book: `C_{/p}` is accessible by HTT Corollary 5.4.6.7
(`IsAccessibleQuasicategory.simplicialOvercategory`, `IsIndAccessible.simplicialOvercategory`) and
has small colimits by HTT Proposition 1.2.13.8 (`admitsSmallColimits_simplicialOvercategory`).
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe s u v

namespace HigherToposTheory

/-- **HTT Proposition 5.5.3.10.** If `C` is presentable and `p : K ⟶ C` is a diagram indexed by a
`u`-small simplicial set `K`, then the overcategory `C_{/p}` is presentable. -/
theorem IsPresentableQuasicategory.simplicialOvercategory_of_small {K C : SSet.{v}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, v} C) [FunctorToTypes.Small.{u} K]
    (p : K ⟶ C) : IsPresentableQuasicategory.{u, v} (HigherToposTheory.simplicialOvercategory p) :=
  ⟨hC.1.simplicialOvercategory p, admitsSmallColimits_simplicialOvercategory hC.2 p⟩

/-- **HTT Proposition 5.5.3.10** for `C` in the successor universe, with accessibility in the sense
of HTT Definition 5.4.2.1: if `C` is accessible and has small colimits, and `p : K ⟶ C` is a small
diagram, then `C_{/p}` is accessible and has small colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_simplicialOvercategory {K C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsIndAccessible.{u} (simplicialOvercategory p) ∧
      AdmitsSmallColimits.{u, u + 1} (simplicialOvercategory p) :=
  ⟨hC.1.simplicialOvercategory p, admitsSmallColimits_simplicialOvercategory hC.2 p⟩

/-- If `C` admits `s`-small colimits, then every `s`-small diagram `d` in `C_{/p}` extends to a
colimit diagram whose image in `C` is again a colimit diagram (HTT Proposition 1.2.13.8). -/
theorem exists_isColimitDiagram_simplicialOvercategory {K J C : SSet.{v}} [C.Quasicategory]
    (hC : AdmitsSmallColimits.{s} C) (p : K ⟶ C) [FunctorToTypes.Small.{s} J]
    (d : J ⟶ simplicialOvercategory p) :
    ∃ f : simplicialRightCone J ⟶ simplicialOvercategory p,
      simplicialRightConeDiagram.app J ≫ f = d ∧ IsColimitDiagram f ∧
        IsColimitDiagram (f ≫ simplicialOvercategoryProjection p) := by
  obtain ⟨c₀, hc₀, hcol₀⟩ := hC (d ≫ simplicialOvercategoryProjection p)
  let v₀ := (simplicialUndercategoryVertexEquiv (d ≫ simplicialOvercategoryProjection p)).symm
    ⟨c₀, hc₀⟩
  have hv₀ : IsInfinityColimit (d ≫ simplicialOvercategoryProjection p) v₀ := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    dsimp only [v₀]
    rwa [Equiv.apply_symm_apply]
  exact exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp p d ⟨v₀, hv₀⟩

end HigherToposTheory
