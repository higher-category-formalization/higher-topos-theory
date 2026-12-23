module

public import HigherToposTheory.Chapter7.KSheavesToSheaves
public import HigherToposTheory.Chapter7.SheavesToKSheaves

/-!
# Sheaves and `K`-sheaves on a locally compact Hausdorff space

[HTT Theorem 7.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=789) compares sheaves and
`K`-sheaves on a locally compact Hausdorff space `X`. For a presheaf `F` on the partially ordered
set `K(X) ∪ U(X)` of compact and open subsets, the following are equivalent:

1. The restriction of `F` to `K(X)` is a `K`-sheaf, and `F` is a right Kan extension of it.
2. The restriction of `F` to `U(X)` is a sheaf, and `F` is a left Kan extension of it.

## Comparison with the printed statement

- *The target.* In print `C` is a presentable ∞-category in which filtered colimits are left exact.
  Here `C` is any quasicategory such that every small filtered ∞-category `I` has a left exact
  colimit functor `Fun(I, C) ⟶ C`, by `HasLeftExactFilteredColimits`. This follows from the printed
  assumption: a presentable ∞-category has small colimits, so by HTT Proposition 4.3.2.15 the
  restriction from colimit diagrams of shape `I` to diagrams is a trivial Kan fibration. A section
  of it gives a colimit functor, which is left exact by HTT Definition 7.3.4.2. See
  `SmallColimitsLeftExact` for the formal proof and for the theorem with small colimits as
  assumption. Only the definition of presentable ∞-categories is missing. Other colimits and limits
  in `C`, and accessibility, are not used. The implication from (1) to (2) holds for every
  quasicategory.
- *Universes.* In print `X` is small and `C` is large. Here `X` lies in the universe of the
  simplices of `C` and has the size of a type in the universe `v`, and `v` also bounds the filtered
  ∞-categories `I`. For `C = spaces.{v}` and a space `X : Type v` one applies the theorem to
  `ULift.{v + 1} X`. Its local compactness follows from
  `Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace`. This is the instance
  `locallyCompactSpace_ulift` in `SmallColimitsLeftExact`, a module which is not imported here.
- *The diagrams.* The simplicial set `N(K(X) ∪ U(X))ᵒᵖ` is the nerve of the opposite of the
  partially ordered set `CompactOrOpen X`. The restrictions are `CompactOrOpen.iK X ≫ F` and
  `CompactOrOpen.iU X ≫ F`. The two Kan extensions are the pointwise ones of HTT Definition 4.3.2.2
  along the full subcategories of compact and of open subsets.
-/

public section

open CategoryTheory SSet
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.KSheafLocality

universe u v

namespace HigherToposTheory.CompactOrOpen

/-- **HTT Theorem 7.3.4.9.** Let `X` be a locally compact Hausdorff space and `C` a quasicategory in
which small filtered colimits exist and are left exact, for example a presentable ∞-category as in
the printed statement. For a presheaf `F` on the compact and open subsets of `X` with values in `C`,
the following are equivalent:

1. The restriction of `F` to the compact subsets is a `K`-sheaf, and `F` is a right Kan extension of
   its restriction to the compact subsets.
2. The restriction of `F` to the open subsets is a sheaf, and `F` is a left Kan extension of its
   restriction to the open subsets.

See `isSheaf_and_isPointwiseLeftKan_of_isKSheaf` for the implication from (1) to (2), which holds
for all quasicategories `C`, and `isKSheaf_and_isPointwiseRightKan_of_isSheaf` for the converse. -/
theorem isKSheaf_and_isPointwiseRightKan_iff (X : Type u) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [Small.{v} X] {C : SSet.{u}} [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{u, v} C) (F : nerve (CompactOrOpen X)ᵒᵖ ⟶ C) :
    (IsKSheaf (iK X ≫ F) ∧
        IsPointwiseRightKan (posetObjProp fun S : CompactOrOpen X ↦ IsCompact S.1) F) ↔
      (IsSheaf (iU X ≫ F) ∧
        IsPointwiseLeftKan (posetObjProp fun S : CompactOrOpen X ↦ IsOpen S.1) F) :=
  ⟨fun h ↦ isSheaf_and_isPointwiseLeftKan_of_isKSheaf h.1 h.2,
    fun h ↦ isKSheaf_and_isPointwiseRightKan_of_isSheaf hC h.1 h.2⟩

end HigherToposTheory.CompactOrOpen
