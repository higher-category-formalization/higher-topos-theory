module

import HigherToposTheory.Chapter7.CellLikeToposFibres

/-!
A `module` import of `HigherToposTheory.Chapter7.CellLikeToposFibres` gives HTT Proposition 7.3.6.4.
It applies to a proper composite of two geometric morphisms with fully faithful inverse images.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeShapeEquivalence HigherToposTheory.CellLikeToposFibres
open HigherToposTheory.ProperGeometricMorphisms

universe u

example : List Lean.Name :=
  [``exists_section_inverseImage, ``areHomotopic_pushforward_spaces,
    ``hasTrivialShape_iff_hasTrivialShape, ``isToposCellLike_iff_leftAdjoint,
    ``isToposFiberProduct_of_equivalences, ``hasTrivialShape_iff_forall_isIso_map_unit,
    ``hasTrivialShape_of_isToposCellLike, ``isToposCellLike_of_forall_hasTrivialShape,
    ``isToposCellLike_iff_forall_hasTrivialShape,
    ``exists_isToposFiberProduct_comp_closedSubtopos, ``isToposCellLike_iff_of_t1Space,
    ``exists_isToposFiberProduct, ``isToposCellLike_iff_of_hasEnoughPoints]

/-- Let `p` and `r` have fully faithful inverse images and suppose that `r ∘ p` is proper. Then the
pullback of `r ∘ p` along every point has trivial shape, for every geometric morphism to spaces. -/
example {X Y Z X' : SSet.{u + 1}} {p : GeometricMorphism.{u, u + 1} X Y}
    {r : GeometricMorphism.{u, u + 1} Y Z} (hp : HasFullyFaithfulInverseImage p)
    (hr : HasFullyFaithfulInverseImage r) (h : IsProperGeometricMorphism (p.comp r))
    {q : InfinityToposPoint Z} {q' : GeometricMorphism.{u, u + 1} X' X}
    {s t : GeometricMorphism.{u, u + 1} X' spaces.{u}}
    (hs : IsToposFiberProduct q' s (p.comp r) q) : HasTrivialShape t :=
  (hasTrivialShape_iff_hasTrivialShape s t).1
    (hasTrivialShape_of_isToposCellLike ⟨h, hp.comp hr⟩ hs)
