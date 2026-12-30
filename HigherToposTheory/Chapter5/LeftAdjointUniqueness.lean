module

public import HigherToposTheory.Chapter5.OppositeFunctorHomotopies
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter5.LeftAdjointSpaces

/-!
# Uniqueness of left adjoints

Any two left adjoints of a functor of ∞-categories are homotopic, that is, equivalent as objects of
the functor ∞-category. This is dual to the statement for right adjoints in
`Chapter5/RightAdjointUniqueness.lean`, [HTT Remark
5.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358).

`IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint` is the case of simplicial sets in a universe
`u + 1` of `IsQuasicategoryLeftAdjoint.areHomotopic_of_commonRightAdjoint` from
`Chapter5/LeftAdjointSpaces.lean`, which new code should use. This module also exports
`areHomotopic_of_opFunctor_map` from `Chapter5/OppositeFunctorHomotopies.lean`.
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

/-- **Uniqueness of left adjoints.** Any two left adjoints of the same functor are homotopic, that
is, equivalent as objects of `Fun(C, D)`. This is a special case of
`IsQuasicategoryLeftAdjoint.areHomotopic_of_commonRightAdjoint`. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint {C D : SSet.{u + 1}} [C.Quasicategory]
    [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (h' : IsQuasicategoryLeftAdjoint f' g) : AreHomotopic f f' :=
  h.areHomotopic_of_commonRightAdjoint h'

end HigherToposTheory
