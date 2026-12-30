module

import HigherToposTheory.Chapter6.NToposValueTruncation
import HigherToposTheory.Chapter2.NCategories
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
Examples for `HigherToposTheory.Chapter6.NToposValueTruncation` (HTT Proposition 6.4.3.6, the step
"`G` factors through `P≤n−1(C)`").

The hypothesis of `isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid` is produced from
an `n`-category through HTT Proposition 6.4.3.4, and the conclusion is read off at two different
levels: the poset `Fin 2` (a `0`-category, so its values are `(-1)`-truncated) and the walking
isomorphism `Codiscrete Bool` (a `1`-category, so its values are `0`-truncated).
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.NToposValueTruncation

private abbrev P := nerve (Fin 2)
private abbrev W := nerve (Codiscrete Bool)

/-- Every effective groupoid object of the nerve of the poset `Fin 2` is `0`-efficient, and the
identity right adjoint takes `(-1)`-truncated values: each vertex, in particular the non-final
vertex `0`, has `(-1)`-truncated mapping spaces into it. -/
example : IsTruncatedObject (-1) (nerveVertex (0 : Fin 2) : P _⦋0⦌) := by
  have h := (categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient
    (C := P) 0).1
      ⟨P, 𝟙 P, isNCategory_zero_nerve _, SimplicialMap.IsCategoricalEquivalence.of_isIso _⟩
  have := isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl P)) h (nerveVertex (0 : Fin 2))
  simpa using this

/-- The same step one level up: in the walking isomorphism, a `1`-category, every vertex is
`0`-truncated. -/
example (b : Bool) :
    IsTruncatedObject 0 (nerveVertex (Codiscrete.mk b) : W _⦋0⦌) := by
  have h := (categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient
    (C := W) 1).1
      ⟨W, 𝟙 W, isNCategory_one_nerve _, SimplicialMap.IsCategoricalEquivalence.of_isIso _⟩
  have := isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid
    (isQuasicategoryLeftAdjoint_of_iso (Iso.refl W)) h (nerveVertex (Codiscrete.mk b))
  simpa using this

end HigherToposTheory.Examples.NToposValueTruncation
