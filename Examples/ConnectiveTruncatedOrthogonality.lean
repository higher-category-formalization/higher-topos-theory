module

import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all Examples.ConnectiveMorphisms
import all Examples.SpacesEffectiveEpimorphisms

/-!
# The degree in the orthogonality of connective morphisms and truncated objects

By HTT Corollary 6.5.1.14, an `(n + 1)`-connective morphism `f : x ⟶ y` induces an equivalence
`Map(y, w) ⟶ Map(x, w)` for every `n`-truncated object `w`. We take `n = 0` in the ∞-category of
spaces.

1. `B(ℤ/2) ⟶ pt` is `1`-connective, and it is not an equivalence. So every map from `B(ℤ/2)` to a
   set `A` factors through the point.
2. Let `S` be the set with two elements. The map `S ⟶ pt` is `0`-connective and `S` is
   `0`-truncated, but the identity of `S` does not factor through the point. So
   `Map(pt, S) ⟶ Map(S, S)` is not an equivalence, and `(n + 1)`-connective cannot be replaced by
   `n`-connective.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheory.Examples.ConnectiveMorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectiveTruncatedOrthogonality

/-- Every map from `B(ℤ/2)` to a set factors through the point, up to homotopy. -/
example (A : Type) (φ : HomotopyCategory.mk (spaces.ofKan (KanCat.of B2)) ⟶
    HomotopyCategory.mk (spaces.ofKan (discreteKan A))) :
    ∃ ψ, homMk (spacesEdge (toPt B2)) ≫ ψ = φ := by
  have := spacesAmbient.quasicategory
  refine exists_homMk_comp_eq_of_isIso_nativePrecomposition _
    (spacesAmbient.isIso_nativePrecomposition (n := 0) _ ?_
      (isTruncatedObject_ofKan_discreteKan A)) φ
  exact (isNConnective_one_iff basepoint).2 surjective_mapπ₀_basepoint

/-- The map from the set with two elements to the point is `0`-connective, and its target set is
`0`-truncated. But precomposition with it is not an equivalence on maps to that set. -/
example : IsNConnective (connectivityDegreeOfInt 0) (spacesEdge (toPt discBool)) ∧
    IsTruncatedObject 0 (spaces.ofKan (KanCat.of discBool)) ∧
      ¬ IsIso (nativePrecomposition (spaces.ofKan (KanCat.of discBool))
        (SSet.yonedaEquiv.symm (spacesEdge (toPt discBool)).edge)) := by
  have := spacesAmbient.quasicategory
  have hs := (comp_eq inlBool).trans (HomotopyCategory.homMk_id _)
  refine ⟨(isNConnective_zero_iff _).2 (spacesAmbient.isEffectiveEpimorphism_of_comp
    (comp_eq inlBool) ?_), isTruncatedObject_ofKan_discreteKan Bool, fun h ↦ ?_⟩
  · have := isNConnective_of_isIso (Edge.id (spaces.ofKan (KanCat.of pt)))
      (by rw [HomotopyCategory.homMk_id]; infer_instance) 0
    exact (isNConnective_zero_iff _).1 this
  · -- A factorization of the identity through the point makes the inclusion of a point invertible.
    obtain ⟨ψ, hψ⟩ := exists_homMk_comp_eq_of_isIso_nativePrecomposition _ h (𝟙 _)
    have hψ' : ψ = homMk (spacesEdge inlBool) := by
      rw [← Category.id_comp ψ, ← hs, Category.assoc, hψ, Category.comp_id]
    have : IsIso (homMk (spacesEdge inlBool)) := ⟨_, hs, hψ' ▸ hψ⟩
    exact not_isEffectiveEpimorphism_inlBool
      ((isNConnective_zero_iff _).1 (isNConnective_of_isIso _ this 0))

/-- Sets are hypercomplete objects of the ∞-category of spaces. -/
example (A : Type) : spaces.ofKan (discreteKan A) ∈ (hypercompletion spaces.{0}).obj (op ⦋0⦌) :=
  have := spacesAmbient.quasicategory
  spacesAmbient.mem_hypercompletion_of_isTruncatedObject (isTruncatedObject_ofKan_discreteKan A)

end HigherToposTheory.Examples.ConnectiveTruncatedOrthogonality
