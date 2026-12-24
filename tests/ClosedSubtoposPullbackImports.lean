module

import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.ClosedSubtoposPullback

/-!
A `module` import of `HigherToposTheory.Chapter7.ClosedSubtoposPullback` gives the statements of HTT
Proposition 7.3.2.12. The restricted functors and the composition functors are exposed.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ClosedComplementSubtopos Opposite SSet
open HigherToposTheory.ClosedSubtoposPullback HigherToposTheory.ClosedSubtoposLocalization
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``isLeftAdjointableSquare_closedSubtopos, ``isPullback_geometricMorphisms_closedSubtopos,
    ``isJoyalHomotopyCartesian_geometricMorphisms_closedSubtopos,
    ``isPullback_equivalenceCore_geometricMorphisms_closedSubtopos,
    ``isHomotopyCartesian_equivalenceCore_geometricMorphisms_closedSubtopos,
    ``exists_geometricMorphism_closedSubtopos_iff, ``exists_closedSubtoposSquare,
    ``subterminalClassMap_eq_of_areHomotopic, ``nonempty_iso_sheafPullback_openSubterminal,
    ``exists_sheaves_equivalence_closedSubtopos_sheafPullback]

section

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {πL : Y ⟶ X} {πR : X ⟶ Y}

/-- On objects the restricted functor is `π_*`. -/
example (adj : IsQuasicategoryLeftAdjoint πL πR) (U : Y _⦋0⦌)
    (x : (closedSubtopos X (πL.app (op ⦋0⦌) U) : SSet.{u}) _⦋0⦌) :
    ((closedSubtoposDirectImage adj U).app (op ⦋0⦌) x).1 = πR.app (op ⦋0⦌) x.1 :=
  rfl

/-- On classes of subterminal objects `π^*` is given by its values. -/
example (hL : IsLeftExact πL)
    (hY : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (u : SubterminalObject Y) : closedSubtoposOfSubterminal X
      (subterminalClassMap hL hY (subterminalClassMk u)) = closedSubtopos X (πL.app (op ⦋0⦌) u.1) :=
  rfl

end

/-- The functor in HTT Lemma 7.3.2.11 is the composition functor of the inclusion. -/
example {X Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) (hX : IsInfinityTopos.{u, u + 1} X)
    (U : X _⦋0⦌) : geometricPostcomp hZ hX U =
      geometricMorphismsPostcomp Z (isGeometricMorphism_closedSubtopos_ι hX U) :=
  rfl
