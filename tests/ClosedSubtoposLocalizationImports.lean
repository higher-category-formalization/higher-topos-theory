module

import HigherToposTheory.Chapter7.ClosedSubtoposLocalization

/-!
A `module` import of `HigherToposTheory.Chapter7.ClosedSubtoposLocalization` gives HTT Proposition
7.3.2.3, the left exact reflector onto the closed subtopos and HTT Lemma 7.3.2.11. The generating
class is exposed.
-/

open CategoryTheory HigherToposTheory SSet
open HigherToposTheory.LocalEquivalences HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposLocalization
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``initialArrowsOver, ``stronglySaturatedClosure_initialArrowsOver,
    ``initialArrowsOver_subset_monomorphismArrows,
    ``isTopological_stronglySaturatedClosure_initialArrowsOver,
    ``mem_awayClass_of_isPullbackSquare, ``isPullbackStableArrowClass_awayClass,
    ``awayClass_eq_of_isEffectiveEpimorphism, ``exists_mem_awayClass_isTrivialOn,
    ``isReflectiveSubcategory_isTrivialOn, ``invertedArrows_eq_awayClass,
    ``nonempty_iso_reflector, ``exists_isLeftExact_reflection,
    ``isClosedImmersion_closedSubtopos_ι_of_isInfinityTopos,
    ``exists_iso_geometricMorphisms_closedSubtopos, ``isTrivialOn_of_isColimitDiagram]

/-- The left exact reflector and the ∞-topos structure need no hypothesis on `U`. -/
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    IsGeometricMorphism (closedSubtopos X U).ι ∧
      IsInfinityTopos.{u, u + 1} (closedSubtopos X U : SSet.{u + 1}) :=
  ⟨isGeometricMorphism_closedSubtopos_ι hX U, isInfinityTopos_closedSubtopos hX U⟩
