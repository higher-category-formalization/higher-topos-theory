module

import HigherToposTheory.Chapter7.ClosedSubtoposSheaves

/-!
A `module` import of `HigherToposTheory.Chapter7.ClosedSubtoposSheaves` gives HTT Corollary
7.3.2.10.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ClosedComplementSubtopos TopologicalSpace
open HigherToposTheory.ClosedSubtoposLocalization Topology

universe u

example : List Lean.Name :=
  [``isClosedImmersion_sheafDirectImage, ``isClosedImmersion_sheafDirectImage_compl]

-- The statement for maps applies to a space in `Type u` through its lift to `Type (u + 1)`.
example {X : Type u} [TopologicalSpace X] (U : Opens X) :
    IsClosedImmersion (sheafDirectImage (⟨fun z ↦ ⟨z.down.val⟩, continuous_uliftUp.comp
      (continuous_subtype_val.comp continuous_uliftDown)⟩ :
        C(ULift.{u + 1} ↥(U : Set X)ᶜ, ULift.{u + 1} X)) spaces.{u}) := by
  refine isClosedImmersion_sheafDirectImage _ (U.comap ⟨ULift.down, continuous_uliftDown⟩) ?_ ?_
  · exact Homeomorph.ulift.symm.isInducing.comp
      (IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing)
  · ext x
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.down.property, fun hx ↦ ⟨⟨⟨x.down, hx⟩⟩, rfl⟩⟩
