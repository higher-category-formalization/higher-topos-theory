module

import HigherToposTheory.Chapter7.OpenSubsetSlices

/-!
The module on slices over open subsets gives its public names, and `IsEmptyOutside` unfolds: every
presheaf is empty outside the whole space.
-/

open HigherToposTheory SSet TopologicalSpace

universe u

example : List Lean.Name :=
  [``exists_trivialKanFibrations_simplicialOvercategory_fullSubcategory,
    ``isPointwiseLeftKan_iff_isEmptyOutside, ``exists_leftAdjoint_sheafOpenRestriction,
    ``categoricalEquivalences_slice_sheafOpenRestriction,
    ``categoricalEquivalences_slice_openSubterminal,
    ``areHomotopic_slicePullback_sheafOpenRestriction,
    ``areHomotopic_slicePullback_openSubterminal]

example {Y : Type (u + 1)} [TopologicalSpace Y]
    (F : CategoryTheory.nerve (Opens Y)ᵒᵖ ⟶ spaces.{u}) : IsEmptyOutside ⊤ F :=
  fun _ hW ↦ (hW le_top).elim
