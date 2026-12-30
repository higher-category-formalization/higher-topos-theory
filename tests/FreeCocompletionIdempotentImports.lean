module

import HigherToposTheory.Chapter5.FreeCocompletionIdempotent

/-!
Narrow-import regression test for `HigherToposTheory.Chapter5.FreeCocompletionIdempotent`.
Verifies `@[expose]` transparency and public name availability with no extra imports.
-/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories (Idem)

universe v

-- Verify `@[expose]` definitional transparency through the narrow `module` import.
example (𝒦 : ObjectProperty SSet.{v}) (C : SSet.{v}) :
    colimitDiagramsIndexedBy 𝒦 C = { d | 𝒦 d.1 ∧ IsColimitDiagram d.2 } := rfl

example (𝒦 𝒦' : ObjectProperty SSet.{v}) {C P : SSet.{v}} (j : C ⟶ P) :
    IsRelativeFreeCocompletion 𝒦 𝒦' j =
      IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C) j := rfl

example (K : SSet.{v}) : idemShape.{v} K = (K = Idem.{v}) := rfl

example : List Lean.Name := [
  ``HigherToposTheory.colimitDiagramsIndexedBy,
  ``HigherToposTheory.IsRelativeFreeCocompletion,
  ``HigherToposTheory.functorsCarryingToColimits_colimitDiagramsIndexedBy,
  ``HigherToposTheory.IsRelativeFreeCocompletion.preservesColimits,
  ``HigherToposTheory.colimitDiagramsIndexedBy_bot,
  ``HigherToposTheory.isRelativeFreeCocompletion_bot_iff,
  ``HigherToposTheory.isRelativeFreeCocompletion_yoneda,
  ``HigherToposTheory.isRelativeFreeCocompletion_printedYonedaEmbedding,
  ``HigherToposTheory.isRelativeFreeCocompletion_bot_smallShapes_iff_exists_categoricalEquivalence,
  ``HigherToposTheory.isRelativeFreeCocompletion_bot_smallShapes_printed_iff_exists_categoricalEquivalence,
  ``HigherToposTheory.idemShape,
  ``HigherToposTheory.admitsColimitsIndexedBy_idemShape_iff,
  ``HigherToposTheory.preservesColimitsIndexedBy_idemShape,
  ``HigherToposTheory.functorsPreservingColimits_idemShape,
  ``HigherToposTheory.IsIdempotentCompletion.comp_categoricalEquivalences,
  ``HigherToposTheory.IsIdempotentCompletion.of_areHomotopic,
  ``HigherToposTheory.exists_sameUniverse_idempotentCompletion,
  ``HigherToposTheory.IsIdempotentCompletion.isFreeCocompletion_idemShape,
  ``HigherToposTheory.isFreeCocompletion_idemShape_iff_isIdempotentCompletion,
  ``HigherToposTheory.isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion,
  ``HigherToposTheory.exists_isRelativeFreeCocompletion_bot_idemShape]
