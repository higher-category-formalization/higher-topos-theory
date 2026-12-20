module

import HigherToposTheory

/-! The public diagram classes and their lifting criteria are available through the Book root. -/

open CategoryTheory HomotopicalAlgebra HigherToposTheory

example : List Lean.Name := [
  ``injectiveCofibrations, ``injectiveCofibrations_iff,
  ``projectiveFibrations, ``projectiveFibrations_iff,
  ``diagramWeakEquivalences, ``diagramWeakEquivalences_iff,
  ``projectiveGenerators, ``projectiveGenerators_rlp, ``projectiveDiagram_isLocallyPresentable,
  ``projectiveDiagramModelCategory, ``projectiveDiagramModelCategory_classes,
  ``projectiveDiagramModelCategory_generators, ``kanQuillenModelCategory,
  ``projectiveKanQuillenModelCategory, ``projectiveKanQuillenModelCategory_fibrations,
  ``projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
  ``projectiveKanQuillenModelCategory_weakEquivalences,
  ``projectiveKanQuillenModelCategory_geometricWeakEquivalences,
  ``projectiveKanQuillenModelCategory_cofibrations]

universe u v w z

example {J : Type u} [Category.{v} J] {A : Type w} [Category.{z} A] [ModelCategory A]
    (F : J ⥤ A) :
    injectiveFibrations J A (𝟙 F) ∧ projectiveCofibrations J A (𝟙 F) := by
  rw [injectiveFibrations_iff, projectiveCofibrations_iff]
  constructor
  · intro X Y i _ _
    infer_instance
  · intro X Y p _ _
    infer_instance
