module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.IsHomotopyLimit.whiskerEquivalence,
  ``HigherToposTheory.FibrantCospanResolution.injectiveReplacement,
  ``HigherToposTheory.isHomotopyLimit_cospan_of_isHomotopyPullback,
  ``HigherToposTheory.contravariantHomotopyPullback_of_vertexFiberFibrations,
  ``HigherToposTheory.relativeNerveClassifiedCone,
  ``HigherToposTheory.relativeNerveClassifiedCone_base,
  ``HigherToposTheory.relativeNerveClassifiedCone_apex,
  ``HigherToposTheory.isLimitDiagram_relativeNerveClassifiedCone,
  ``HigherToposTheory.relativeNerveClassifiedCone_classifies_value,
  ``HigherToposTheory.exists_classifyingCone_of_isCovariantHomotopyLimit,
  ``HigherToposTheory.contravariantHomotopyPullback_relativeDiagramCores_of_isPushout,
  ``HigherToposTheory.isHomotopyPullback_relativeDiagramCores_of_isPushout,
  ``HigherToposTheory.isCovariantHomotopyLimit_op_relativeDiagramCores_of_isPushout,
  ``HigherToposTheory.HasPrintedYonedaRepresentative,
  ``HigherToposTheory.hasPrintedYonedaRepresentative_of_isCovariantHomotopyLimit,
  ``HigherToposTheory.hasPrintedYonedaRepresentative_relativeDiagramCore_of_isPushout,
  ``HigherToposTheory.hasPrintedYonedaRepresentative_iff_of_rightFibrationSectionEquivalence,
  ``HigherToposTheory.hasPrintedYonedaRepresentative_compactArrowCommaDegrees,
  ``HigherToposTheory.printedYonedaZigzag_of_rightFibrationSliceRepresentative,
  ``HigherToposTheory.hasPrintedYonedaRepresentative_compactArrowCommaDegreeZero,
  ``HigherToposTheory.hasPrintedYonedaRepresentative_compactArrowCommaDegrees_of_degreeOne
]

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

example {Y : SSet.{u}} (P : Over Y.op) (x : Y _⦋0⦌)
    (h : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
      (Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x)))) :
    HasPrintedYonedaRepresentative P :=
  (hasPrintedYonedaRepresentative_iff P).2 ⟨x, h⟩

example {Y : SSet.{u}} (P : Over Y.op) (h : HasPrintedYonedaRepresentative P) :
    ∃ x : Y _⦋0⦌, LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map P.hom))
      (Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x))) :=
  (hasPrintedYonedaRepresentative_iff P).1 h
