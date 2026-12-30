module

import HigherToposTheory

-- The umbrella import alone must expose the topological homotopy limits API (HTT Remark 1.2.13.3).
example : List Lean.Name := [
  ``HigherToposTheory.forgetEnrichmentHomOfPoint,
  ``HigherToposTheory.toHomotopyCategory_map_forgetEnrichmentHomOfPoint,
  ``HigherToposTheory.toHomotopyCategory_full,
  ``HigherToposTheory.cgContravariantHom,
  ``HigherToposTheory.cgCovariantHom,
  ``HigherToposTheory.topologicalContravariantHom,
  ``HigherToposTheory.topologicalCovariantHom,
  ``HigherToposTheory.topologicalContravariantHom_componentsIso,
  ``HigherToposTheory.topologicalCovariantHom_componentsIso,
  ``HigherToposTheory.homotopyLimit_unique_of_weakZigzag,
  ``HigherToposTheory.homotopyColimit_unique_of_weakZigzag,
  ``HigherToposTheory.representedLimitDiagram,
  ``HigherToposTheory.representedLimitDiagramMap,
  ``HigherToposTheory.representedLimitCone,
  ``HigherToposTheory.IsTopologicalHomotopyLimit,
  ``HigherToposTheory.representedColimitDiagram,
  ``HigherToposTheory.representedColimitDiagramMap,
  ``HigherToposTheory.representedColimitCone,
  ``HigherToposTheory.IsTopologicalHomotopyColimit,
  ``HigherToposTheory.isTopologicalHomotopyLimit_unique,
  ``HigherToposTheory.isTopologicalHomotopyColimit_unique,
  ``HigherToposTheory.isTopologicalHomotopyLimit_of_homotopyEquiv,
  ``HigherToposTheory.isTopologicalHomotopyColimit_of_homotopyEquiv]
