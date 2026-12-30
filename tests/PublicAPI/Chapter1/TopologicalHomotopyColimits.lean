module

import HigherToposTheory

-- TopologicalHomotopyColimits (HTT Remark 1.2.13.6)
example : List Lean.Name :=
  [``HigherToposTheory.StrictEnrichedCocone.isColimitDiagram_topologicalNerve_iff_exhibitsHomotopyColimit,
    ``HigherToposTheory.StrictEnrichedCocone.isHInitial_topologicalNerve_iff_exhibitsHomotopyColimit,
    ``HigherToposTheory.StrictEnrichedCone.isLimitDiagram_topologicalNerve_iff_exhibitsHomotopyLimit,
    ``HigherToposTheory.StrictEnrichedCone.isHFinal_topologicalNerve_iff_exhibitsHomotopyLimit,
    ``HigherToposTheory.StrictTopologicalCocone,
    ``HigherToposTheory.StrictTopologicalCocone.toStrictEnrichedCocone,
    ``HigherToposTheory.StrictTopologicalCocone.nerve,
    ``HigherToposTheory.StrictTopologicalCocone.nerve_base,
    ``HigherToposTheory.StrictTopologicalCocone.nerve_apex,
    ``HigherToposTheory.StrictTopologicalCocone.ExhibitsHomotopyColimit,
    ``HigherToposTheory.StrictTopologicalCocone.isColimitDiagram_nerve_iff_exhibitsHomotopyColimit,
    ``HigherToposTheory.StrictTopologicalCocone.isHInitial_nerve_iff_exhibitsHomotopyColimit,
    ``HigherToposTheory.StrictTopologicalCone,
    ``HigherToposTheory.StrictTopologicalCone.toStrictEnrichedCone,
    ``HigherToposTheory.StrictTopologicalCone.nerve,
    ``HigherToposTheory.StrictTopologicalCone.nerve_base,
    ``HigherToposTheory.StrictTopologicalCone.nerve_apex,
    ``HigherToposTheory.StrictTopologicalCone.ExhibitsHomotopyLimit,
    ``HigherToposTheory.StrictTopologicalCone.isLimitDiagram_nerve_iff_exhibitsHomotopyLimit,
    ``HigherToposTheory.StrictTopologicalCone.isHFinal_nerve_iff_exhibitsHomotopyLimit]
