import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``boundedConnectedAffineMappingInclusion, ``boundedConnectedAffineMappingInclusion_cofinal,
    ``boundedConnectedAffineMappingCone, ``boundedConnectedAffineMappingCone_base,
    ``boundedConnectedAffineMappingDiagram_eq,
    ``boundedConnectedAffineMappingCone_apex, ``boundedConnectedAffineMappingCone_leg,
    ``isColimitDiagram_boundedConnectedAffineMappingCone,
    ``isColimitDiagram_boundedConnectedAffineMappingCone_pre]
