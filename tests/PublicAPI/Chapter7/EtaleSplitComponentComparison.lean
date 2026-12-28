import HigherToposTheory

open HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``labelLeg_chart, ``realize_map_component, ``componentToLabel_chart,
    ``componentToLabel_bijective, ``splitLabelRealization, ``splitComponentsToPresheaf,
    ``isIso_splitComponentsToPresheaf_app, ``connectedSplitComponentsIso]
