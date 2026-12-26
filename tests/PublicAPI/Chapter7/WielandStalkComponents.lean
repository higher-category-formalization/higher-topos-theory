module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.WielandProfiniteSite

example : List Lean.Name :=
  [``stalkComponentCocone,
    ``isColimit_stalkComponentCocone,
    ``spaceStalkPointIso,
    ``spaceStalkStageι,
    ``spaceStalkStageι_comp,
    ``spaceStalkCocone,
    ``isColimit_spaceStalkCocone,
    ``spaceStalkPointIso_ι,
    ``spaceStalkStageι_naturality,
    ``spaceStalkPointNatIso]
