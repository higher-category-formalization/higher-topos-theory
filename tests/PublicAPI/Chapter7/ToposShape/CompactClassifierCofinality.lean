module

import HigherToposTheory

open HigherToposTheory ToposShape

example : List Lean.Name :=
  [``proSpaceClassifierProjection, ``isKappaCofiltered_compactProSpaceClassifier_over,
    ``isCofinal_op_compactProSpaceClassifier,
    ``IsProSpace.exists_initial_compactClassifier, ``isKappaCofiltered_compactProSpaceClassifier,
    ``exists_small_cofinal_op_compactProSpaceClassifier]
