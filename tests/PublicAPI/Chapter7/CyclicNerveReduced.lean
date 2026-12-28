module

import HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.WielandUnstableSquares.nerveModule_topSq_injective,
    ``HigherToposTheory.WielandUnstableSquares.topSq_injective_of_injective_to_nerveModule,
    ``HigherToposTheory.WielandUnstableSquares.map_to_nerveModule_eq_zero_of_topSq_eq_zero,
    ``HigherToposTheory.WielandUnstableSquares.map_to_nerveModule_eq_zero_of_desuspended_instability]
