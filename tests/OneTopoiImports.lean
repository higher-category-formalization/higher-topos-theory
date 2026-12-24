module

import HigherToposTheory.Chapter6.OneTopoi

open HigherToposTheory

example : List Lean.Name :=
  [``isNTopos_one_iff, ``isNTopos_one_iff_homotopyCategory, ``isNTopos_one_nerve_iff,
    ``isNTopos_one_nerve_asSmall_iff, ``IsNTopos.categoricalEquivalences_nerveUnit,
    ``IsNTopos.isOrdinaryTopos_homotopyCategory]
