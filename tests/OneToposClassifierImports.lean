module

import HigherToposTheory.Chapter6.OneToposClassifier

/-!
Import regression test for `HigherToposTheory.Chapter6.OneToposClassifier` (HTT Remarks 6.4.1.3 and
6.4.1.8).
-/

open HigherToposTheory

example : List Lean.Name :=
  [``isNTopos_one_nerve_iff_hasSubobjectClassifier,
    ``isNTopos_one_iff_homotopyCategory_hasSubobjectClassifier]
