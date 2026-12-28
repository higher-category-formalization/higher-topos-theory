import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

example : List Lean.Name :=
  [``TruncatedTest, ``postnikovWeakTestMap,
   ``connectedPostnikovRadial, ``actualPostnikov_naturality_iff_radial]
