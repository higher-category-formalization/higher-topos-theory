module

import HigherToposTheory.Chapter7.HomotopyGroupGrp

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyGroupGrp` exposes the comparison of the
group structure of the homotopy group `π₁` with the one of HTT Proposition 7.2.2.12 in degree one.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``SlicePullback.fibreFunctor, ``discreteObjectsInclusion, ``eilenbergMacLaneOneToGrp,
    ``HasFaceMultiplication, ``ConnectivityAmbient.exists_iso_cotensorEvaluation_grp,
    ``IsInfinityTopos.nonempty_iso_eilenbergMacLaneOneToGrp,
    ``IsInfinityTopos.exists_homotopyGroupFunctor_grp]
