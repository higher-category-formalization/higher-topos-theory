module

import HigherToposTheory.Chapter7.HomotopyGroupGrpNatural

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyGroupGrpNatural` exposes the functor `π₁`
from Eilenberg-MacLane objects of degree one to group objects.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``cechNerveFamily, ``cechNerveFamily_evalAtVertex, ``isCechNerveOf_cechNerveFamily,
    ``eilenbergMacLaneGrpFunctor, ``eilenbergMacLaneGrpFunctor_obj, ``MulFaces,
    ``exists_natIso_mulFaces_eilenbergMacLaneOneToGrp, ``eilenbergMacLaneTargetVertex,
    ``exists_natIso_eilenbergMacLaneGrpFunctor, ``exists_natIso_eilenbergMacLaneOne_homotopyGroup,
    ``exists_grpFunctor_homotopyGroup, ``IsInducedByComultiplication,
    ``IsInfinityTopos.exists_homotopyGroupFunctor_grp_natural]
