module

import HigherToposTheory

/-! The simplicial Eilenberg–MacLane complexes, the comparison of a reduced truncated Kan complex
with `K(π, n + 2)`, and the Kan delooping used for HTT Proposition 6.3.6.6 are available through
the Book root. -/

open HigherToposTheory

-- Simplicial Eilenberg–MacLane complexes from normalized cochains
example : List Lean.Name :=
  [``SimplicialEilenbergMacLane.cochains,
    ``SimplicialEilenbergMacLane.coboundary,
    ``SimplicialEilenbergMacLane.cobdry_cobdry,
    ``SimplicialEilenbergMacLane.cocycles,
    ``SimplicialEilenbergMacLane.coboundaryToCocycles,
    ``SimplicialEilenbergMacLane.exists_cochain_horn_extension,
    ``SimplicialEilenbergMacLane.kanComplex_cochains,
    ``SimplicialEilenbergMacLane.fibration_coboundaryToCocycles,
    ``SimplicialEilenbergMacLane.zeroVertex,
    ``SimplicialEilenbergMacLane.fiber_coboundaryToCocycles,
    ``SimplicialEilenbergMacLane.kanComplex_cocycles,
    ``SimplicialEilenbergMacLane.isPullback_cocycles,
    ``SimplicialEilenbergMacLane.subsingleton_cocycles_obj,
    ``SimplicialEilenbergMacLane.exists_cocycle_extension,
    ``SimplicialEilenbergMacLane.exists_boundary_extension_cocycles]

-- Comparison with `K(π, n + 2)`
example : List Lean.Name :=
  [``SimplicialEilenbergMacLane.homOfCochain,
    ``EilenbergMacLaneComparison.classCochain,
    ``EilenbergMacLaneComparison.cobdry_classCochain,
    ``EilenbergMacLaneComparison.classMap,
    ``EilenbergMacLaneComparison.hasLiftingProperty_boundary_classMap]

-- Kan delooping by Eilenberg–MacLane complexes
example : List Lean.Name :=
  [``isFinal_spaces_of_forall_boundary_extension,
    ``isFinal_cochains,
    ``isFinal_standardPoint,
    ``isTruncatedObject_cocycles,
    ``hasLiftingProperty_boundary_cocycles_toPoint,
    ``isNConnective_cocycles_toPoint,
    ``isPullbackSquare_eilenbergMacLane,
    ``exists_boundary_extension_eilenbergSubcomplex,
    ``eilenbergHomotopyGroup,
    ``eilenbergClassMap,
    ``trivialKanFibrations_eilenbergClassMap,
    ``nonempty_iso_cocycles_eilenbergSubcomplex,
    ``exists_isPullbackSquare_kanDelooping]
