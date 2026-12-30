module

import HigherToposTheory

open HigherToposTheory

-- RelativeColimitTwoVertexCounterexample (hub #3120 two-vertex counterexample to HTT Remark 4.3.1.2)
example : List Lean.Name :=
  [``twoVertexComplex,
    ``twoVertexZero,
    ``twoVertexOne,
    ``twoVertexEdge01,
    ``twoVertexEdge10,
    ``twoVertexTri010,
    ``twoVertexTri101,
    ``twoVertexPointMap,
    ``twoVertexEmptyCone,
    ``twoVertexZero_ne_one,
    ``twoVertexComplex_eq_zero_or_one,
    ``twoVertexEdge01_d₁,
    ``twoVertexEdge01_d₀,
    ``twoVertexEdge10_d₁,
    ``twoVertexEdge10_d₀,
    ``twoVertexTri010_d₂,
    ``twoVertexTri010_d₀,
    ``twoVertexTri010_d₁,
    ``twoVertexTri101_d₂,
    ``twoVertexTri101_d₀,
    ``twoVertexTri101_d₁,
    ``isEmpty_nonDegenerate_twoVertexComplex,
    ``twoVertexComplex_nonDegenerate_one,
    ``twoVertexComplex_nonDegenerate_two,
    ``coherentIso_map_twoVertexComplex_const,
    ``innerFibration_twoVertexPointMap,
    ``isIso_relativeComparison_twoVertex,
    ``isPRelativeColimitDiagram_twoVertex,
    ``not_isJoyalHomotopyCartesian_twoVertex,
    ``not_quasicategory_twoVertexComplex,
    ``not_isJoyalHomotopyCartesianOver_twoVertex]
