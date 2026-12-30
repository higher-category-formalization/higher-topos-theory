module

import HigherToposTheory.Chapter4.RelativeColimitTwoVertexCounterexample

/-!
Narrow-import checks for the hub #3120 two-vertex counterexample to the second paragraph of
HTT Remark 4.3.1.2. The module alone exports the two-vertex simplicial set, its cell structure,
the inner fibration and relative-colimit witness, and refutations of both `IsJoyalHomotopyCartesian`
and `IsJoyalHomotopyCartesianOver`.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

universe u

-- The module alone suffices to combine the positive relative-colimit witness with the negative
-- fixed-base and arbitrary-base homotopy-Cartesian results at any universe level `u`.
example :
    IsPRelativeColimitDiagram twoVertexPointMap.{u} twoVertexEmptyCone.{u} ∧
    ¬ IsJoyalHomotopyCartesian
        (simplicialUndercategoryChange (r := twoVertexEmptyCone.{u} ≫ twoVertexPointMap)
          twoVertexEmptyCone (𝟙 _) twoVertexPointMap (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
          twoVertexEmptyCone (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
          (𝟙 _) twoVertexPointMap (by simp)) ∧
    ¬ IsJoyalHomotopyCartesianOver
        (simplicialUndercategoryChange (r := twoVertexEmptyCone.{u} ≫ twoVertexPointMap)
          twoVertexEmptyCone (𝟙 _) twoVertexPointMap (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
          twoVertexEmptyCone (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{u}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{u}) Δ[0] ≫ twoVertexEmptyCone)
          (𝟙 _) twoVertexPointMap (by simp)) :=
  ⟨isPRelativeColimitDiagram_twoVertex,
    not_isJoyalHomotopyCartesian_twoVertex,
    not_isJoyalHomotopyCartesianOver_twoVertex⟩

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
