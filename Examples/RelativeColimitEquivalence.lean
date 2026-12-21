import HigherToposTheory.Chapter4.RelativeColimitEquivalence
import Examples.RelativeColimits

/-!
Witnesses for HTT Remark 4.3.1.2 for the inner fibration `Δ¹ ⟶ Δ⁰` into the quasicategory `Δ⁰`,
with cones on `Δ⁰` given by edges of `Δ¹` through `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`.

* The degenerate edge at `0` is coCartesian, so it is a relative colimit. Its relative
  undercategory comparison is a categorical equivalence and its square of undercategories is
  Joyal homotopy Cartesian.
* The edge `0 ⟶ 1` is not a relative colimit (`Examples/RelativeColimits.lean`). So its
  comparison is not a categorical equivalence and its square is not Joyal homotopy Cartesian,
  although the strict pullback square is
  (`isJoyalHomotopyCartesian_relativeSimplicialUndercategory`).
* Over the non-quasicategory `Λ²₁`, the erratum counterexample shows again that `Λ²₁` is not a
  quasicategory.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

namespace RelativeColimitEquivalenceExamples

noncomputable section

private abbrev toPoint : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

local instance : InnerFibration toPoint :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

/-- The cone on `Δ⁰` given by the degenerate edge at `0`. -/
private abbrev constantCone : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ Δ[1] :=
  (simplicialJoinStdIso 0 0).hom ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

/-- The cone on `Δ⁰` given by the edge `0 ⟶ 1`. -/
private abbrev edgeCone : simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⟶ Δ[1] :=
  (simplicialJoinStdIso 0 0).hom

private theorem isPRelativeColimitDiagram_constantCone :
    IsPRelativeColimitDiagram toPoint constantCone := by
  rw [IsPRelativeColimitDiagram, constantCone, isRelativeColimitDiagram_iff_isCocartesianEdge,
    isCocartesianEdge_iff_shared]
  exact LeanFormalizations.Quasicategories.isCocartesianEdge_const toPoint
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))

private theorem not_isPRelativeColimitDiagram_edgeCone :
    ¬ IsPRelativeColimitDiagram toPoint edgeCone := by
  have h : ¬ IsRelativeColimitDiagram toPoint ((simplicialJoinStdIso 0 0).hom ≫ 𝟙 _) :=
    RelativeColimitsExamples.not_isRelativeColimitDiagram_edge01_stdSimplexZero
  rwa [Category.comp_id] at h

/-- The comparison of the coCartesian degenerate edge is a categorical equivalence. -/
example : SimplicialMap.IsCategoricalEquivalence
    (simplicialUndercategoryRelativeComparison (simplicialJoinInl Δ[0] Δ[0]) constantCone
      toPoint) :=
  (isPRelativeColimitDiagram_iff_isCategoricalEquivalence _ _).1
    isPRelativeColimitDiagram_constantCone

/-- The square of undercategories of the degenerate edge is Joyal homotopy Cartesian. -/
example : IsJoyalHomotopyCartesian
    (simplicialUndercategoryChange (r := constantCone ≫ toPoint) constantCone (𝟙 _) toPoint
      (by simp))
    (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ constantCone)
      constantCone (simplicialJoinInl Δ[0] Δ[0]) (𝟙 _) (by simp))
    (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ constantCone ≫ toPoint)
      (constantCone ≫ toPoint) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 _) (by simp))
    (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ constantCone ≫ toPoint)
      (simplicialJoinInl Δ[0] Δ[0] ≫ constantCone) (𝟙 _) toPoint (by simp)) :=
  (isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian _ _).1
    isPRelativeColimitDiagram_constantCone

/-- The comparison of the edge `0 ⟶ 1` is not a categorical equivalence. -/
example : ¬ SimplicialMap.IsCategoricalEquivalence
    (simplicialUndercategoryRelativeComparison (simplicialJoinInl Δ[0] Δ[0]) edgeCone toPoint) :=
  fun h ↦ not_isPRelativeColimitDiagram_edgeCone
    ((isPRelativeColimitDiagram_iff_isCategoricalEquivalence _ _).2 h)

/-- The square of undercategories of the edge `0 ⟶ 1` is not Joyal homotopy Cartesian, while the
strict pullback square through the same cospan is. -/
example : ¬ IsJoyalHomotopyCartesian
      (simplicialUndercategoryChange (r := edgeCone ≫ toPoint) edgeCone (𝟙 _) toPoint
        (by simp))
      (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone)
        edgeCone (simplicialJoinInl Δ[0] Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
        (edgeCone ≫ toPoint) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
        (simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone) (𝟙 _) toPoint (by simp)) ∧
    IsJoyalHomotopyCartesian
      (pullback.snd
        (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
          (simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone) (𝟙 _) toPoint (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
          (edgeCone ≫ toPoint) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 _) (by simp)))
      (pullback.fst
        (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
          (simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone) (𝟙 _) toPoint (by simp))
        (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
          (edgeCone ≫ toPoint) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 _) (by simp)))
      (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
        (edgeCone ≫ toPoint) (simplicialJoinInl Δ[0] Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange (r := simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone ≫ toPoint)
        (simplicialJoinInl Δ[0] Δ[0] ≫ edgeCone) (𝟙 _) toPoint (by simp)) := by
  let : Mono (simplicialJoinInl (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  exact ⟨fun h ↦ not_isPRelativeColimitDiagram_edgeCone
    ((isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian _ _).2 h),
    isJoyalHomotopyCartesian_relativeSimplicialUndercategory _ _ _⟩

/-- The erratum example recovers that `Λ²₁` is not a quasicategory: over a quasicategory every
undercategory projection is a left fibration (HTT Corollary 2.1.2.2). -/
example : ¬ (Λ[2, 1] : SSet.{0}).Quasicategory := fun _ ↦
  not_isLeftFibration_simplicialUndercategoryProjection_horn_two_one
    (isLeftFibration_simplicialUndercategoryProjection _)

end

end RelativeColimitEquivalenceExamples
