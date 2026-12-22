module

import HigherToposTheory.Chapter1.RealizedSimplexBoundary
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter7.SliceHomotopyDimensionCW
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Contractible

/-!
# Examples for HTT Example 7.2.1.4

The slice of the ∞-category of spaces over the circle has homotopy dimension exactly `1`. The circle
is the singular complex of the realization of the boundary `∂Δ²`, a CW complex of dimension `1`. A
bound by `0` would make it contractible, but its fundamental group is `ℤ`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheoryExamples.SliceHomotopyDimensionCW

/-- The realization of `∂Δ²` is homeomorphic to `ℝ/ℤ`. -/
private theorem nonempty_homeomorph_addCircle :
    Nonempty ((toTop.obj (∂Δ[2] : SSet.{0}) : TopCat.{0}) ≃ₜ AddCircle (1 : ℝ)) := by
  let e₁ : toTop.obj (∂Δ[2] : SSet.{0}) ≅ TopCat.diskBoundary.{0} 2 :=
    Arrow.leftFunc.mapIso (RealizedSimplex.boundaryArrowIso 2)
  let e₂ : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by simp
  let e₃ : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 := Homeomorph.setCongr (by ext z; simp)
  exact ⟨(TopCat.homeoOfIso e₁).trans (Homeomorph.ulift.trans (e₂.symm.trans
    (e₃.symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm)))⟩

private theorem not_contractibleSpace_addCircle : ¬ ContractibleSpace (AddCircle (1 : ℝ)) := by
  intro h
  have := (AddCircle.windingNumberIso (p := 1) (0 : AddCircle (1 : ℝ))).symm.injective.subsingleton
  exact not_subsingleton (Multiplicative ℤ) this

/-- The circle, as a Kan complex. -/
private noncomputable abbrev circle : KanCat.{0} := singularKan.obj (toTop.obj (∂Δ[2] : SSet.{0}))

/-- The slice of spaces over the circle has homotopy dimension at most `1`, and not at most `0`. -/
example :
    HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan circle) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan circle))) 1 ∧
      ¬ HasHomotopyDimensionLE
        (simplicialOvercategory (SSet.const (spaces.ofKan circle) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan circle))) 0 := by
  refine ⟨hasHomotopyDimensionLE_slice_spaces_singularKan_toTop _ 1, fun h ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_homeomorph_addCircle
  have hZ : IsHomotopyRetractOfCWComplex (TopCat.of (AddCircle (1 : ℝ))) 0 :=
    ((hasHomotopyDimensionLE_slice_spaces_iff _ _).1 h).congr
      ((realizedSingularCounitHomotopyEquiv (∂Δ[2] : SSet.{0})).trans e.toHomotopyEquiv)
  have : PathConnectedSpace (TopCat.of (AddCircle (1 : ℝ))) :=
    (AddCircle.homeomorphCircle one_ne_zero).symm.surjective.pathConnectedSpace
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
  exact not_contractibleSpace_addCircle hZ.contractibleSpace

end HigherToposTheoryExamples.SliceHomotopyDimensionCW
