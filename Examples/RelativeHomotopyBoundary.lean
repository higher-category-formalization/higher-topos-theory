module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples

noncomputable section

open RelativeHomotopyBoundary

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev constantSpace := SimplicialObject.const (Type 0)

private def firstProjection :
    constantSpace.obj ((Bool × Bool) × Bool) ⟶ constantSpace.obj (Bool × Bool) :=
  constantSpace.map (↾Prod.fst)

private def secondProjection : constantSpace.obj (Bool × Bool) ⟶ constantSpace.obj Bool :=
  constantSpace.map (↾Prod.snd)

private def secondSection : constantSpace.obj Bool ⟶ constantSpace.obj (Bool × Bool) :=
  constantSpace.map (↾fun b ↦ (b, b))

private instance : Fibration secondSection := SSet.fibration_of_const _
private instance : Fibration secondProjection := SSet.fibration_of_const _

private theorem secondSection_comp : secondSection ≫ secondProjection = 𝟙 _ := by
  unfold secondSection secondProjection
  rw [← Functor.map_comp]
  exact constantSpace.map_id _

/-- Two points lie over distinct values of each composite stage. The degree-one
boundary is pointed above this moving base, and the comparison maps are weak
equivalences for the actual degree-zero equator. -/
example :
    firstProjection.app (op ⦋0⦌) ((false, false), true) ≠
        firstProjection.app (op ⦋0⦌) ((true, true), false) ∧
    secondProjection.app (op ⦋0⦌) (false, false) ≠
        secondProjection.app (op ⦋0⦌) (true, true) ∧
    liftedSpherePoint firstProjection secondProjection 0 ≫
        restriction firstProjection secondProjection 0 = liftedEquatorPoint firstProjection 0 ∧
    WeakEquivalence (sourceComparison firstProjection secondProjection 0) ∧
    WeakEquivalence (targetComparison firstProjection 0) := by
  let : Fibration firstProjection := SSet.fibration_of_const _
  refine ⟨?_, ?_, restriction_point _ _ _, ?_⟩
  · change (false, false) ≠ (true, true)
    decide
  · change false ≠ true
    decide
  exact boundary_comparisons firstProjection secondProjection 0

/-- Both short edges of this split triangle move vertices. The identity is
the literal composite, and the component equation uses the degree-one
hemisphere restriction to the degree-zero equator. -/
example :
    secondSection.app (op ⦋0⦌) false ≠ secondSection.app (op ⦋0⦌) true ∧
    secondProjection.app (op ⦋0⦌) (false, false) ≠ secondProjection.app (op ⦋0⦌) (true, true) ∧
    secondSection ≫ secondProjection = 𝟙 _ ∧
    Function.Bijective (boundaryComponents secondSection secondProjection 0) ∧
    ∀ c : π₀ (liftedSphere secondSection secondProjection 0),
      mapπ₀ (targetComparison secondSection 0)
        (boundaryComponents secondSection secondProjection 0
          (mapπ₀ (sourceComparison secondSection secondProjection 0) c)) =
        mapπ₀ (restriction secondSection secondProjection 0) c := by
  have h : trivialFibrations SSet.{0} (secondSection ≫ secondProjection) := by
    rw [secondSection_comp]
    exact (trivialFibrations _).of_isIso _
  refine ⟨?_, ?_, secondSection_comp, bijective_boundaryComponents_of_trivialComposite _ _ h 0,
    boundaryComponents_apply _ _ 0⟩
  · change (false, false) ≠ (true, true)
    decide
  · change false ≠ true
    decide

end

end HigherToposTheory.Examples
