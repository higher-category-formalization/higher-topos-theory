module

public import HigherToposTheory.Chapter6.OriginalHemisphere.DegreeOneBoundaryTransport
import all HigherToposTheory.Chapter6.OriginalHemisphere.DegreeOneBoundaryTransport
public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeOne
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeOne
public import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
public import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
public import Mathlib.CategoryTheory.Endomorphism
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# The oriented action of the second strict fiber

The acting automorphism belongs to the homotopy category of the actual
fiber of the second map. Its action on the first fiber is restriction of
the checked transport action along the fiber projection.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

public abbrev qFiber {Y Z : SSet.{u}} (q : Y ⟶ Z) (z : Z _⦋0⦌) :=
  pullback q (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z)

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private instance {Y Z : SSet.{u}} (q : Y ⟶ Z) [Fibration q]
    (z : Z _⦋0⦌) : (qFiber q z).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hq := (kanFibrations_eq_left_inf_right ▸ (fibration_iff q).1 ‹Fibration q›).1
  exact kanComplex_pullback_of_leftFibrations q hq (SSet.const z)

public abbrev qFiberProjection {Y Z : SSet.{u}} (q : Y ⟶ Z) (z : Z _⦋0⦌) :
    qFiber q z ⟶ Y :=
  pullback.fst q (SSet.const z)

private abbrev loopProjection {Y Z : SSet.{u}} (q : Y ⟶ Z) (z : Z _⦋0⦌)
    (v : (qFiber q z) _⦋0⦌) :
    Aut (HomotopyCategory.mk v) →*
      Aut (HomotopyCategory.mk ((qFiberProjection q z).app _ v)) :=
  (mapHomotopyCategory (qFiberProjection q z)).mapAut (HomotopyCategory.mk v)

/-- The strict group acting on components is the loop group of the
second fiber at the specified last vertex. -/
@[instance_reducible]
public def degreeOneFiberComponentAction {X Y Z : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    (q : Y ⟶ Z) (z : Z _⦋0⦌) (v : (qFiber q z) _⦋0⦌) :
    MulAction (Aut (HomotopyCategory.mk v))
      (π₀ (pullback p (SSet.yonedaEquiv.symm ((qFiberProjection q z).app _ v)))) :=
  letI := fiberComponentAction p hp ((qFiberProjection q z).app _ v)
  MulAction.compHom _ (loopProjection q z v)

/-- The oriented loop in the second fiber projects to the loop used by
the actual degree-one transport operation on the first fiber. -/
theorem degreeOneFiberComponentAction_hemisphereLoop {X Y Z : SSet.{u}} [Y.KanComplex]
    (p : X ⟶ Y) (hp : leftFibrations p) (q : Y ⟶ Z) [Fibration q] (z : Z _⦋0⦌)
    {v₀ v₁ v₂ : (qFiber q z) _⦋0⦌}
    (e₀ : Edge v₀ v₁) (e₁ : Edge v₀ v₂) (e₂ : Edge v₁ v₂)
    (c : π₀ (pullback p (SSet.yonedaEquiv.symm ((qFiberProjection q z).app _ v₂)))) :
    (degreeOneFiberComponentAction p hp q z v₂).smul (hemisphereLoop e₀ e₁ e₂) c =
      (fiberComponentAction p hp ((qFiberProjection q z).app _ v₂)).smul
        (hemisphereLoop (e₀.map (qFiberProjection q z)) (e₁.map (qFiberProjection q z))
          (e₂.map (qFiberProjection q z))) c := by
  let π := qFiberProjection q z
  have h : loopProjection q z v₂ (hemisphereLoop e₀ e₁ e₂) =
      hemisphereLoop (e₀.map π) (e₁.map π) (e₂.map π) := by
    apply Aut.ext
    apply Iso.ext
    exact hemisphereLoop_map π e₀ e₁ e₂
  change (fiberComponentAction p hp _).smul (loopProjection q z v₂ (hemisphereLoop e₀ e₁ e₂)) c = _
  rw [h]

/-- For the literal strict hemisphere lift the moved component is
obtained by acting with the oriented loop in the second fiber. Both lift
endpoints are the prescribed vertices in the first fiber. -/
theorem exists_degreeOneFiberAction_of_lowerLift
    {X Y Z : SSet.{u}} [Y.KanComplex] (p : X ⟶ Y) (q : Y ⟶ Z)
    (hp : leftFibrations p) [Fibration q]
    (a : Lower.{u} 0 ⟶ X) (b : Sphere.{u} 0 ⟶ Y) (z : Z _⦋0⦌)
    (ha : a ≫ p = lowerSphere 0 ≫ b) (hb : b ≫ q = SSet.const z)
    (t : (Δ[1] : SSet.{u}) ⟶ X) (ht : t ≫ p = upperSphere 0 ≫ b)
    (ht₀ : degreeZeroFirstVertexMap t = degreeZeroEquatorFirst ≫ equatorLower 0 ≫ a) :
    let π := qFiberProjection q z
    ∃ (v₀ v₁ v₂ : (qFiber q z) _⦋0⦌)
      (e₀ : Edge v₀ v₁) (e₁ : Edge v₀ v₂) (e₂ : Edge v₁ v₂),
      SSet.yonedaEquiv.symm (e₀.map π).edge =
        degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorFirst ∧
      SSet.yonedaEquiv.symm (e₁.map π).edge =
        degreeOneLowerLift (lowerSphere 0 ≫ b) degreeZeroEquatorLast ∧
      SSet.yonedaEquiv.symm (e₂.map π).edge = upperSphere 0 ≫ b ∧
      ∃ (fixed moved : (pullback p (SSet.yonedaEquiv.symm (π.app (op ⦋0⦌) v₂))) _⦋0⦌),
        (pullback.fst p _).app (op ⦋0⦌) fixed =
          SSet.yonedaEquiv (degreeZeroEquatorLast ≫ equatorLower 0 ≫ a) ∧
        (pullback.fst p _).app (op ⦋0⦌) moved =
          SSet.yonedaEquiv (degreeZeroLastVertexMap t) ∧
        (degreeOneFiberComponentAction p hp q z v₂).smul (hemisphereLoop e₀ e₁ e₂)
          (π₀.mk fixed) = π₀.mk moved := by
  intro π
  obtain ⟨v₀, v₁, v₂, e₀, e₁, e₂, h₀, h₁, h₂⟩ := exists_degreeOneFiberLoop q b z hb
  obtain ⟨fixed, moved, hfixed, hmoved, haction⟩ :=
    degreeOneRestriction_action p hp a b ha t ht ht₀ (e₀.map π) (e₁.map π) (e₂.map π) h₀ h₁ h₂
  exact ⟨v₀, v₁, v₂, e₀, e₁, e₂, h₀, h₁, h₂, fixed, moved, hfixed, hmoved,
    (degreeOneFiberComponentAction_hemisphereLoop p hp q z e₀ e₁ e₂ (π₀.mk fixed)).trans haction⟩

end
end HigherToposTheory.RelativeHomotopyBoundary
