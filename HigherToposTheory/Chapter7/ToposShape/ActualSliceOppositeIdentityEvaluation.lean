module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
import all HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Identity evaluations in the original and opposite classifier charts

Exact postcomposition of the original strict factor preserves its
literal identity. Opposite postcomposition preserves the same identity,
so both evaluations supply categorical equivalences at this point.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem classifierCoefficientOppositePostcomp_identity (D : SmallQuasicategory.{v}) :
    let w := categoricalClassifierVertex D
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    (classifierCoefficientOppositePostcomp D).app (op ⦋0⦌) (overcategoryVertex (Edge.id w)) =
      overcategoryVertex (Edge.id w') := by
  intro w w'
  let Cat := catInfinity.{v}.op
  let d : (Δ[0] : SSet.{v + 1}) ⟶ Cat := SSet.const w
  let q := classifierOppositeMap.{v}
  have h := classifierOppositeMap_coeffPoint D
  have hw : q.app (op ⦋0⦌) w = w' := by
    have h' := congrArg SSet.yonedaEquiv h
    change SSet.yonedaEquiv (d ≫ q) = SSet.yonedaEquiv (SSet.const w') at h'
    rwa [show d = SSet.const w from rfl, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_const] at h'
  have go {y : Cat _⦋0⦌} (hy : q.app (op ⦋0⦌) w = y) (e : d ≫ q = SSet.const y) :
      ((simplicialOvercategoryPostcomp d q ≫ eqToHom (congrArg simplicialOvercategory e)).app
        (op ⦋0⦌)) (overcategoryVertex (Edge.id w)) = overcategoryVertex (Edge.id y) := by
    subst y
    have he : e = SSet.const_comp w q := Subsingleton.elim _ _
    rw [he, ← pointSliceMap_eq q w, pointSliceMap_overcategoryVertex, Edge.map_id]
  exact go hw h

set_option backward.isDefEq.respectTransparency false in
/-- The literal identity stays the literal identity under opposite
postcomposition of represented coefficients. -/
theorem classifierCoefficientOppositeMap_identity
    {B : SSet.{v + 1}} (χ : B ⟶ catInfinity.{v}.op) (D : SmallQuasicategory.{v})
    (x : (classifierCoefficientOver χ D).left _⦋0⦌) :
    let w := categoricalClassifierVertex D
    let w' := categoricalClassifierVertex (oppositeCoefficient D)
    let p := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{v + 1}) ⟶ catInfinity.{v}.op)
    let p' := simplicialOvercategoryProjection (SSet.const w' : (Δ[0] : SSet.{v + 1}) ⟶ catInfinity.{v}.op)
    let m := classifierCoefficientOppositeMap χ D
    let q := classifierOppositeMap.{v}
    (pullback.fst p χ).app (op ⦋0⦌) x = overcategoryVertex (Edge.id w) →
      (pullback.fst p' (χ ≫ q)).app (op ⦋0⦌) (m.left.app (op ⦋0⦌) x) =
        overcategoryVertex (Edge.id w') := by
  intro w w' p p' m q hx
  have hMap : m.left ≫ pullback.fst p' (χ ≫ q) =
      pullback.fst p χ ≫ classifierCoefficientOppositePostcomp D := pullback.lift_fst _ _ _
  have hy := congrArg (fun h : (classifierCoefficientOver χ D).left ⟶
      simplicialOvercategory (SSet.const w' : Δ[0] ⟶ catInfinity.{v}.op) ↦ h.app (op ⦋0⦌) x) hMap
  change (pullback.fst p' (χ ≫ q)).app (op ⦋0⦌) (m.left.app (op ⦋0⦌) x) =
    (classifierCoefficientOppositePostcomp D).app (op ⦋0⦌) ((pullback.fst p χ).app (op ⦋0⦌) x) at hy
  rw [hy, hx]
  exact classifierCoefficientOppositePostcomp_identity D

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem actualSliceStrictIdentity_mapped_from_join_and_lift
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let B := sliceClassifierSpaces.{u}
    let A := (Δ[0] : SSet.{u + 1})
    let k : B _⦋0⦌ := ULift.up K
    let d : A ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C := pullback.fst _ _
    let v : (simplicialOvercategory (SSet.const k : (Δ[0] : SSet.{u + 2}) ⟶ B)) _⦋0⦌ :=
      overcategoryVertex (Edge.id k)
    let q := overcategoryToFixedTargetArrowFiber d
    let x : P _⦋0⦌ := q.app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
    (SSet.const x : A ⟶ P) ≫ i = SSet.const K ≫ curry (snd (Δ[1] : SSet.{u + 1}) C) ∧
      (actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) v = (ULift.up x : (U.obj P) _⦋0⦌) := by
  intro C U B A k d P i v q x
  obtain ⟨z, _, hz, _, _, _⟩ := exists_actualSliceIdentityContraction K
  have hx : x = z := overcategoryToFixedTargetArrowFiber_identity K z hz
  refine ⟨?_, ?_⟩
  · rw [hx, hz]
  · rw [hx]
    exact actualSliceStrictSourceComparison_identity K z hz

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A strict factor of actual postcomposition with the stated exact
identity value evaluates at the raw represented identity. -/
theorem actualSliceClassifierFactor_rawIdentity
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C := pullback.fst _ _
    let a := arrowEndpoint C 0
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let k₀ : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let v : (simplicialOvercategory k₀) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let q := actualSliceStrictSourceComparison K
    let f := actualSliceClassifierSliceMap ψ K
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let w := categoricalClassifierVertex D
    let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let S := Over.mk (U.map (i ≫ a))
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (k₀ ≫ b)))
    ∀ m : S ⟶ Q,
      m.left.app (op ⦋0⦌) (q.left.app (op ⦋0⦌) v) = f.left.app (op ⦋0⦌) v →
      let r := m ≫ actualSliceClassifierForgetToRawCoefficient ψ K
      let x := (overcategoryToFixedTargetArrowFiber d).app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
      let z := r.left.app (op ⦋0⦌) (ULift.up x)
      (pullback.fst π χ).app (op ⦋0⦌) z = overcategoryVertex (Edge.id w) := by
  intro C B U d P i a b k k₀ v q f χ D w π S Q m hm r x z
  have hx : q.left.app (op ⦋0⦌) v = ULift.up x :=
    (actualSliceStrictIdentity_mapped_from_join_and_lift K).2
  have h : m.left.app (op ⦋0⦌) (ULift.up x) = f.left.app (op ⦋0⦌) v :=
    (congrArg (m.left.app (op ⦋0⦌)) hx.symm).trans hm
  let ρ := actualSliceClassifierForgetToRawCoefficient ψ K
  have hz : z = (f ≫ ρ).left.app (op ⦋0⦌) v := by
    change ρ.left.app (op ⦋0⦌) (m.left.app (op ⦋0⦌) (ULift.up x)) =
      ρ.left.app (op ⦋0⦌) (f.left.app (op ⦋0⦌) v)
    exact congrArg (ρ.left.app (op ⦋0⦌)) h
  rw [hz]
  exact actualSliceClassifierSliceMap_comp_forget_identity_fst ψ K

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_classifierCoefficientComparisonOver_oppositeIdentity
    {B : SSet.{v + 1}} (χ : B ⟶ catInfinity.{v}.op) (D : SmallQuasicategory.{v})
    (x : (classifierCoefficientOver χ D).left _⦋0⦌) :
    let w := categoricalClassifierVertex D
    let p := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{v + 1}) ⟶ catInfinity.{v}.op)
    let χ' := χ ≫ classifierOppositeMap
    let D' := oppositeCoefficient D
    let m := classifierCoefficientOppositeMap χ D
    (pullback.fst p χ).app (op ⦋0⦌) x = overcategoryVertex (Edge.id w) →
      categoricalEquivalences (coefficientVertexFunctor (cartesianClassifierPullback_rlp χ')
        ((m ≫ classifierCoefficientComparisonOver χ' D').left.app (op ⦋0⦌) x)) := by
  intro w p χ' D' m h
  exact categoricalEquivalences_classifierCoefficientComparisonOver_of_identity χ' D'
    (m.left.app (op ⦋0⦌) x) (classifierCoefficientOppositeMap_identity χ D x h)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the same exact actual classifier factor in the original
and opposite marked categorical charts at its literal identity. -/
theorem categoricalEquivalences_actualSliceClassifierFactor_identity_evaluations
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C := pullback.fst _ _
    let a := arrowEndpoint C 0
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let k₀ : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let v : (simplicialOvercategory k₀) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let q := actualSliceStrictSourceComparison K
    let f := actualSliceClassifierSliceMap ψ K
    let χ := actualSliceRawClassifierDiagram ψ
    let D := actualSliceRawClassifierCoefficient ψ K
    let χ' := χ ≫ classifierOppositeMap
    let D' := oppositeCoefficient D
    let S := Over.mk (U.map (i ≫ a))
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (k₀ ≫ b)))
    ∀ m : S ⟶ Q,
      m.left.app (op ⦋0⦌) (q.left.app (op ⦋0⦌) v) = f.left.app (op ⦋0⦌) v →
      let r := m ≫ actualSliceClassifierForgetToRawCoefficient ψ K
      let x := (overcategoryToFixedTargetArrowFiber d).app (op ⦋0⦌) (overcategoryVertex (Edge.id K))
      let z := r.left.app (op ⦋0⦌) (ULift.up x)
      let F := coefficientVertexFunctor (cartesianClassifierPullback_rlp χ)
        ((classifierCoefficientComparisonOver χ D).left.app (op ⦋0⦌) z)
      let F' := coefficientVertexFunctor (cartesianClassifierPullback_rlp χ')
        ((classifierCoefficientOppositeMap χ D ≫ classifierCoefficientComparisonOver χ' D').left.app
          (op ⦋0⦌) z)
      categoricalEquivalences F ∧ categoricalEquivalences F' := by
  intro C B U d P i a b k k₀ v q f χ D χ' D' S Q m hm r x z F F'
  have hz := actualSliceClassifierFactor_rawIdentity ψ K m hm
  exact ⟨categoricalEquivalences_classifierCoefficientComparisonOver_of_identity χ D z hz,
    categoricalEquivalences_classifierCoefficientComparisonOver_oppositeIdentity χ D z hz⟩

end
end HigherToposTheory.ToposShape
