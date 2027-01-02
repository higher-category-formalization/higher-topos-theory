module

import HigherToposTheory.Chapter1.TopologicalMonoidComponents
import Mathlib.Algebra.Group.End
import Mathlib.Topology.Algebra.Monoid

/-! A concrete receiver: a genuinely noncommutative discrete endomorphism
monoid distinguishes the left/right translation formulas, units from
nonunits, and the induced map on the actual path-component quotient.
Existing mixed connected/discrete tests remain unchanged. -/

namespace HigherToposTheory.TopologicalMonoidComponents

private abbrev EndBool := Function.End Bool
local instance : TopologicalSpace EndBool := ⊥
local instance : DiscreteTopology EndBool := ⟨rfl⟩

private def flip : EndBool := Bool.not
private def constantFalse : EndBool := fun _ => false

private theorem flip_sq : flip * flip = (1 : EndBool) := by
  funext b
  cases b <;> rfl

private theorem flip_unit_component : IsUnit (cls flip) :=
  (isUnit_cls_iff_paths flip).mpr
    ⟨flip, by simpa only [flip_sq] using (Joined.refl (1 : EndBool)),
      by simpa only [flip_sq] using (Joined.refl (1 : EndBool))⟩

private theorem constantFalse_nonunit_component : ¬ IsUnit (cls constantFalse) := by
  intro h
  obtain ⟨b, ⟨p⟩, _⟩ := (isUnit_cls_iff_paths constantFalse).mp h
  have h' := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
  have he : constantFalse * b = (1 : EndBool) := by simpa using h'
  have hf : false = true := congrFun he true
  exact Bool.false_ne_true hf

-- In a noncommutative monoid the actual translations differ on a moving point.
example : (ContinuousMap.mulLeft constantFalse) flip ≠
    (ContinuousMap.mulRight constantFalse) flip := by
  intro h
  have hf : false = true := congrFun h false
  exact Bool.false_ne_true hf

example : IsWeakHomotopyEquivalence (ContinuousMap.mulLeft flip) :=
  (left_weak_iff_isUnit flip).mpr flip_unit_component

example : IsWeakHomotopyEquivalence (ContinuousMap.mulRight flip) :=
  (right_weak_iff_isUnit flip).mpr flip_unit_component

example : ¬ IsWeakHomotopyEquivalence (ContinuousMap.mulLeft constantFalse) :=
  fun h => constantFalse_nonunit_component ((left_weak_iff_isUnit constantFalse).mp h)

example : ¬ IsWeakHomotopyEquivalence (ContinuousMap.mulRight constantFalse) :=
  fun h => constantFalse_nonunit_component ((right_weak_iff_isUnit constantFalse).mp h)

private def flipPairPath : Path (flip * flip) 1 := by
  rw [flip_sq]

example :
    zerothHomotopyMap ((ContinuousMap.mulLeft flip).comp (ContinuousMap.mulLeft flip)) =
      zerothHomotopyMap (ContinuousMap.id EndBool) :=
  piZero_eq_of_homotopic ⟨leftHol (a := flip) (b := flip) flipPairPath⟩

end HigherToposTheory.TopologicalMonoidComponents
