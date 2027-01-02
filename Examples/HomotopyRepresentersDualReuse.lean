module

import Examples.HomotopyRepresenters

/-!
# Opposite-variance uniqueness with actual nonfaithful full quotient

Use the existing non-discrete Gate and its non-injective natural comparison.
Unlike the earlier constant quotient, the target here retains two distinct
objects (but one morphism between each pair). Also test the covariant negative
case on the same actual Stage category with no isomorphism between 0 and 1.
-/

open CategoryTheory Opposite HigherToposTheory.HomotopyRepresenters
open HomotopyRepresenterExamples

namespace HigherToposTheory.Examples.HomotopyRepresentersDualReuse

inductive PairTag where
  | left
  | right
  deriving DecidableEq

instance : SmallCategory PairTag where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance (x y : PairTag) : Subsingleton (x ⟶ y) := by
  change Subsingleton PUnit
  infer_instance

def q : Gate ⥤ PairTag where
  obj
    | .left => .left
    | .right => .right
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

instance : q.Full where
  map_surjective {x y} _ := ⟨topCost x y, Subsingleton.elim _ _⟩

theorem q_not_faithful : ¬ q.Faithful := by
  intro h
  have e := q.map_injective (X := Gate.left) (Y := Gate.left)
    (a₁ := 𝟙 _) (a₂ := topCost _ _) (Subsingleton.elim _ _)
  exact zero_ne_one (congrArg (fun f : Gate.left ⟶ Gate.left => f.val) e)

theorem moving_distinct_targets :
    q.obj Gate.right ≠ q.obj Gate.left ∧ ¬ q.Faithful ∧
      Nonempty (q.obj Gate.right ≅ q.obj Gate.left) := by
  refine ⟨?_, q_not_faithful, ?_⟩
  · change PairTag.right ≠ PairTag.left
    decide
  · exact colimit_iso_of_common_comparison q
      (fun f g => ⟨fun _ => gateJoined f g, fun _ => Subsingleton.elim _ _⟩)
      Gate.right Gate.left (fun k => gatePost k _) (fun k => gatePost k _) _
      (.rel _ _ ⟨gateCoComparison, fun _ => allGateMapsWeak _⟩) (.refl _)

/-- Objectwise equivalence of the discrete hom spaces cannot supply the missing
covariant naturality, just as in the existing contravariant negative control. -/
theorem no_covariant_natural_weak_zigzag :
    ¬ WeakZigzag (coyoneda.obj (op (⟨0⟩ : Stage)) ⋙ TopCat.discrete)
      (coyoneda.obj (op (⟨1⟩ : Stage)) ⋙ TopCat.discrete) := by
  intro h
  let e (x : Stage) : (𝟭 Stage) ⋙ coyoneda.obj (op x) ≅
      (coyoneda.obj (op x) ⋙ TopCat.discrete) ⋙ components :=
    NatIso.ofComponents (fun i => discreteComponents.app ((coyoneda.obj (op x)).obj i))
      (fun _ => rfl)
  exact noIso (colimit_representers_iso (𝟭 Stage) (e ⟨0⟩) (e ⟨1⟩) h)

end HigherToposTheory.Examples.HomotopyRepresentersDualReuse
