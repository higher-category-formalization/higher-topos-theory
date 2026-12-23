module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarCotensorEvaluation
public import HigherToposTheory.Chapter3.AbsoluteMarkedPushoutProducts
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MorphismProperty MonoidalCategory MonoidalClosed
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem hasLiftingProperty_absoluteMarkedPre
    {A B U V Z T : MarkedSSet.{u}} {i : A ⟶ B} {j : U ⟶ V}
    (hi : MarkedSSet.cofibrations i) (hj : MarkedSSet.cofibrations j)
    (hW : absoluteCartesianEquivalences i ∨ absoluteCartesianEquivalences j)
    (t : IsTerminal T) (hZ : (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp (t.from Z)) :
    HasLiftingProperty j ((pre i).app Z) := by
  let s : (curriedTensor MarkedSSet).PushoutObjObj i j := PushoutObjObj.ofHasPushout _ _ _
  have h := absoluteCartesian_pushoutProduct s hi hj
  apply (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff (f := i) (g := j) t).1
  exact hZ _ ⟨h.2 hW, h.1⟩

variable {D : SmallSimplicialCategory.{u}}

local notation "C" => MarkedSimplicialPresheafDiagram D

private theorem hasLiftingProperty_componentMarkedCotensorParameter
    [HasTerminal C] {A B U V : MarkedSSet.{u}} (i : A ⟶ B) (j : U ⟶ V)
    (hi : MarkedSSet.cofibrations i) (hj : MarkedSSet.cofibrations j)
    (hW : absoluteCartesianEquivalences i ∨ absoluteCartesianEquivalences j)
    (Z : C) (hZ : projectiveFibrations D (terminal.from Z)) (x : D) :
    HasLiftingProperty j ((evaluate x).map ((markedScalarCotensorParameter i).app Z)) := by
  let E := evaluate x
  let : E.IsRightAdjoint := (freeMarkedEvaluationAdjunction x).isRightAdjoint
  let t := IsTerminal.isTerminalObj E _ (terminalIsTerminal : IsTerminal (⊤_ (MarkedSimplicialPresheafDiagram D)))
  have hEq : E.map (terminal.from Z) = t.from (E.obj Z) := t.hom_ext _ _
  have hZ' : (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp (t.from (E.obj Z)) :=
    hEq ▸ hZ x
  let α := (markedScalarCotensorEvaluationIso A x).app Z
  let β := (markedScalarCotensorEvaluationIso B x).app Z
  let ρ := (markedScalarCotensorParameter i).app Z
  let p := (pre i).app (E.obj Z)
  let e : Arrow.mk (E.map ρ) ≅ Arrow.mk p :=
    Arrow.isoMk β α (markedScalarCotensorEvaluationIso_parameter i x Z).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_right j e).2
    (hasLiftingProperty_absoluteMarkedPre hi hj hW t hZ')

/-- A marked cofibration of parameters gives an actual projective
fibration of cotensors of a projectively fibrant marked diagram. -/
theorem projectiveFibrations_markedScalarCotensorParameter
    [HasTerminal C] {A B : MarkedSSet.{u}} (i : A ⟶ B) (hi : MarkedSSet.cofibrations i)
    (Z : C) (hZ : projectiveFibrations D (terminal.from Z)) :
    projectiveFibrations D ((markedScalarCotensorParameter i).app Z) := by
  intro x U V j hj
  exact hasLiftingProperty_componentMarkedCotensorParameter i j hi hj.2 (.inr hj.1) Z hZ x

/-- An absolute trivial marked cofibration of parameters gives an actual
projective trivial fibration of cotensors of a projectively fibrant diagram. -/
theorem projectiveTrivialFibrations_markedScalarCotensorParameter
    [HasTerminal C] {A B : MarkedSSet.{u}} (i : A ⟶ B)
    (hi : MarkedSSet.cofibrations i) (hW : absoluteCartesianEquivalences i)
    (Z : C) (hZ : projectiveFibrations D (terminal.from Z)) :
    projectiveTrivialFibrations D ((markedScalarCotensorParameter i).app Z) := by
  intro x U V j hj
  exact hasLiftingProperty_componentMarkedCotensorParameter i j hi hj (.inl hW) Z hZ x

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
