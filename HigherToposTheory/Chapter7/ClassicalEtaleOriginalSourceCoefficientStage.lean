module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedConeHomotopy
import all HigherToposTheory.Chapter7.ClassicalEtaleRaisedCoefficientEdge

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointNaturality
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap

/-! The strict coefficient cylinder at an actual original source stage. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (lift)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverInitiality HypercoverIndex CoherentHypercoverIndex
  HoyoisDegreeZero HoyoisLocalizedComparison HoyoisTestSpaceNaturality
  SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev originalCoefficientHomotopy {P Q : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q) :
    SSet.Homotopy (mappingSpaces (A := ObjectClass.split J X) P) (mappingSpaces Q) :=
  simplicialHomotopyOfCylinder (coherentCoefficient f) (coherentCoefficient_source f)
    (coherentCoefficient_target f)

private theorem originalCoefficientHomotopy_vertical {P Q : Cᵒᵖ ⥤ SSet.{u}}
    (f : P ⟶ Q) (a : Index (ObjectClass.split J X)) :
    spacesValueUniverseLift.{u}.app (op ⦋1⦌)
        (ULift.up (homEdge (originalCoefficientHomotopy f) (stageVertex a)).edge) =
      (liftedCoherentEdge (liftedVertical (coefficientTransformation f) (op (complete a)))).edge := by
  have he := congrArg SSet.yonedaEquiv (homEdge_yoneda (originalCoefficientHomotopy f) (stageVertex a))
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  change spacesValueUniverseLift.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv
    (lift (SSet.const (stageVertex a)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ coherentCoefficient f))) = _
  rw [coherentCoefficient, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  erw [oppositeChart_stage a]
  exact liftedVertical_edge _ _

/-- The lifted coefficient edge at the specified original completed hypercover stage. -/
public def strictStageCoefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : Index (ObjectClass.split J X)) :
    Edge ((largeStrictDiagram Y).app (op ⦋0⦌) (originalLiftedStage a))
      ((largeStrictDiagram Z).app (op ⦋0⦌) (originalLiftedStage a)) :=
  homEdge (liftMappingHomotopy (originalCoefficientHomotopy (constantCoefficientDiagram C f)))
    (originalLiftedStage a)

private theorem strictStageCoefficient_raw {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : Index (ObjectClass.split J X)) :
    rawToStage (largeStrictDiagram_stage Y a) ≫ (spacesHom (strictStageCoefficient f a)).hom =
      (SSet.uliftFunctor.{u + 1, u}).map
        (simplicialPresheafMappingPostcomp a.obj.left (constantCoefficientDiagram C f)) ≫
          rawToStage (largeStrictDiagram_stage Z a) := by
  apply rawToStage_edge
  · erw [liftedVertical_point (coefficientTransformation (constantCoefficientDiagram C f))
        (op (complete a)), coefficientTransformation_app]
    rfl
  · let H := originalCoefficientHomotopy (J := J) (X := X) (constantCoefficientDiagram C f)
    change (homEdge (liftMappingHomotopy H) (ULift.up (stageVertex a))).edge = _
    rw [liftMappingHomotopy_component_edge H (stageVertex a)]
    exact originalCoefficientHomotopy_vertical (constantCoefficientDiagram C f) a

end

end HigherToposTheory.HoyoisEquivalenceRecognition
