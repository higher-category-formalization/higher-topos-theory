module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
public import HigherToposTheory.Chapter7.HypercoverFixedColimitMate
public import HigherToposTheory.Chapter7.HypercoverZeroTensor
public import HigherToposTheory.Chapter7.SpaceColimitComponents
import all HigherToposTheory.Chapter7.SpaceColimitComponents
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter5.FilteredSpaceColimits

/-! The actual source cone on components, with its fixed apex and radial legs. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverDisplayedColimit CoherentHypercoverIndex HypercoverIndex
open HypercoverZeroTensor (originalCoefficient)
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 275000

noncomputable section

variable {D : SSet.{u + 1}} [D.Quasicategory]

/-- A colimiting component cocone with a specified space as its apex. -/
public structure ComponentsAt (F : D ⟶ spaces.{u}) (x : spaces.{u} _⦋0⦌) where
  legs : mapHomotopyCategory F ⋙ spacesπ₀ ⟶
    (Functor.const D.HomotopyCategory).obj (spacesπ₀.obj (HomotopyCategory.mk x))
  isColimit : IsColimit (⟨_, legs⟩ : Cocone (mapHomotopyCategory F ⋙ spacesπ₀))

@[expose] public def ComponentsAt.toCocone {F : D ⟶ spaces.{u}} {x : spaces.{u} _⦋0⦌}
    (c : ComponentsAt F x) : Cocone (mapHomotopyCategory F ⋙ spacesπ₀) :=
  ⟨_, c.legs⟩

private def componentsAtOfCone (q : simplicialRightCone D ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    {F : D ⟶ spaces.{u}} (hF : colimitConeDiagram q = F)
    {x : spaces.{u} _⦋0⦌} (hx : colimitConeApex q = x) : ComponentsAt F x := by
  subst F x
  exact ⟨(spaceComponentsCocone (K := D) q).ι, isColimit_spaceComponentsCocone (K := D) hq⟩

private theorem componentsAtOfCone_leg (q : simplicialRightCone D ⟶ spaces.{u}) (hq : IsColimitDiagram q)
    {F : D ⟶ spaces.{u}} (hF : colimitConeDiagram q = F)
    {x : spaces.{u} _⦋0⦌} (hx : colimitConeApex q = x) (j : D _⦋0⦌) :
    (componentsAtOfCone q hq hF hx).legs.app (HomotopyCategory.mk j) =
      spacesπ₀.map (homMk ((colimitConeLeg q j).ofEq
        (congrArg (fun f : D ⟶ spaces.{u} => f.app (op ⦋0⦌) j) hF) hx)) := by
  subst F x
  change spacesπ₀.map (homMk (colimitConeLeg q j)) =
    spacesπ₀.map (homMk ((colimitConeLeg q j).ofEq rfl rfl))
  exact congrArg (fun e => spacesπ₀.map (homMk e)) (Edge.ext rfl)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

public abbrev liftedComparisonIndex (J : GrothendieckTopology C) (X : C) :=
  largeComparisonIndex J X

public abbrev liftedMappingSpaces (P : Cᵒᵖ ⥤ SSet.{u}) :
    liftedComparisonIndex J X ⟶ spaces.{u + 1} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (mappingSpaces (A := ObjectClass.split J X) P) ≫
    spacesValueUniverseLift.{u}

public instance liftedComparisonIndex_quasicategory : (liftedComparisonIndex J X).Quasicategory := by
  exact (quasicategory_ulift_iff _).2 quasicategory_op

private abbrev sourceCone (K : KanCat.{u}) :=
  spaceColimitCone (largeComparisonIndex J X) ≫
    evalAtVertex (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K)) spaces.{u + 1}

/-- The fixed apex of the actual lifted Hoyois comparison. -/
@[expose] public def originalComparisonSource (K : KanCat.{u}) : spaces.{u + 1} _⦋0⦌ :=
  (spaceColimitFunctor (largeComparisonIndex J X)).app (op ⦋0⦌)
    (coconeDiagramVertex (largeStrictDiagram (J := J) (X := X) K))

/-- The component cocone of the displayed Kan colimit of the original coefficient. -/
public def fullSourceComponents (K : KanCat.{u}) :
    ComponentsAt (liftedMappingSpaces (J := J) (X := X) (originalCoefficient K.obj))
      (originalComparisonSource (J := J) (X := X) K) :=
  let h := spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)
  componentsAtOfCone (sourceCone K) h.2.1 h.1 h.2.2.symm

/-- The specified literal stage in the lifted completed index. -/
public def originalLiftedStage (a : Index (ObjectClass.split J X)) : (liftedComparisonIndex J X) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm ((simplicialNerveVertexEquiv (KanIndex (ObjectClass.split J X))).symm (complete a)))

/-- The join leg at the specified original stage, expressed at the fixed source apex. -/
public def originalComponentLeg (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) :
    Edge ((liftedMappingSpaces (J := J) (X := X) (originalCoefficient K.obj)).app (op ⦋0⦌)
      (originalLiftedStage a)) (originalComparisonSource (J := J) (X := X) K) :=
  let h := spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)
  (colimitConeLeg (sourceCone K) (originalLiftedStage a)).ofEq
    (congrArg (fun f : liftedComparisonIndex J X ⟶ spaces.{u + 1} =>
      f.app (op ⦋0⦌) (originalLiftedStage a)) h.1) h.2.2.symm

public theorem fullSourceComponents_leg (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) :
    (fullSourceComponents (J := J) (X := X) K).legs.app (HomotopyCategory.mk (originalLiftedStage a)) =
      spacesπ₀.map (homMk (originalComponentLeg K a)) :=
  componentsAtOfCone_leg (D := liftedComparisonIndex J X) (sourceCone K) _ _ _ (originalLiftedStage a)

/-- Both source leg presentations use the same radial simplex of the chosen colimit. -/
public theorem originalComponentLeg_eq_spaceColimitLeg (K : KanCat.{u}) (a : Index (ObjectClass.split J X)) :
    originalComponentLeg K a = spaceColimitLeg (largeStrictDiagram K) (originalLiftedStage a) := by
  apply Edge.ext
  rfl

private theorem originalLiftedStage_eq (a : Index (ObjectClass.split J X)) :
    originalLiftedStage a = ULift.up (refinementStage a) := by
  change ULift.up _ = ULift.up _
  apply congrArg ULift.up
  let E := simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))
  apply (E.app (op ⦋0⦌)).toEquiv.injective
  change E.hom.app _ (originalLiftedStage a).down = E.hom.app _ (refinementStage a)
  rw [show E.hom.app (op ⦋0⦌) (refinementStage a) =
    (simplicialNerveVertexEquiv ((KanIndex (ObjectClass.split J X))ᵒᵖ)).symm (op (complete a)) from
      Iso.inv_hom_id_app_apply _ _ _]
  apply (simplicialNerveVertexEquiv ((KanIndex (ObjectClass.split J X))ᵒᵖ)).injective
  rw [Equiv.apply_symm_apply]
  rfl

public theorem liftedLiteralComponentStageFunctor_obj (a : Index (ObjectClass.split J X)) :
    liftedLiteralComponentStageFunctor.obj (op (of.{u} a)) =
      HomotopyCategory.mk (originalLiftedStage a) :=
  congrArg HomotopyCategory.mk (originalLiftedStage_eq a).symm

end

end HigherToposTheory.HoyoisDegreeZero
