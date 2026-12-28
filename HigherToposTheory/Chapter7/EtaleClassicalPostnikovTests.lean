module

public import HigherToposTheory.Chapter7.EtaleClassicalRepresentedTests
public import HigherToposTheory.Chapter7.SmallEtaleHypercompleteShape
import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedZeroTensorSource
import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.CompletedComponentIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.BoundedSourceApexComponents
import Mathlib.CategoryTheory.Filtered.Final

/-! The original augmentation legs and the ordinary colimit of étale Postnikov tests. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial HigherToposTheory.HypercoverExInfinity
open SSet.HomotopyCategory (homMk)

namespace HigherToposTheory.SmallEtaleLimitSite

open EtaleSchemeComponents HypercoverInitiality HypercoverIndex HypercoverZeroTensor
  CoherentHypercoverIndex HoyoisDegreeZero HoyoisTestSpaceNaturality HoyoisEquivalenceRecognition
  HoyoisLocalizedComparison ToposShape

universe u v

variable (X : Scheme.{u})

set_option backward.isDefEq.respectTransparency false

/-- The actual connected affine stages form an ordinary final subcategory after reversing
the strict refinement classes. -/
theorem connectedEtaleRefinements_final [IsLocallyNoetherian X] :
    ((connectedRefinementStages X).ι.op).Final := by
  let H := ObjectClass.split (topology X) (⊤_ (Site X))
  let : CategoryTheory.IsFiltered (comparisonIndex (topology X) (⊤_ (Site X))).HomotopyCategory :=
    isFiltered_homotopyCategory_of_filtered (ambient_op_filtered H)
  let : CategoryTheory.IsFiltered (ComponentCategory.{u} (SplitEtaleIndex X))ᵒᵖ :=
    CategoryTheory.IsFiltered.of_equivalence completedOrdinaryIndexEquivalence
  apply Functor.final_of_exists_of_isFiltered_of_fullyFaithful
  intro a
  obtain ⟨b, r, hb, _⟩ := exists_connectedAffine_refinement X
    (show SplitEtaleIndex X from a.unop)
  let w : ConnectedAffineSplitEtaleIndex X := ⟨b, hb⟩
  exact ⟨op ((strictToRefinementClass X).obj w), ⟨(VerdierClasses.componentMap r).op⟩⟩

instance hasColimit_connectedEtaleZeroTests [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    HasColimit (connectedEtaleZeroTests X Y) := by
  let := connectedEtaleRefinements_final X
  unfold connectedEtaleZeroTests
  infer_instance

instance hasColimit_connectedEtaleRepresentedTests [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    HasColimit (connectedEtaleRepresentedTests X Y) :=
  hasColimit_of_iso (connectedEtaleRepresentedTestsIso X Y).symm

/-- The exact ordinary colimit of represented tests on the actual connected affine stages
is the original split zero-tensor colimit. -/
def connectedEtaleClassicalColimitIso [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    colimit (connectedEtaleRepresentedTests X Y) ≅
      OriginalZeroSource (ObjectClass.split (topology X) (⊤_ (Site X))) Y.obj :=
  let := connectedEtaleRefinements_final X
  HasColimit.isoOfNatIso (connectedEtaleRepresentedTestsIso X Y).symm ≪≫
    Functor.Final.colimitIso (connectedRefinementStages X).ι.op
      (zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X))) (originalCoefficient Y.obj))

/-- The augmentation into the ordinary colimit is the original zero-tensor leg,
transported through the component class of that same stage. -/
theorem connectedEtaleClassicalColimitIso_leg [IsLocallyNoetherian X] (Y : KanCat.{u})
    (a : ((connectedRefinementStages X).FullSubcategory)ᵒᵖ) :
    (connectedEtaleRepresentedTestsIso X Y).hom.app a ≫
      colimit.ι (connectedEtaleRepresentedTests X Y) a ≫ (connectedEtaleClassicalColimitIso X Y).hom =
      colimit.ι (zeroDiagram (ObjectClass.split (topology X) (⊤_ (Site X))) (originalCoefficient Y.obj))
        ((connectedRefinementStages X).ι.op.obj a) := by
  let := connectedEtaleRefinements_final X
  let α := connectedEtaleRepresentedTestsIso X Y
  change α.hom.app a ≫ colimit.ι _ a ≫ colimMap α.inv ≫
    (Functor.Final.colimitIso ((connectedRefinementStages X).ι.op) _).hom = _
  have hα : α.hom.app a ≫ α.inv.app a = 𝟙 _ := (α.app a).hom_inv_id
  rw [ι_colimMap_assoc, ← Category.assoc, hα, Category.id_comp]
  exact Functor.Final.ι_colimitIso_hom ((connectedRefinementStages X).ι.op) _ a

/-- The vertex obtained by evaluating the literal apex of the anchored Postnikov cone. -/
def boundedPostnikovTestValue (y : (finitelyTruncatedObjects spaces.{u}).toSSet _⦋0⦌) :
    spaces.{u} _⦋0⦌ :=
  let P := boundedShapeProtruncation X
  (functionSpaceVertexEquiv _ _).symm
    (opObjEquiv (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex P.index))) |>.app (op ⦋0⦌) y

set_option maxHeartbeats 950000 in
/-- At every finitely truncated test the chosen apex uses the original bounded mapping functor. -/
theorem boundedPostnikovTestValue_eq (y : (finitelyTruncatedObjects spaces.{u}).toSSet _⦋0⦌) :
    boundedPostnikovTestValue X y =
      (boundedMappingFunctor (topology X) (⊤_ (Site X))).app (op ⦋0⦌) y.val := by
  let P := boundedShapeProtruncation X
  let J := (finitelyTruncatedObjects spaces.{u}).toSSet
  let atTest (v : ((ihom J).obj spaces.{u}).op _⦋0⦌) :=
    ((functionSpaceVertexEquiv J spaces.{u}).symm (opObjEquiv v)).app (op ⦋0⦌) y
  refine (congrArg atTest P.cone_apex).trans ?_
  let i : J ⟶ spaces.{u} := (finitelyTruncatedObjects spaces.{u}).ι
  let F := boundedMappingFunctor (topology X) (⊤_ (Site X))
  let w := (opObjEquiv (boundedProVertex (topology X) (⊤_ (Site X)))).val
  let c := ((MonoidalClosed.pre i).app spaces.{u}).app (op ⦋0⦌)
  let ev (z : ((ihom J).obj spaces.{u}) _⦋0⦌) :=
    ((functionSpaceVertexEquiv J spaces.{u}).symm z).app (op ⦋0⦌) y
  have hw : w = functionSpaceVertexEquiv _ _ F := by
    unfold F boundedMappingFunctor
    exact (boundedProVertex_functor (topology X) (⊤_ (Site X))).trans
      ((functionSpaceVertexEquiv _ _).apply_symm_apply _).symm
  have he := (congrArg c hw).trans (functionSpaceVertexEquiv_pre i F)
  calc
    _ = ev (c w) := rfl
    _ = ev (functionSpaceVertexEquiv _ _ (i ≫ F)) := congrArg ev he
    _ = _ := by
      unfold ev
      rw [Equiv.symm_apply_apply]
      rfl

private abbrev testVertex (Y : KanCat.{u}) (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) :
    (finitelyTruncatedObjects spaces.{u}).toSSet _⦋0⦌ :=
  ⟨spaces.ofKan Y, (mem_fullSubcategory_obj_zero _ _).2 h⟩

/-- The homotopy classes of the actual Postnikov apex evaluated at the finitely
truncated Kan coefficient. The lift is the universe of the displayed Hoyois cone. -/
def boundedPostnikovWeakTest (Y : KanCat.{u}) (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) :=
  ULift.{u + 1} (spacesπ₀.obj (HomotopyCategory.mk (boundedPostnikovTestValue X (testVertex Y h))))

private def postnikovTestLift (Y : KanCat.{u}) (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) :
    boundedPostnikovWeakTest X Y h ≅ spacesπ₀.obj (HomotopyCategory.mk
      (colimitConeApex (liftedOriginalEvaluationCone (topology X) (⊤_ (Site X)) Y))) := by
  let q := originalEvaluationCone (topology X) (⊤_ (Site X)) Y
  let x := colimitConeApex q
  have hx : boundedPostnikovTestValue X (testVertex Y h) = x :=
    (boundedPostnikovTestValue_eq X _).trans (boundedMappingCone_eval_apex _ _ _).symm
  exact eqToIso (congrArg (fun v ↦ ULift.{u + 1} (spacesπ₀.obj (HomotopyCategory.mk v))) hx) ≪≫
    spacesComponentsLiftIso.app (HomotopyCategory.mk x) ≪≫
    eqToIso (congrArg (fun v ↦ spacesπ₀.obj (HomotopyCategory.mk v)) (liftedEvaluationApex q))

/-- The original bounded source-cone comparison identifies the Postnikov test with
the component set of the displayed Hoyois source, using its specified apex edge. -/
def postnikovTestSourceIso (Y : KanCat.{u}) (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) :
    boundedPostnikovWeakTest X Y h ≅ spacesπ₀.obj
      (HomotopyCategory.mk (originalComparisonSource (J := topology X) (X := ⊤_ (Site X)) Y)) :=
  let e := exists_boundedSourceComparison (J := topology X) (X := ⊤_ (Site X)) Y
  let f := exists_boundedSourceCone_legComparison Y e.choose e.choose_spec
  let : IsIso (homMk f.choose) := f.choose_spec.1
  postnikovTestLift X Y h ≪≫ spacesπ₀.mapIso (asIso (homMk f.choose)) ≪≫
    eqToIso (congrArg (fun v ↦ spacesπ₀.obj (HomotopyCategory.mk v)) (boundedSourceCone_apex Y))

/-- The comparison of the connected affine ordinary colimit with the actual bounded
Postnikov test is the composite of the original augmentation comparisons. -/
def connectedEtaleColimitIsoPostnikov [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) :
    ULift.{u + 1} (colimit (connectedEtaleRepresentedTests X Y)) ≅ boundedPostnikovWeakTest X Y h :=
  CategoryTheory.uliftFunctor.mapIso (connectedEtaleClassicalColimitIso X Y) ≪≫
    liftedZeroTensorSourceIso Y ≪≫ (postnikovTestSourceIso X Y h).symm

/-- On every original chart, the represented augmentation to the Postnikov test
reads back to the original radial leg of the displayed zero-tensor cocone. -/
theorem connectedEtaleColimitIsoPostnikov_leg [IsLocallyNoetherian X] (Y : KanCat.{u})
    (h : ∃ n : ℤ, IsTruncatedObject n (spaces.ofKan Y)) (a : ConnectedAffineSplitEtaleIndex X)
    (c : (connectedEtaleZeroTests X Y).obj (op ((strictToRefinementClass X).obj a))) :
    (postnikovTestSourceIso X Y h).hom
      ((connectedEtaleColimitIsoPostnikov X Y h).hom (ULift.up
        (colimit.ι (connectedEtaleRepresentedTests X Y) (op ((strictToRefinementClass X).obj a))
          ((connectedEtaleRepresentedTestsIso X Y).hom.app (op ((strictToRefinementClass X).obj a)) c)))) =
      (fullSourceComponents (J := topology X) (X := ⊤_ (Site X)) Y).legs.app
        (liftedLiteralComponentStageFunctor.obj
          ((connectedRefinementStages X).ι.op.obj (op ((strictToRefinementClass X).obj a))))
        ((liftedZeroTensorDiagramIso Y).hom.app
          ((connectedRefinementStages X).ι.op.obj (op ((strictToRefinementClass X).obj a))) (ULift.up c)) := by
  let j := op ((strictToRefinementClass X).obj a)
  have hleg := ConcreteCategory.congr_hom (connectedEtaleClassicalColimitIso_leg X Y j) c
  let x := colimit.ι (connectedEtaleRepresentedTests X Y) j
    ((connectedEtaleRepresentedTestsIso X Y).hom.app j c)
  change (postnikovTestSourceIso X Y h).hom ((postnikovTestSourceIso X Y h).inv
    ((liftedZeroTensorSourceIso Y).hom (ULift.up ((connectedEtaleClassicalColimitIso X Y).hom x)))) = _
  exact (ConcreteCategory.congr_hom (postnikovTestSourceIso X Y h).inv_hom_id _).trans
    ((congrArg (fun z ↦ (liftedZeroTensorSourceIso Y).hom (ULift.up z)) hleg).trans
      (liftedZeroTensorSourceIso_stage Y a.obj c))

end HigherToposTheory.SmallEtaleLimitSite
