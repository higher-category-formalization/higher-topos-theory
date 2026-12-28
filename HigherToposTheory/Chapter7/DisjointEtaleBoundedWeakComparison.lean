module

public import HigherToposTheory.Chapter7.DisjointEtaleRepresentedTests
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.BoundedSourceApexComponents
public import HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
public import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedSourceChartComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointCone
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter5.DiagramsIntoTruncated

/-! The represented classical comparison on the exact bounded ordinary poset.
The source is the component set of the named bounded pro-space evaluated at the
Kan coefficient. Its transport is the original displayed bounded cone comparison. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HypercoverIndex HigherToposTheory.HoyoisLocalizedComparison
open HigherToposTheory.HoyoisDegreeZero HigherToposTheory.HoyoisEquivalenceRecognition
open HigherToposTheory.HypercoverDisplayedColimit HigherToposTheory.HypercoverZeroTensor
open HigherToposTheory.ToposShape
open HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]
variable {P : Type u} [PartialOrder P]

/-- Maps from an ordinary poset into the opposite of the exact bounded split index. -/
abbrev AffineBoundedReindex (P : Type u) [PartialOrder P] :=
  nerve P ⟶ (SmallBoundedIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))).op

variable [∀ i, IsSepClosed (K i)]

private abbrev stageEquivalence :=
  (liftedLiteralComponentStageFunctor (J := smallAffineTopology K)
    (X := smallAffineTerminal K)).asEquivalence

/-- The given ordinary index, with the mandated lift, read back as original
strict hypercovers modulo simplicial homotopy. -/
def liftedOrdinaryClassicalIndex (i : AffineBoundedReindex K P) :
    (ordinaryComparisonShape P).HomotopyCategory ⥤
      (LeanFormalizations.Quasicategories.SimplicialComponents.ComponentCategory.{u} (OriginalHypercover K))ᵒᵖ :=
  mapHomotopyCategory (fullOrdinaryReindex i) ⋙ (stageEquivalence K).inverse

/-- Represented classical tests on the same poset as the original evaluated
bounded mapping cone. The codomain uses the same lift as the Book cocone. -/
@[expose] def boundedClassicalRepresentedTests (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :
    (ordinaryComparisonShape P).HomotopyCategory ⥤ Type (u + 1) :=
  liftedOrdinaryClassicalIndex K i ⋙ classicalRepresentedTests K Y ⋙ CategoryTheory.uliftFunctor.{u + 1, u}

instance ordinaryClassicalHasColimits : HasColimitsOfShape (ordinaryComparisonShape P).HomotopyCategory (Type (u + 1)) :=
  hasColimitsOfShape_of_equivalence <|
    ((((homotopyCategoryULiftEquivalence.{u + 2} ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P))).trans
      (homotopyCategoryULiftEquivalence.{u + 1} (nerve P))).trans (homotopyCategoryNerveEquivalence P))).symm

omit [∀ i, IsSepClosed (K i)] in
private theorem ordinaryCone_base (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :
    colimitConeDiagram (actualOrdinaryCone i Y) =
      fullOrdinaryReindex i ≫ liftedMappingSpaces (originalCoefficient Y.obj) := by
  change simplicialRightConeDiagram.app _ ≫
    (simplicialRightConeFunctor.map (fullOrdinaryReindex i) ≫ chosenSourceCone Y) = _
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map, Category.assoc]
  exact congrArg (fullOrdinaryReindex i ≫ ·) (fullColimitComparison_source_isColimit Y).1

private theorem mapHomotopyCategory_comp {A B D : SSet.{u + 2}} (f : A ⟶ B) (g : B ⟶ D) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

/-- The affine test diagram on the original ordinary source cone is identified
using the Book's specified literal-stage comparison and zero-tensor chart. -/
def ordinaryOriginalTestIso (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :
    liftedOrdinaryClassicalIndex K i ⋙ originalTests K Y ⋙ CategoryTheory.uliftFunctor.{u + 1, u} ≅
      mapHomotopyCategory (colimitConeDiagram (actualOrdinaryCone i Y)) ⋙ spacesπ₀.{u + 1} := by
  let E := stageEquivalence K
  let F := mapHomotopyCategory (fullOrdinaryReindex i)
  let D := mapHomotopyCategory (liftedMappingSpaces (J := smallAffineTopology K)
    (X := smallAffineTerminal K) (originalCoefficient Y.obj)) ⋙ spacesπ₀.{u + 1}
  have h : mapHomotopyCategory (colimitConeDiagram (actualOrdinaryCone i Y)) ⋙ spacesπ₀.{u + 1} =
      F ⋙ D := by
    rw [ordinaryCone_base, mapHomotopyCategory_comp]
    rfl
  exact Functor.isoWhiskerLeft F
    (Functor.isoWhiskerLeft E.inverse (liftedZeroTensorDiagramIso Y) ≪≫
      (Functor.associator E.inverse E.functor D).symm ≪≫
      Functor.isoWhiskerRight E.counitIso D ≪≫ Functor.leftUnitor D) ≪≫ eqToIso h.symm

/-- The original stage map, transported into the actual cofinal ordinary cone. -/
def ordinaryClassicalTestComparison (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :
    mapHomotopyCategory (colimitConeDiagram (actualOrdinaryCone i Y)) ⋙ spacesπ₀.{u + 1} ⟶
      boundedClassicalRepresentedTests K i Y :=
  (ordinaryOriginalTestIso K i Y).inv ≫
    Functor.whiskerLeft (liftedOrdinaryClassicalIndex K i)
      (Functor.whiskerRight (originalClassicalTestComparison K Y) CategoryTheory.uliftFunctor)

/-- The induced map of ordinary test colimits is taken on the actual bounded
source cone. The legs below determine it without a choice of a new cone. -/
def ordinaryClassicalTestColimitMap (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) :
    spacesπ₀.obj (HomotopyCategory.mk (colimitConeApex (actualOrdinaryCone i Y))) ⟶
      colimit (boundedClassicalRepresentedTests K i Y) :=
  (isColimit_spaceComponentsCocone (K := ordinaryComparisonShape P) (isColimitDiagram_actualOrdinaryCone hi Y)).desc
    ((Cocone.precompose (ordinaryClassicalTestComparison K i Y)).obj
      (colimit.cocone (boundedClassicalRepresentedTests K i Y)))

/-- The component map of the literal join leg at a cofinal ordinary stage. -/
def ordinaryTestSourceLeg (i : AffineBoundedReindex K P) (Y : KanCat.{u})
    (j : (ordinaryComparisonShape P).HomotopyCategory) :
    (mapHomotopyCategory (colimitConeDiagram (actualOrdinaryCone i Y)) ⋙ spacesπ₀.{u + 1}).obj j ⟶
      spacesπ₀.obj (HomotopyCategory.mk (colimitConeApex (actualOrdinaryCone i Y))) :=
  (spaceComponentsCocone (K := ordinaryComparisonShape P) (actualOrdinaryCone i Y)).ι.app j

/-- On the cofinal ordinary stage the comparison uses the actual original leg. -/
theorem ordinaryClassicalTestColimitMap_leg (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) (j : (ordinaryComparisonShape P).HomotopyCategory) :
    ordinaryTestSourceLeg K i Y j ≫ ordinaryClassicalTestColimitMap K i hi Y =
      (ordinaryClassicalTestComparison K i Y).app j ≫ colimit.ι (boundedClassicalRepresentedTests K i Y) j :=
  (isColimit_spaceComponentsCocone (K := ordinaryComparisonShape P) (isColimitDiagram_actualOrdinaryCone hi Y)).fac _ j

/-- The named bounded pro-space has the given evaluated mapping functor. This is
the represented homotopy-class test, displayed in the lifted target universe. -/
def namedBoundedWeakTest (Y : KanCat.{u}) : Type (u + 1) :=
  ULift.{u + 1} (spacesπ₀.obj (HomotopyCategory.mk
    ((boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)).app (op ⦋0⦌) (spaces.ofKan Y))))

omit [∀ i, IsSepClosed (K i)] in
/-- Underlying vertex of the functor represented by the named bounded pro-space. -/
theorem namedBoundedWeakTest_functor :
    (opObjEquiv (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K))).val =
      colimitConeApex (boundedMappingCone (smallAffineTopology K) (smallAffineTerminal K)) :=
  boundedProVertex_functor _ _

private def namedBoundedWeakTest_lift (Y : KanCat.{u}) :
    namedBoundedWeakTest K Y ≅ spacesπ₀.obj (HomotopyCategory.mk (colimitConeApex
      (liftedOriginalEvaluationCone (smallAffineTopology K) (smallAffineTerminal K) Y))) := by
  let q := originalEvaluationCone (smallAffineTopology K) (smallAffineTerminal K) Y
  let x := colimitConeApex q
  have hx : x =
      (boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)).app (op ⦋0⦌) (spaces.ofKan Y) :=
    boundedMappingCone_eval_apex _ _ _
  exact eqToIso (congrArg (fun v ↦ ULift.{u + 1} (spacesπ₀.obj (HomotopyCategory.mk v))) hx.symm) ≪≫
    spacesComponentsLiftIso.app (HomotopyCategory.mk x) ≪≫
    eqToIso (congrArg (fun v ↦ spacesπ₀.obj (HomotopyCategory.mk v)) (liftedEvaluationApex q))

def boundedTestApexTransport (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :
    namedBoundedWeakTest K Y ≅ spacesπ₀.obj (HomotopyCategory.mk (colimitConeApex (actualOrdinaryCone i Y))) := by
  let e := exists_boundedSourceComparison (J := smallAffineTopology K) (X := smallAffineTerminal K) Y
  let f := exists_boundedSourceCone_legComparison Y e.choose e.choose_spec
  let : IsIso (homMk f.choose) := f.choose_spec.1
  exact namedBoundedWeakTest_lift K Y ≪≫ spacesπ₀.mapIso (asIso (homMk f.choose)) ≪≫
    eqToIso (congrArg (fun v ↦ spacesπ₀.obj (HomotopyCategory.mk v)) (boundedSourceCone_apex Y)) ≪≫
    fullBoundedSourceComponentsIso i Y

/-- The canonical map on the named bounded weak homotopy-class test, through
the prescribed comparison of bounded source cones and the actual cofinal
restriction of the original strict cone. -/
def namedBoundedClassicalTestComparison (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) :
    namedBoundedWeakTest K Y ⟶ colimit (boundedClassicalRepresentedTests K i Y) :=
  (boundedTestApexTransport K i Y).hom ≫ ordinaryClassicalTestColimitMap K i hi Y

/-- After transport into the actual displayed cone, the map on every original
ordinary stage is the represented class comparison there. -/
theorem namedBoundedClassicalTestComparison_leg (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) (j : (ordinaryComparisonShape P).HomotopyCategory) :
    ordinaryTestSourceLeg K i Y j ≫
        ((boundedTestApexTransport K i Y).inv ≫ namedBoundedClassicalTestComparison K i hi Y) =
      (ordinaryClassicalTestComparison K i Y).app j ≫ colimit.ι (boundedClassicalRepresentedTests K i Y) j := by
  rw [namedBoundedClassicalTestComparison, Iso.inv_hom_id_assoc, ordinaryClassicalTestColimitMap_leg]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
