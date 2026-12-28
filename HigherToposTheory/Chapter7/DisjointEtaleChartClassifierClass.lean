module
public import HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClasses
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClasses
import all HigherToposTheory.Chapter7.DisjointEtaleChartCounitClasses
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositePrism
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositeCounitEdge
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClassifierEdge
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSourcePrism
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public noncomputable section
open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.PresentableRepresentability
open scoped Simplicial
namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
universe u
set_option backward.isDefEq.respectTransparency false

local notation "W" => chartOppositeStrictTransport
local notation "Q" => toSimplicialGeometricHomotopyCategory

private abbrev originalRev (y : spaces.{u} _⦋0⦌) := realizationSingularCovariantObject y
private abbrev classifierSource (I : Type u) (z : realizationSingularCategory spaces.{u}.op) :=
  realizationSingularCategory_kanComplex spaces.{u}.op z (originalRev (chartSmallYonedaSource I))
private abbrev classifierTarget (I : Type u) (z : realizationSingularCategory spaces.{u}.op) :=
  realizationSingularCategory_kanComplex chartOppositeStrictIndex.{u}.op
    ((singularMap W).obj z) ((singularMap W).obj (originalRev (chartSmallYonedaSource I)))
private abbrev classifierTransformation (I : Type u) :=
  coherentHomTransformation (singularMap W) (originalRev (chartSmallYonedaSource I))

/-- The classifier change before the opposite counit, with its specified prism. -/
def chartClassifierPrism (I : Type u) : ChartSourcePrism.{u} :=
  (covariantLabelIndex spaces.{u} ▷ _) ≫
    kanLabelPrism (classifierSource I) (classifierTarget I) (classifierTransformation I)

private abbrev classifierComponent (I : Type u) (y : spaces.{u} _⦋0⦌) :=
  kanLabelComponent (classifierSource I) (classifierTarget I) (classifierTransformation I)
    (op (originalRev y))

private theorem classifier_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartClassifierPrism I =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (classifierComponent I y)).edge := by
  unfold chartClassifierPrism
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  have hv : (covariantLabelIndex spaces.{u}).app (op ⦋0⦌) (ULift.up y) =
      ULift.up ((coherentNerveVertexEquiv _).symm (op (originalRev y))) :=
    congrArg ULift.up (oppositeNerveUnit_vertex (SSet.opObjEquiv.symm y))
  refine (congrArg (fun v ↦ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
    kanLabelPrism (classifierSource I) (classifierTarget I) (classifierTransformation I)) hv).trans ?_
  exact kanLabelPrism_vertical _ _ _ (op (originalRev y))

theorem chartClassifierPrism_isIso (I : Type u) :
    IsIso (chartPrismClass (chartClassifierPrism I)) := by
  apply chartPrismClass_isIso
  intro y
  refine ⟨_, _, _, classifier_vertical I y, ?_⟩
  have hw : IsIso chartOppositeStrictTransport.{u} := by
    unfold chartOppositeStrictTransport
    infer_instance
  have : chartOppositeStrictIndex.{u}.Quasicategory := by
    let : (N.obj (O B.{u})).Quasicategory :=
      nerve_quasicategory_of_locallyKan _ (fun x y ↦ bKan y.unop x.unop)
    exact quasicategory_op
  change simplicialGeometricWeakEquivalences
    (SimplicialPresheaf.Transformation.mapValue (classifierTransformation I) (originalRev y))
  unfold classifierTransformation
  rw [coherentHomTransformation_value]
  exact singularMap_geometric W (categoricalEquivalences.fullyFaithful
    (SimplicialMap.IsCategoricalEquivalence.of_isIso W).categoricalEquivalences) _ _

theorem chartClassifierPrism_source (I : Type u) :
    SSet.ι₀ ≫ chartClassifierPrism I =
      printedCovariantYonedaRestriction (chartSmallYonedaSource I) := by
  rw [chartClassifierPrism, prism_left, kanLabelPrism_source,
    printedCovariantYonedaRestriction_eq_label]

theorem chartClassifierPrism_target (I : Type u) :
    SSet.ι₁ ≫ chartClassifierPrism I = SSet.ι₀ ≫ chartPulledOppositePrism I := by
  rw [chartClassifierPrism, prism_right, kanLabelPrism_target,
    chartPulledOppositePrism_source, printedCovariantYonedaRestriction_eq_label,
    ← Category.assoc, covariantLabelIndex_natural, Category.assoc, liftedNerve_precomp,
    kanLabel_precomp]
  have h : (singularMap W).obj (originalRev (chartSmallYonedaSource I)) =
      realizationSingularCovariantObject (chartOppositeStrictVertex (chartSmallYonedaSource I)) :=
    singularMap_vertex W _
  rw [← h]

/-- The initial diagram of the prescribed comparison. -/
def chartPrintedClassifierIso (I : Type u) :
    chartSectionDiagramObject (printedCovariantYonedaRestriction (chartSmallYonedaSource I)) ≅
      chartSectionDiagramObject (SSet.ι₁ ≫ chartPulledOppositePrism I) :=
  let _ := chartClassifierPrism_isIso I
  let _ := chartPulledOppositePrism_isIso I
  eqToIso (congrArg chartSectionDiagramObject (chartClassifierPrism_source I).symm) ≪≫
    asIso (chartPrismClass (chartClassifierPrism I)) ≪≫
    eqToIso (congrArg chartSectionDiagramObject (chartClassifierPrism_target I)) ≪≫
    asIso (chartPrismClass (chartPulledOppositePrism I))

/-- The opposite singular Hom at the original classifier. -/
abbrev chartOriginalOppositeKan (I : Type u) (y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨printedYonedaObject (SSet.opObjEquiv.symm y) ⟶[SSet.{u + 1}]
    printedYonedaObject (SSet.opObjEquiv.symm (chartSmallYonedaSource I)),
    realizationSingularCategory_kanComplex spaces.{u}.op _ _⟩

theorem chartClassifierPrism_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartClassifierPrism I =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (X := chartOriginalOppositeKan I y)
        (Y := chartOppositeStrictSourceKan I y)
        (ObjectProperty.homMk (chartOppositeClassifierHomMap I y))).edge := by
  rw [classifier_vertical]
  apply congrArg SSet.yonedaEquiv.symm
  let a := originalRev y
  let b := originalRev (chartSmallYonedaSource I)
  let F := singularMap W
  let m := ObjectProperty.homMk (X := chartOriginalOppositeKan I y)
    (Y := (⟨F.obj a ⟶[SSet.{u + 1}] F.obj b, classifierTarget I a⟩ : KanCat.{u + 1})) (F.map a b)
  have hm : classifierComponent I y = m := by
    apply ObjectProperty.hom_ext
    exact coherentHomTransformation_value _ _ _
  rw [hm]
  exact spacesEdgeOfHom_homMap F (realizationSingularCategory_kanComplex spaces.{u}.op)
    (realizationSingularCategory_kanComplex chartOppositeStrictIndex.{u}.op)
    (singularMap_vertex W y) (singularMap_vertex W (chartSmallYonedaSource I))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
