module
public import HigherToposTheory.Chapter7.DisjointEtaleChartClassifierClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeUnitPrism
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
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


open HigherToposTheory.NativeCoherentOpposite (opHom)

private theorem oppositeIndex :
    covariantLabelIndex chartOppositeStrictIndex.{u} ≫
      U.map (N.map (opHom chartOppositeStrictSingularCounit.{u})) =
    U.map (reversedNerveIso (O B.{u})).hom ≫
      U.map (N.map (opHom oppUnit.{u})) := by
  let B := O B.{u}
  let K := (N.obj B).op
  let e : K.op ≅ N.obj B := opFunctorCompOpFunctorIso.app (N.obj B)
  let R := coherentRealization.{u + 1}
  let c := coherentRealizationAdjunction.counit.app B
  let F : R.obj K.op ⟶ B := R.map e.hom ≫ c
  let strictSingular := cgRealizationEnrichmentFunctor.{u + 1} ⋙ cgSingularEnrichmentFunctor.{u + 1}
  let J := strictSingular.map F
  let I := cgEnrichmentAdjunction.unit.app B
  change covariantLabelIndex K ≫ U.map (N.map (opHom J)) =
    U.map (reversedNerveIso B).hom ≫ U.map (N.map (opHom I))
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg U.map
  have ht : topologicalCoherentRealizationAdjunction.unit.app K.op ≫ N.map J = e.hom ≫ N.map I := by
    let j₀ := cgEnrichmentAdjunction.unit
    have hunit := topologicalUnit_eq K.op
    change topologicalCoherentRealizationAdjunction.unit.app K.op = _ at hunit
    rw [hunit]
    change (coherentRealizationAdjunction.unit.app K.op ≫ N.map (j₀.app (R.obj K.op))) ≫
      N.map (strictSingular.map F) = _
    rw [Category.assoc, ← Functor.map_comp, ← j₀.naturality F, Functor.map_comp, ← Category.assoc]
    change (coherentRealizationAdjunction.unit.app K.op ≫ N.map F) ≫ N.map I = _
    suffices hF : coherentRealizationAdjunction.unit.app K.op ≫ N.map F = e.hom by rw [hF]
    change coherentRealizationAdjunction.unit.app K.op ≫ N.map (R.map e.hom ≫ c) = _
    have ht₀ : coherentRealizationAdjunction.unit.app K.op ≫ N.map (R.map e.hom) =
        e.hom ≫ coherentRealizationAdjunction.unit.app (N.obj B) :=
      (coherentRealizationAdjunction.unit.naturality e.hom).symm
    have ht₁ : coherentRealizationAdjunction.unit.app (N.obj B) ≫ N.map c = 𝟙 (N.obj B) :=
      coherentRealizationAdjunction.right_triangle_components B
    rw [Functor.map_comp, ← Category.assoc, ht₀, Category.assoc, ht₁, Category.comp_id]
  have hOpE : (SSet.opFunctorCompOpFunctorIso.app K).inv ≫ SSet.opFunctor.map e.hom = 𝟙 K := by
    rw [show SSet.opFunctor.map e.hom = (SSet.opFunctorCompOpFunctorIso.app K).hom from rfl,
      Iso.inv_hom_id]
    rfl
  change ((SSet.opFunctorCompOpFunctorIso.app K).inv ≫
    SSet.opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app K.op) ≫
    (reversedNerveIso (realizationSingularCategory K.op)).hom) ≫ N.map (opHom J) = _
  have hNJ := reversedNerveIso_natural_direct (A := realizationSingularCategory K.op) J
  rw [Category.assoc, Category.assoc, ← hNJ,
    ← SSet.opFunctor.map_comp_assoc, ht, SSet.opFunctor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hOpE]
  exact reversedNerveIso_natural_direct I
def chartPulledUnitPrism (I : Type u) : ChartSourcePrism.{u} :=
  (U.map W ▷ _) ≫ chartOppositeStrictUnitPrism I

theorem chartOppositePrism_join (I : Type u) :
    SSet.ι₁ ≫ chartPulledOppositePrism I = SSet.ι₁ ≫ chartPulledUnitPrism I := by
  rw [chartPulledOppositePrism, chartPulledUnitPrism, prism_right, prism_right,
    chartOppositeStrictCounitPrism, chartOppositeStrictUnitPrism, prism_right, prism_right,
    kanLabelPrism_target, kanLabelPrism_target]
  apply congrArg (_ ≫ ·)
  let J := chartOppositeStrictSingularCounit.{u}
  let m := chartOppositeStrictSingularObject (chartSmallYonedaSource I)
  let a := chartOppositeCounitObject (chartSmallYonedaSource I)
  let hD (z : ↑((cgRealizationEnrichmentFunctor.{u+1} ⋙ cgSingularEnrichmentFunctor.{u+1}).obj
      (O B.{u}))) : (z ⟶[SSet.{u+1}] J.obj m).KanComplex :=
    singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj (O B.{u})) _ _
  suffices covariantLabelIndex chartOppositeStrictIndex.{u} ≫ U.map (N.map (opHom J)) ≫
      liftedSimplicialNerveMap (kanLabel (coherentRepresentableDiagram (J.obj m)).presheaf hD) =
      U.map (reversedNerveIso (O B.{u})).hom ≫ U.map (N.map (opHom oppUnit.{u})) ≫
      liftedSimplicialNerveMap (kanLabel (coherentRepresentableDiagram (oppUnit.{u}.obj a)).presheaf
        (fun z ↦ singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj (O B.{u})) z _)) by
    rw [liftedNerve_precomp, kanLabel_precomp, liftedNerve_precomp, kanLabel_precomp] at this
    exact this
  have hv : J.obj m = oppUnit.{u}.obj a := chartOppositeSingularCounit_obj _
  rw [← Category.assoc, oppositeIndex, Category.assoc]
  apply congrArg (_ ≫ ·)
  apply congrArg (_ ≫ ·)
  exact congrArg (fun t : ↑((cgRealizationEnrichmentFunctor.{u+1} ⋙ cgSingularEnrichmentFunctor.{u+1}).obj (O B.{u})) ↦ liftedSimplicialNerveMap (kanLabel
    (coherentRepresentableDiagram t).presheaf (fun z ↦
      singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj (O B.{u})) z t))) hv

theorem chartPulledUnitPrism_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartPulledUnitPrism I =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (chartOppositeStrictUnitComponent I y)).edge := by
  unfold chartPulledUnitPrism
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  exact chartOppositeStrictUnitPrism_vertical I y

theorem chartPulledUnitPrism_isIso (I : Type u) :
    IsIso (chartPrismClass (chartPulledUnitPrism I)) := by
  apply chartPrismClass_isIso
  intro y
  refine ⟨_, _, _, chartPulledUnitPrism_vertical I y, ?_⟩
  rw [chartOppositeStrictUnitComponent_hom]
  exact cgGeometricRealization_unit_weakEquivalence _

private theorem chartPulledUnitPrism_source (I : Type u) :
    SSet.ι₀ ≫ chartPulledUnitPrism I =
      U.map E.{u}.inv ≫ liftedSimplicialNerveMap (covariantHomLabel (strictAnchor I) bKan) := by
  rw [chartPulledUnitPrism, prism_left, chartOppositeStrictUnitPrism, prism_left,
    kanLabelPrism_source]
  let a := chartOppositeCounitObject (chartSmallYonedaSource I)
  change U.map W ≫ strictNerveRepresentable a (unitSourceKan I) = _
  have ha : a = op (strictAnchor I) := chartOppositeCounitObject_eq _
  let label := fun t : O B.{u} ↦ strictNerveRepresentable t (fun y ↦ bKan t.unop y.unop)
  change U.map W ≫ label a = _
  rw [ha, chartOppositeStrictTransport, Functor.map_comp, Category.assoc]
  exact congrArg (U.map E.{u}.inv ≫ ·) (strictSource_on_nerve (strictAnchor I))

/-- The printed classifier represented by the original strict chart Hom diagram. -/
def chartPrintedToStrictIso (I : Type u) :
    chartSectionDiagramObject (printedCovariantYonedaRestriction (chartSmallYonedaSource I)) ≅
      chartSectionDiagramObject (SSet.ι₀ ≫ chartPulledUnitPrism I) :=
  let _ := chartPulledUnitPrism_isIso I
  chartPrintedClassifierIso I ≪≫
    eqToIso (congrArg chartSectionDiagramObject (chartOppositePrism_join I)) ≪≫
    (asIso (chartPrismClass (chartPulledUnitPrism I))).symm

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
