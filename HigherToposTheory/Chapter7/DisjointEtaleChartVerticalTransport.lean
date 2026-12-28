module
public import HigherToposTheory.Chapter7.DisjointEtaleChartDirectJoin
import all HigherToposTheory.Chapter7.DisjointEtaleChartDirectJoin
import all HigherToposTheory.Chapter7.DisjointEtaleChartClassifierClass
import all HigherToposTheory.Chapter7.DisjointEtaleChartOppositeJoin
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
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

private theorem kanTransport {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : X ⟶ Z)
    (h : Y.obj = Z.obj) (he : f.hom ≫ eqToHom h = g.hom) :
    (spacesEdgeOfHom f).edge = (spacesEdgeOfHom g).edge := by
  obtain ⟨Y,hy⟩ := Y
  obtain ⟨Z,hz⟩ := Z
  change Y = Z at h
  subst Z
  rw [eqToHom_refl, Category.comp_id] at he
  rw [show f = g from ObjectProperty.hom_ext _ he]

abbrev chartDirectRaisedKan (I : Type u) (y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨chartStrictSingularObject (chartSmallYonedaSource I) ⟶[SSet.{u+1}]
    chartStrictSingularObject y, chartStrictRaisedKan _ _⟩

def chartOppositeRaisedMap (I : Type u) (y : spaces.{u} _⦋0⦌) :
    chartOppositeStrictSourceKan I y ⟶ chartDirectRaisedKan I y :=
  ObjectProperty.homMk (chartOppositeCounitNormalizedMap I y ≫
    chartOppositeCounitSingularHomTransport I y)

theorem chartOppositeRaisedMap_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartPulledOppositePrism I =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (chartOppositeRaisedMap I y)).edge := by
  rw [chartPulledOppositePrism_vertical]
  apply congrArg SSet.yonedaEquiv.symm
  let D := (cgRealizationEnrichmentFunctor.{u+1} ⋙ cgSingularEnrichmentFunctor.{u+1}).obj (O B.{u})
  let H := fun a b : D ↦ a ⟶[SSet.{u+1}] b
  let h := fun z ↦ (chartOppositeSingularCounit_obj z).trans
    (congrArg oppUnit.{u}.obj (chartOppositeCounitObject_eq z))
  apply kanTransport _ _ (congrArg₂ H (h y) (h (chartSmallYonedaSource I)))
  change _ = chartOppositeCounitNormalizedMap I y ≫ chartOppositeCounitSingularHomTransport I y
  rw [chartOppositeCounitNormalizedMap_eq, Category.assoc, chartOppositeCounitSingularHomTransport,
    eqToHom_trans]

private theorem unitEdge_aux (a b : O B.{u}) (x y : B.{u}) (ha : a = op y) (hb : b = op x) :
    (spacesEdgeOfHom (X := (⟨a ⟶[SSet.{u+1}] b, bKan b.unop a.unop⟩ : KanCat.{u+1}))
      (Y := (⟨oppUnit.{u}.obj a ⟶[SSet.{u+1}] oppUnit.{u}.obj b,
        singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj (O B.{u})) _ _⟩ : KanCat.{u+1}))
      (ObjectProperty.homMk (oppUnit.{u}.map a b))).edge =
    (spacesEdgeOfHom (twoVariableHomComponent bKan chartStrictRaisedKan directUnit.{u}
      (op x, y))).edge := by
  subst a b
  rfl

theorem chartUnitVerticals_eq (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartPulledUnitPrism I =
      lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartDirectUnitPrism I := by
  rw [chartPulledUnitPrism_vertical, directUnit_vertical]
  apply congrArg SSet.yonedaEquiv.symm
  have hm : chartOppositeStrictUnitComponent I y = ObjectProperty.homMk
      (X := chartOppositeCounitSourceKan I y) (Y := chartOppositeCounitTargetKan I y)
      (oppUnit.{u}.map (chartOppositeCounitObject y)
        (chartOppositeCounitObject (chartSmallYonedaSource I))) :=
    ObjectProperty.hom_ext _ (chartOppositeStrictUnitComponent_hom I y)
  rw [hm]
  exact unitEdge_aux _ _ _ _ (chartOppositeCounitObject_eq y)
    (chartOppositeCounitObject_eq (chartSmallYonedaSource I))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
