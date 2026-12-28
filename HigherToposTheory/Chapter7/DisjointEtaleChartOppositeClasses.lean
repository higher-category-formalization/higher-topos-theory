module
public import HigherToposTheory.Chapter7.DisjointEtaleChartCounitClasses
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

/-- The c64 prism over the original classifier. -/
def chartPulledOppositePrism (I : Type u) : ChartSourcePrism.{u} :=
  (U.map W ▷ _) ≫ chartOppositeStrictCounitPrism I

theorem chartPulledOppositePrism_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up y)) (𝟙 _) ≫ chartPulledOppositePrism I =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom (chartOppositeStrictCounitComponent I y)).edge := by
  unfold chartPulledOppositePrism
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  exact chartOppositeStrictCounitPrism_vertical I y

theorem chartPulledOppositePrism_isIso (I : Type u) :
    IsIso (chartPrismClass (chartPulledOppositePrism I)) := by
  apply chartPrismClass_isIso
  intro y
  refine ⟨_, _, _, chartPulledOppositePrism_vertical I y, ?_⟩
  rw [chartOppositeStrictCounitComponent_hom]
  let D := NativeCoherentOpposite.O chartStrictKanEnrichment.{u}
  let c := coherentRealizationAdjunction.counit.app D
  let f := chartOppositeDoubleReversal.{u}
  let R := coherentRealization.{u + 1}
  let m := chartOppositeStrictSingularObject (chartSmallYonedaSource I)
  let z := chartOppositeStrictSingularObject y
  let : ∀ a b : D, (a ⟶[SSet.{u + 1}] b).KanComplex := fun a b ↦ bKan b.unop a.unop
  apply singularEnrichment_geom
  have hC := (SimplicialFunctor.isGeometricEquivalence_iff _).1
    (coherentNerveCounit_isGeometricEquivalence D)
  have hff := (SimplicialFunctor.isFullyFaithful_iff Q _).1 hC.1
  have hf := SimplicialMap.IsCategoricalEquivalence.of_isIso chartOppositeDoubleReversal.{u}
  have hG := ((SimplicialMap.isGeometricEquivalence_iff _).1 hf).1
  have hE := (SimplicialFunctor.isFullyFaithful_iff Q _).1 hG
  change simplicialGeometricWeakEquivalences
    ((R.map f).map z m ≫ c.map ((R.map f).obj z) ((R.map f).obj m))
  have : IsIso ((Q).map ((R.map f).map z m)) := hE z m
  have : IsIso ((Q).map (c.map ((R.map f).obj z) ((R.map f).obj m))) := hff _ _
  apply geometric_of_localized_iso
  rw [Functor.map_comp]
  infer_instance

private theorem prism_left {A B X : SSet.{u}} (f : A ⟶ B) (p : B ⊗ Δ[1] ⟶ X) :
    SSet.ι₀ ≫ (f ▷ _) ≫ p = f ≫ SSet.ι₀ ≫ p := by
  rw [← Category.assoc, ← Category.assoc]
  rfl

private theorem prism_right {A B X : SSet.{u}} (f : A ⟶ B) (p : B ⊗ Δ[1] ⟶ X) :
    SSet.ι₁ ≫ (f ▷ _) ≫ p = f ≫ SSet.ι₁ ≫ p := by
  rw [← Category.assoc, ← Category.assoc]
  rfl

theorem chartPulledOppositePrism_source (I : Type u) :
    SSet.ι₀ ≫ chartPulledOppositePrism I =
      (SSet.uliftFunctor.{u + 2, u + 1}).map chartOppositeStrictTransport.{u} ≫
        printedCovariantYonedaRestriction (chartOppositeStrictVertex (chartSmallYonedaSource I)) := by
  rw [chartPulledOppositePrism, prism_left, chartOppositeStrictCounitPrism,
    prism_left, kanLabelPrism_source, printedCovariantYonedaRestriction_eq_label]

theorem chartDirectCounitPrism_source (I : Type u) :
    SSet.ι₀ ≫ chartDirectCounitPrism I =
      mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) (𝟙 spaces.{u}) := by
  rw [chartDirectCounitPrism, prism_left, twoVariableHomPrism_ι₀, mappingSpaceDiagram, Category.id_comp]
  rfl

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
