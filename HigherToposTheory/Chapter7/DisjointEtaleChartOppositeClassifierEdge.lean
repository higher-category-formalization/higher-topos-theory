module

public import HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositeCounitEdge
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositeCounitEdge
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositePrism
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter5.AdjointMappingSpaceOppositeEvaluation
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction

/-! The original reversed chart edge under the strict classifier comparison. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open HigherToposTheory.PresentableRepresentability
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
  (homMap homMap_comp vertex vertex_map realizedHomMap)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso
local notation "W" => chartOppositeStrictTransport

private abbrev reverseOriginal (y : spaces.{u} _⦋0⦌) : spaces.{u}.op _⦋0⦌ :=
  SSet.opObjEquiv.symm y

private abbrev reverseStrict (y : spaces.{u} _⦋0⦌) : chartOppositeStrictIndex.{u}.op _⦋0⦌ :=
  SSet.opObjEquiv.symm (chartOppositeStrictVertex y)

/-- The opposite classifier map on the original two marked endpoints. -/
def chartOppositeClassifierHomMap (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (printedYonedaObject (SSet.opObjEquiv.symm y) ⟶[SSet.{u + 1}]
      printedYonedaObject (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) ⟶
    (chartOppositeStrictSourceKan I y).obj :=
  homMap (realizationSingularFunctor (opFunctor.map W))
    (realizationSingularFunctor_obj (opFunctor.map W) (reverseOriginal y))
    (realizationSingularFunctor_obj (opFunctor.map W)
      (reverseOriginal (chartSmallYonedaSource I)))

/-- This is the Hom map in the classifier restriction provider, with the
two marked endpoints transported to their specified images. -/
private theorem chartOppositeClassifierHomMap_eq (I : Type u) (y : spaces.{u} _⦋0⦌) :
    chartOppositeClassifierHomMap I y = homMap (singularMap W)
      (singularMap_vertex W y) (singularMap_vertex W (chartSmallYonedaSource I)) := rfl

private theorem chartOppositeClassifierHomMap_unit (I : Type u) (y : spaces.{u} _⦋0⦌) :
    let x := chartSmallYonedaSource I
    (realizationSingularUnit spaces.{u}.op).map
        (vertex R rv (reverseOriginal y)) (vertex R rv (reverseOriginal x)) ≫
      chartOppositeClassifierHomMap I y =
    realizedHomMap R rv (opFunctor.map W) (x := reverseOriginal y)
      (y := reverseOriginal x) rfl rfl ≫ (realizationSingularUnit chartOppositeStrictIndex.{u}.op).map
        (vertex R rv (reverseStrict y)) (vertex R rv (reverseStrict x)) := by
  intro x
  let g := opFunctor.map W
  let a := reverseOriginal y
  let b := reverseOriginal x
  have h := homMap_comp (realizationSingularUnit_naturality g)
    (a := vertex R rv a) (b := vertex R rv b) rfl rfl
    (realizationSingularFunctor_obj g a) (realizationSingularFunctor_obj g b)
    (realizationSingularFunctor_obj g a) (realizationSingularFunctor_obj g b)
  have h' := homMap_comp (F := R.map g) (G := realizationSingularUnit _) rfl
    (a := vertex R rv a) (b := vertex R rv b) (vertex_map R rv g a) (vertex_map R rv g b) rfl rfl
    (realizationSingularFunctor_obj g a) (realizationSingularFunctor_obj g b)
  have eq := h.trans h'.symm
  simp only [homMap, eqToHom_refl, Category.comp_id] at eq
  exact eq

/-- The actual classifier Hom map transports the c51 reversed edge class
to the input of the opposite strict counit prism. -/
theorem chartOppositeClassifierHomMap_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass (opEdge e) ≫ (Q).map (chartOppositeClassifierHomMap I y) =
      singularMappingEdgeClass (chartOppositeStrictReversedEdge I e) := by
  have h := congrArg (Q).map (chartOppositeClassifierHomMap_unit I y)
  simp only [Functor.map_comp] at h
  rw [singularMappingEdgeClass_eq, Category.assoc, singularMappingSpaceIso_hom, h]
  change homotopyEnrichmentEdge (opEdge e) ≫
    homotopyHomMap (opFunctor.map W) rfl rfl ≫ _ = _
  rw [← Category.assoc, homotopyEnrichmentEdge_map]
  have he : (opEdge e).map (opFunctor.map W) = chartOppositeStrictReversedEdge I e :=
    Edge.ext rfl
  rw [he, singularMappingEdgeClass_eq, singularMappingSpaceIso_hom]

/-- The reversed original edge, followed through the actual classifier
and opposite counit maps, gives the direct strict singular counit point. -/
theorem chartOppositeClassifierCounit_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass (opEdge e) ≫ (Q).map (chartOppositeClassifierHomMap I y) ≫
      (Q).map (chartOppositeCounitNormalizedMap I y) ≫
        (Q).map (chartOppositeCounitSingularHomTransport I y) =
      singularMappingEdgeClass e ≫ (Q).map (chartStrictSingularCounitMap I y) := by
  rw [← Category.assoc, chartOppositeClassifierHomMap_edge,
    chartOppositeCounitNormalizedMap_edge_compare]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
