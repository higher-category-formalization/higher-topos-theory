module

public import HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-! Evaluation of the displayed presheaf prism on the chart's opposite
strict nerve. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.PresentableRepresentability
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u
set_option backward.isDefEq.respectTransparency false

local notation "R" => coherentRealization
local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- The opposite strict indexing simplicial set used by the printed
covariant restriction of the chart. -/
abbrev chartOppositeStrictIndex :=
  (simplicialNerveFunctor.obj (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})).op

/-- The original test vertex in the opposite strict model of the classifier. -/
def chartOppositeStrictVertex (y : spaces.{u} _⦋0⦌) : chartOppositeStrictIndex.{u} _⦋0⦌ :=
  toOppositeStrict.{u}.hom.app (op ⦋0⦌) (chartStrictVertexOf y)

/-- The singular object of the opposite strict presentation associated
to the original chart test vertex. -/
abbrev chartOppositeStrictSingularObject (y : spaces.{u} _⦋0⦌) :=
  realizationSingularCovariantObject (chartOppositeStrictVertex y)

private abbrev OpB := NativeCoherentOpposite.O chartStrictKanEnrichment.{u}
private abbrev K := chartOppositeStrictIndex.{u}
private abbrev doubleOp := (opFunctorCompOpFunctorIso.app (simplicialNerveFunctor.obj OpB.{u})).hom

/-- The enriched counit on the doubled opposite of the strict nerve. -/
abbrev chartOppositeStrictCounitFunctor :
    coherentRealization.obj chartOppositeStrictIndex.{u}.op ⟶ NativeCoherentOpposite.O chartStrictKanEnrichment.{u} :=
  coherentRealization.map (opFunctorCompOpFunctorIso.app
    (simplicialNerveFunctor.obj (NativeCoherentOpposite.O chartStrictKanEnrichment.{u}))).hom ≫
      coherentRealizationAdjunction.counit.app (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})

/-- The singular enrichment of the opposite strict counit, with the
double reversal of the strict nerve as in the printed comparison. -/
abbrev chartOppositeStrictSingularCounit :=
  (cgRealizationEnrichmentFunctor.{u + 1} ⋙ cgSingularEnrichmentFunctor.{u + 1}).map chartOppositeStrictCounitFunctor.{u}

/-- Kan property of the original reversed singular Hom. -/
abbrev oppSourceKan (I : Type u) (z : realizationSingularCategory chartOppositeStrictIndex.{u}.op) :
    (z ⟶[SSet.{u + 1}] chartOppositeStrictSingularObject (chartSmallYonedaSource I)).KanComplex :=
  realizationSingularCategory_kanComplex chartOppositeStrictIndex.{u}.op z _

/-- Kan property of the counit target on the reversed Hom. -/
abbrev oppTargetKan (I : Type u) (z : realizationSingularCategory chartOppositeStrictIndex.{u}.op) :
    (chartOppositeStrictSingularCounit.{u}.obj z ⟶[SSet.{u + 1}]
      chartOppositeStrictSingularCounit.{u}.obj
        (chartOppositeStrictSingularObject (chartSmallYonedaSource I))).KanComplex :=
  singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj
    (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})) _ _

private abbrev oppTransformation (I : Type u) :=
  coherentHomTransformation chartOppositeStrictSingularCounit.{u}
    (chartOppositeStrictSingularObject (chartSmallYonedaSource I))

/-- The actual presheaf prism of the singular counit used in the opposite
strict-nerve proof, pulled along its printed covariant label index. -/
def chartOppositeStrictCounitPrism (I : Type u) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj chartOppositeStrictIndex.{u} ⊗
      (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (covariantLabelIndex K.{u} ▷ _) ≫
    kanLabelPrism (oppSourceKan I) (oppTargetKan I) (oppTransformation I)

private theorem chartOppositeStrictCounitPrism_vertex (y : spaces.{u} _⦋0⦌) :
    (covariantLabelIndex K.{u}).app (op ⦋0⦌) (ULift.up (chartOppositeStrictVertex y)) =
      ULift.up ((coherentNerveVertexEquiv _).symm (op (chartOppositeStrictSingularObject y))) := by
  let z := chartOppositeStrictVertex y
  change ULift.up (((opFunctorCompOpFunctorIso.app K.{u}).inv ≫
      oppositeNerveUnit K.{u}.op).app (op ⦋0⦌) z) = _
  exact congrArg ULift.up (oppositeNerveUnit_vertex (SSet.opObjEquiv.symm z))

/-- The reversed Hom at the original test vertex, in the opposite strict
presentation. -/
abbrev chartOppositeStrictSourceKan (I : Type u) (y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨chartOppositeStrictSingularObject y ⟶[SSet.{u + 1}]
    chartOppositeStrictSingularObject (chartSmallYonedaSource I), oppSourceKan I _⟩

/-- The same reversed Hom after applying the singular strict counit. -/
abbrev chartOppositeStrictTargetKan (I : Type u) (y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨chartOppositeStrictSingularCounit.{u}.obj (chartOppositeStrictSingularObject y) ⟶[SSet.{u + 1}]
    chartOppositeStrictSingularCounit.{u}.obj (chartOppositeStrictSingularObject (chartSmallYonedaSource I)),
    oppTargetKan I _⟩

/-- The original presheaf transformation's component on the reversed
Hom. -/
def chartOppositeStrictCounitComponent (I : Type u) (y : spaces.{u} _⦋0⦌) :
    chartOppositeStrictSourceKan I y ⟶ chartOppositeStrictTargetKan I y :=
  kanLabelComponent (oppSourceKan I) (oppTargetKan I) (oppTransformation I)
    (op (chartOppositeStrictSingularObject y))

theorem chartOppositeStrictCounitComponent_hom (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartOppositeStrictCounitComponent I y).hom =
      chartOppositeStrictSingularCounit.{u}.map (chartOppositeStrictSingularObject y)
        (chartOppositeStrictSingularObject (chartSmallYonedaSource I)) :=
  coherentHomTransformation_value _ _ _

/-- The vertical from the chosen test vertex is the actual
presheaf transformation component on the reversed Hom. -/
theorem chartOppositeStrictCounitPrism_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up (chartOppositeStrictVertex y))) (𝟙 _) ≫
      chartOppositeStrictCounitPrism I =
        SSet.yonedaEquiv.symm (spacesEdgeOfHom (chartOppositeStrictCounitComponent I y)).edge := by
  unfold chartOppositeStrictCounitPrism
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  refine (congrArg (fun v ↦ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
    kanLabelPrism (oppSourceKan I) (oppTargetKan I) (oppTransformation I))
    (chartOppositeStrictCounitPrism_vertex y)).trans ?_
  exact kanLabelPrism_vertical (oppSourceKan I) (oppTargetKan I) (oppTransformation I)
    (op (chartOppositeStrictSingularObject y))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
