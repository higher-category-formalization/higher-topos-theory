module

public import HigherToposTheory.Chapter7.DisjointEtaleChartOppositeClassifierEdge
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictOppositeCounitEdge
import all HigherToposTheory.Chapter7.DisjointEtaleChartStrictSource
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction

/-! The second prism of the opposite strict comparison, and cancellation
of its unit on the original reversed chart edge. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.PresentableRepresentability
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u
set_option backward.isDefEq.respectTransparency false

local notation "Q" => toSimplicialGeometricHomotopyCategory

private abbrev OB := NativeCoherentOpposite.O chartStrictKanEnrichment.{u}
private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}

private abbrev unitSourceKan (I : Type u) (y : OB.{u}) :
    (y ⟶[SSet.{u + 1}] chartOppositeCounitObject (chartSmallYonedaSource I)).KanComplex :=
  bKan (chartOppositeCounitObject (chartSmallYonedaSource I)).unop y.unop

private abbrev unitTargetKan (I : Type u) (y : OB.{u}) :
    (oppUnit.{u}.obj y ⟶[SSet.{u + 1}]
      oppUnit.{u}.obj (chartOppositeCounitObject (chartSmallYonedaSource I))).KanComplex :=
  singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj OB.{u}) _ _

private abbrev unitTransformation (I : Type u) :=
  coherentHomTransformation oppUnit.{u} (chartOppositeCounitObject (chartSmallYonedaSource I))

/-- The second prism used by the strict-nerve Yoneda comparison, pulled to
the original opposite chart index. -/
def chartOppositeStrictUnitPrism (I : Type u) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj chartOppositeStrictIndex.{u} ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (U.map (reversedNerveIso OB.{u}).hom ▷ _) ≫
    kanLabelPrism (unitSourceKan I) (unitTargetKan I) (unitTransformation I)

private theorem chartOppositeUnit_vertex (y : spaces.{u} _⦋0⦌) :
    (reversedNerveIso OB.{u}).hom.app (op ⦋0⦌) (chartOppositeStrictVertex y) =
      (coherentNerveVertexEquiv _).symm (op (chartOppositeCounitObject y)) := by
  apply (coherentNerveVertexEquiv _).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  exact congrArg op (coherentNerveVertexEquiv_eval (C := OB.{u}) (doubleVertex y)).symm

/-- The strict reversed Hom after the counit. -/
abbrev chartOppositeCounitSourceKan (I : Type u) (y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨chartOppositeCounitObject y ⟶[SSet.{u + 1}]
    chartOppositeCounitObject (chartSmallYonedaSource I),
      (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom _ _)⟩

/-- The singularization of the same strict reversed Hom. -/
abbrev chartOppositeCounitTargetKan (I : Type u) (y : spaces.{u} _⦋0⦌) : KanCat.{u + 1} :=
  ⟨chartOppositeCounitSingularObject y ⟶[SSet.{u + 1}]
    chartOppositeCounitSingularObject (chartSmallYonedaSource I),
      singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj
        (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})) _ _⟩

/-- The Kan morphism at the original test on the strict unit prism. -/
def chartOppositeStrictUnitComponent (I : Type u) (y : spaces.{u} _⦋0⦌) :
    chartOppositeCounitSourceKan I y ⟶ chartOppositeCounitTargetKan I y :=
  kanLabelComponent (unitSourceKan I) (unitTargetKan I) (unitTransformation I)
    (op (chartOppositeCounitObject y))

/-- The vertical of the second prism on the same original test vertex. -/
theorem chartOppositeStrictUnitPrism_vertical (I : Type u) (y : spaces.{u} _⦋0⦌) :
    lift (SSet.const (ULift.up (chartOppositeStrictVertex y))) (𝟙 _) ≫
      chartOppositeStrictUnitPrism I =
        SSet.yonedaEquiv.symm (spacesEdgeOfHom (chartOppositeStrictUnitComponent I y)).edge := by
  unfold chartOppositeStrictUnitPrism
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp]
  refine (congrArg (fun v ↦ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
    kanLabelPrism (unitSourceKan I) (unitTargetKan I) (unitTransformation I))
    (congrArg ULift.up (chartOppositeUnit_vertex y))).trans ?_
  exact kanLabelPrism_vertical (unitSourceKan I) (unitTargetKan I) (unitTransformation I)
    (op (chartOppositeCounitObject y))

theorem chartOppositeStrictUnitComponent_hom (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartOppositeStrictUnitComponent I y).hom =
      (cgEnrichmentAdjunction.unit.app (NativeCoherentOpposite.O chartStrictKanEnrichment.{u})).map
        (chartOppositeCounitObject y) (chartOppositeCounitObject (chartSmallYonedaSource I)) :=
  coherentHomTransformation_value _ _ _

/-- The second vertical is inverted by geometric localization. -/
def chartOppositeStrictUnitIso (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (Q).obj (chartOppositeCounitObject y ⟶[SSet.{u + 1}]
      chartOppositeCounitObject (chartSmallYonedaSource I)) ≅
      (Q).obj (chartOppositeCounitSingularObject y ⟶[SSet.{u + 1}]
        chartOppositeCounitSingularObject (chartSmallYonedaSource I)) := by
  let f := (chartOppositeStrictUnitComponent I y).hom
  have hf : simplicialGeometricWeakEquivalences f := by
    dsimp only [f]
    rw [chartOppositeStrictUnitComponent_hom]
    exact cgGeometricRealization_unit_weakEquivalence _
  letI := Localization.inverts (Q) simplicialGeometricWeakEquivalences f hf
  exact asIso ((Q).map f)

private theorem chartOppositeStrictUnitIso_hom (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartOppositeStrictUnitIso I y).hom =
      (Q).map (oppUnit.{u}.map (chartOppositeCounitObject y)
        (chartOppositeCounitObject (chartSmallYonedaSource I))) :=
  congrArg (Q).map (chartOppositeStrictUnitComponent_hom I y)

/-- Cancel the second vertical in the strict-nerve comparison. The first
vertical on the original reversed edge recovers the direct strict point. -/
theorem chartOppositeStrictPrisms_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass (opEdge e) ≫ (Q).map (chartOppositeClassifierHomMap I y) ≫
      (Q).map (chartOppositeCounitNormalizedMap I y) ≫
      (chartOppositeStrictUnitIso I y).inv ≫
      (Q).map (chartOppositeCounitHomTransport I y) =
      Functor.LaxMonoidal.ε Q ≫ (Q).map (coherentNerveEdgePoint (chartStrictSourceEdge I e)) := by
  rw [← Category.assoc, chartOppositeClassifierHomMap_edge,
    ← Category.assoc, chartOppositeCounitNormalizedMap_edge, ← chartOppositeStrictUnitIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp, chartOppositeCounitEdgePoint_eq]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
