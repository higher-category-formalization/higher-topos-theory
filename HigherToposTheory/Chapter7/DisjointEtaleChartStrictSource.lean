module

public import HigherToposTheory.Chapter7.DisjointEtaleChartPairingSourceBoundary
import all HigherToposTheory.Chapter7.DisjointEtaleChartPairingSourceBoundary
import all HigherToposTheory.Chapter5.PresentableRepresentability.StrictNerveYoneda
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter7.HypercoverCompletedCoefficientPath
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.DisjointEtaleChartSmallYonedaPoints
public import HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.AdjointMappingSpaceOppositeEvaluation

/-! The coherent source on the original chart obtained from the two
published strict nerve comparisons. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd lift_fst_assoc)
open HigherToposTheory.PresentableRepresentability
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u
set_option backward.isDefEq.respectTransparency false

private abbrev B := EnrichedCat.of SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
private abbrev O := NativeCoherentOpposite.O
private abbrev N := simplicialNerveFunctor.{u + 1}
private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}
private abbrev Z := N.obj B.{u}
private abbrev E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
private abbrev opStrict := (N.obj (O B.{u})).op
private abbrev bKan (x y : B.{u}) : (x ⟶[SSet.{u + 1}] y).KanComplex :=
  (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x y)

private local instance : Z.{u}.Quasicategory := nerve_quasicategory_of_locallyKan _ bKan
private local instance : opStrict.{u}.Quasicategory := by
  let : (N.obj (O B.{u})).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (fun x y ↦ bKan y.unop x.unop)
  exact quasicategory_op

private def toOppositeStrict : Z.{u} ≅ opStrict.{u} :=
  (opFunctorCompOpFunctorIso.app Z.{u}).symm ≪≫
    opFunctor.mapIso (reversedNerveIso B.{u})

private theorem strictSource_label (a : B.{u}) :
    (NativeCoherentOpposite.toOpOpHom B.{u}).comp SSet.{u + 1}
      (reverseKanLabel (presheafLabel (B := O B.{u}) (op a)
        (fun y ↦ bKan a y.unop))) = covariantHomLabel a bKan := by
  rw [← covariantHomLabel_eq_reverse (C := O B.{u}) (fun x y ↦ bKan y.unop x.unop) (op a)]
  refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map,
    NativeCoherentOpposite.toOpOpHom, Category.id_comp]
  rfl

private theorem strictSource_on_nerve (a : B.{u}) :
    U.map toOppositeStrict.{u}.hom ≫
        strictNerveRepresentable (op a : O B.{u}) (fun y ↦ bKan a y.unop) =
      liftedSimplicialNerveMap (covariantHomLabel a bKan) := by
  rw [strictNerveRepresentable, ← Category.assoc, ← Functor.map_comp]
  change U.map (((opFunctorCompOpFunctorIso.app Z.{u}).inv ≫
    opFunctor.map (reversedNerveIso B.{u}).hom) ≫
    (reversedNerveIso (O B.{u})).hom) ≫ _ = _
  rw [Category.assoc, HoyoisTestSpaceNaturality.reversal_double, liftedNerve_precomp, strictSource_label]

private theorem strictSource_vertex (a : B.{u}) :
    toOppositeStrict.{u}.hom.app (op ⦋0⦌) ((coherentNerveVertexEquiv B.{u}).symm a) =
      SSet.opObjEquiv.symm ((coherentNerveVertexEquiv (O B.{u})).symm (op a)) := by
  apply SSet.opObjEquiv.injective
  apply (coherentNerveVertexEquiv (O B.{u})).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let v := (coherentNerveVertexEquiv B.{u}).symm a
  change coherentNerveVertexEquiv (O B.{u})
    ((reversedNerveIso B.{u}).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm v)) = op a
  exact (coherentNerveVertexEquiv_eval _).trans
    (congrArg op ((coherentNerveVertexEquiv_eval v).symm.trans (Equiv.apply_symm_apply _ _)))

private theorem strictSource_printed (a : B.{u}) :
    AreHomotopic (printedCovariantYonedaRestriction ((coherentNerveVertexEquiv B.{u}).symm a))
      (liftedSimplicialNerveMap (covariantHomLabel a bKan)) := by
  let z := (coherentNerveVertexEquiv B.{u}).symm a
  have hp := fullyFaithful_covariantYonedaRestriction toOppositeStrict.{u}.hom
    (categoricalEquivalences.fullyFaithful
      (SimplicialMap.IsCategoricalEquivalence.of_isIso toOppositeStrict.{u}.hom).categoricalEquivalences) z
  change AreHomotopic _ (U.map toOppositeStrict.{u}.hom ≫
    printedCovariantYonedaRestriction (toOppositeStrict.{u}.hom.app (op ⦋0⦌) z)) at hp
  dsimp only [z] at hp
  rw [strictSource_vertex] at hp
  exact hp.trans (((printedCovariantYonedaRestriction_homotopic_strictNerve
    (O B.{u}) (fun x y ↦ bKan y.unop x.unop) (op a)).comp_left
    (U.map toOppositeStrict.{u}.hom)).trans (by rw [strictSource_on_nerve]; exact AreHomotopic.refl _))

private abbrev strictAnchor (I : Type u) : B.{u} :=
  coherentNerveVertexEquiv B.{u} (E.{u}.inv.app (op ⦋0⦌) (chartSmallYonedaSource I))

private abbrev strictVertex (I : Type u) : Z.{u} _⦋0⦌ :=
  (coherentNerveVertexEquiv B.{u}).symm (strictAnchor I)

private theorem strictVertex_image (I : Type u) :
    E.{u}.hom.app (op ⦋0⦌) (strictVertex I) = chartSmallYonedaSource I := by
  dsimp only [strictVertex, strictAnchor]
  rw [Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app E.{u}.inv_hom_id (op ⦋0⦌)) _

private theorem strictDirectSource_label (I : Type u) :
    let a := strictAnchor I
    let v := (coherentNerveVertexEquiv (O B.{u})).symm (op a)
    nerveHomDiagram bKan (SSet.const v) (𝟙 Z.{u}) =
      liftedSimplicialNerveMap (covariantHomLabel a bKan) := by
  dsimp only
  let a := strictAnchor I
  let O' := O B.{u}
  let v := (coherentNerveVertexEquiv O').symm (op a)
  let F := coherentTwoVariableHom B.{u} bKan
  change nerveHomDiagram bKan (SSet.const v) (𝟙 Z.{u}) =
    liftedSimplicialNerveMap ((SimplicialCategoryProduct.pair (constantLabel B.{u} O' (op a))
      (𝟙 B.{u})).comp SSet.{u + 1} F)
  rw [← liftedProductNerveLabel_atSource F (op a)]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨q⟩
  change (SimplicialCategoryProduct.pair ((SSet.const v : Z.{u} ⟶ _).app n q) q).comp _ F =
    (liftedProductNerveLabel F).app n (ULift.up ((SSet.const v : Z.{u} ⟶ _).app n q), ULift.up q)
  rw [liftedProductNerveLabel_simplex]

private theorem strictDirectSource_counit (I : Type u) :
    AreHomotopic
      (mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm (strictVertex I))) (𝟙 Z.{u}))
      (liftedSimplicialNerveMap (covariantHomLabel (strictAnchor I) bKan)) := by
  let a : Z.{u} ⟶ Z.{u}.op := SSet.const (SSet.opObjEquiv.symm (strictVertex I))
  have h := (HoyoisTestSpaceNaturality.printedHom_areHomotopic_strictNerveHom B.{u} bKan).comp_left
    (U.map (lift a (𝟙 Z.{u})))
  rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram, lift_fst, lift_snd,
    map_nerveHomDiagram, lift_fst_assoc, lift_snd] at h
  dsimp only [a] at h
  rw [SSet.const_comp] at h
  have hv :
      (reversedNerveIso B.{u}).hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (strictVertex I)) =
        (coherentNerveVertexEquiv (O B.{u})).symm (op (strictAnchor I)) := by
    apply (Equiv.eq_symm_apply _).2
    exact (coherentNerveVertexEquiv_eval _).trans
      (congrArg op ((coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _)))
  rwa [hv, strictDirectSource_label] at h

private abbrev directClassifierSource (I : Type u) : U.obj spaces.{u} ⟶ spaces.{u + 1} :=
  mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm (chartSmallYonedaSource I))) (𝟙 spaces.{u})

private theorem strictDirectSource_changeClassifier (I : Type u) :
    AreHomotopic
      (mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm (strictVertex I))) (𝟙 Z.{u}))
      (U.map E.{u}.hom ≫ directClassifierSource I) := by
  let f : Z.{u} ⟶ spaces.{u} := E.{u}.hom
  let j := realizationSingularFunctor f
  let V := (cgRealizationEnrichmentFunctor.{u + 1} ⋙ cgSingularEnrichmentFunctor.{u + 1}).mapIso
    (coherentRealization.mapIso E.{u})
  have hj (x y : realizationSingularCategory Z.{u}) :
      simplicialGeometricWeakEquivalences (j.map x y) := by
    let : IsIso (j.map x y) := EndpointChain.homMap_isIso V x y
    exact simplicialGeometricWeakEquivalences.of_isIso _
  let a : Z.{u} ⟶ Z.{u}.op := SSet.const (SSet.opObjEquiv.symm (strictVertex I))
  let s := realizationSingularNerveUnit Z.{u}
  have h := HoyoisTestSpaceNaturality.nerveHomDiagram_areHomotopic_of_geometric
    (realizationSingularCategory_kanComplex Z.{u})
    (realizationSingularCategory_kanComplex spaces.{u}) j hj (a ≫ opFunctor.map s) s
  change AreHomotopic (mappingSpaceDiagram a (𝟙 Z.{u}))
    (nerveHomDiagram _ ((a ≫ oppositeNerveUnit Z.{u}) ≫ N.map (NativeCoherentOpposite.opHom j))
      (s ≫ N.map j)) at h
  have h₁ : (a ≫ oppositeNerveUnit Z.{u}) ≫ N.map (NativeCoherentOpposite.opHom j) =
      (a ≫ opFunctor.map f) ≫ oppositeNerveUnit spaces.{u} :=
    (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) (oppositeNerveUnit_naturality f).symm).trans (Category.assoc _ _ _).symm)
  have h₂ : s ≫ N.map j = f ≫ realizationSingularNerveUnit spaces.{u} :=
    (realizationSingularNerveUnit_naturality f).symm
  rw [h₁, h₂] at h
  change AreHomotopic _ (mappingSpaceDiagram (a ≫ opFunctor.map f) f) at h
  dsimp only [a] at h
  rw [SSet.const_comp] at h
  change AreHomotopic _ (mappingSpaceDiagram
    (SSet.const (SSet.opObjEquiv.symm (E.{u}.hom.app (op ⦋0⦌) (strictVertex I)))) f) at h
  rw [strictVertex_image] at h
  simpa only [directClassifierSource, map_mappingSpaceDiagram, SSet.comp_const, Category.comp_id] using h

private theorem chartPrintedSource_areHomotopic_direct (I : Type u) :
    AreHomotopic (printedCovariantYonedaRestriction (chartSmallYonedaSource I))
      (directClassifierSource I) := by
  let f : Z.{u} ⟶ spaces.{u} := E.{u}.hom
  let : IsIso f := (E.{u}).isIso_hom
  have hp := fullyFaithful_covariantYonedaRestriction f
    (categoricalEquivalences.fullyFaithful
      (SimplicialMap.IsCategoricalEquivalence.of_isIso f).categoricalEquivalences) (strictVertex I)
  change AreHomotopic _ (U.map E.{u}.hom ≫
    printedCovariantYonedaRestriction (E.{u}.hom.app (op ⦋0⦌) (strictVertex I))) at hp
  rw [strictVertex_image] at hp
  have h := hp.symm.trans ((strictSource_printed (strictAnchor I)).trans
    ((strictDirectSource_counit I).symm.trans (strictDirectSource_changeClassifier I)))
  have hc := h.comp_left (U.map E.{u}.inv)
  have he : U.map E.{u}.inv ≫ U.map E.{u}.hom = 𝟙 _ := (U.mapIso E.{u}).inv_hom_id
  rwa [← Category.assoc, ← Category.assoc, he, Category.id_comp, Category.id_comp] at hc

/-- The actual literal small Yoneda source and the original direct singular
source have equivalent coherent diagrams on the original test family. -/
theorem chartPairedSourceComparison_nonempty (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) : Nonempty (ChartPairedSourceComparison I b) := by
  have hh := ((chartSmallYonedaLift_corepresented (chartSmallYonedaSource I)).trans
    (chartPrintedSource_areHomotopic_direct I)).comp_left (U.map b)
  have hl : U.map b ≫ chartSmallYonedaLift (chartSmallYonedaSource I) =
      chartPairedLiteralSource I b := by
    rw [chartSmallYonedaLift, chartPairedLiteralSource, Functor.map_comp, Category.assoc]
  have hr : U.map b ≫ directClassifierSource I = chartPairedSingularSource I b := by
    rw [directClassifierSource, chartPairedSingularSource, map_mappingSpaceDiagram,
      SSet.comp_const, Category.comp_id, chartPointDiagram, SSet.const_comp]
    rfl
  rw [hl, hr] at hh
  exact hh

/-- At the original chart test, the strict source comparison composes
with the exact Book chart unit and the literal lifted target. -/
theorem chartPairedCompleteComparison_nonempty (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) :
    Nonempty (chartSectionDiagramObject (chartPairedLiteralSource I b) ≅
      chartSectionDiagramObject (chartLiftedSectionDiagram I b)) :=
  (chartPairedSourceComparison_nonempty I b).map (chartPairedCompleteComparison I b)

/-- At each original test vertex every literal small Yoneda point is the
class of an original edge. Thus the edge evaluation of the chosen
coherent source comparison determines its full point specification. -/
theorem chartPairedSourceEvaluationSpec_iff_edge (I : Type u) {K : SSet.{u + 1}}
    (b : K ⟶ spaces.{u}) (s : ChartPairedSourceComparison I b) :
    ChartPairedSourceEvaluationSpec I b s ↔
      ∀ (k : K _⦋0⦌) (e : Edge (chartSmallYonedaSource I) (b.app (op ⦋0⦌) k)),
        chartLiftedPointEquiv _ (chartSmallYonedaEdgeClass e) ≫
          (chartPairedSourceEvaluation I b s k).hom =
            chartSingularKanPoint _ _ (singularMappingEdgeClass e) := by
  refine ⟨chartPairedSourceEvaluation_edge I b s, ?_⟩
  intro h
  unfold ChartPairedSourceEvaluationSpec
  intro k
  dsimp only
  intro c
  let x := chartSmallYonedaSource I
  let y := b.app (op ⦋0⦌) k
  let E := chartSmallYonedaClassEquiv x y
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (E c)
  change Edge x y at e
  have hc : c = chartSmallYonedaEdgeClass e :=
    (Equiv.symm_apply_apply E c).symm.trans
      ((congrArg E.symm he.symm).trans (chartSmallYonedaClassEquiv_symm_edge e))
  rw [hc, chartSmallYonedaToSingularPoints_edge]
  exact h k e


open LeanFormalizations.Quasicategories.RightMappingComparison (vertex homMap realizedHomMap)

local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso

/-- The strict enriched Kan presentation of the chart's space classifier. -/
abbrev chartStrictKanEnrichment :=
  EnrichedCat.of SSet.{u + 1} (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})

/-- The original vertex transported back along the strict classifier isomorphism. -/
abbrev chartStrictVertexOf (y : spaces.{u} _⦋0⦌) :
    (simplicialNerveFunctor.obj chartStrictKanEnrichment.{u}) _⦋0⦌ :=
  (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋0⦌) y

/-- The actual inverse classifier applied to an original chart edge. -/
def chartStrictSourceEdge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    Edge (chartStrictVertexOf (chartSmallYonedaSource I)) (chartStrictVertexOf y) :=
  e.map E.{u}.inv

private theorem strictClassifierRealizedHom_isIso (I : Type u) (y : spaces.{u} _⦋0⦌) :
    IsIso (realizedHomMap R rv E.{u}.inv
      (x := chartSmallYonedaSource I) (y := y) rfl rfl) := by
  let x := vertex R rv (chartSmallYonedaSource I)
  let z := vertex R rv y
  let e := R.mapIso E.{u}.symm
  let : IsIso ((R.map E.{u}.inv).map x z) := EndpointChain.homMap_isIso e x z
  unfold realizedHomMap homMap
  infer_instance

private theorem strictCounitHom_geometric (x y : Z.{u} _⦋0⦌) :
    simplicialGeometricWeakEquivalences (counitHom (C := B.{u}) (x := x) (y := y)) := by
  let : ∀ x y : B.{u}, (x ⟶[SSet.{u + 1}] y).KanComplex := bKan
  let x' := vertex R rv x
  let y' := vertex R rv y
  have hc := HoyoisTestSpaceNaturality.geom_coherentCounit B.{u} x' y'
  change simplicialGeometricWeakEquivalences
    ((coherentRealizationAdjunction.counit.app B.{u}).map x' y' ≫ _)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hc
    (simplicialGeometricWeakEquivalences.of_isIso _)

/-- The original chart's direct geometric Hom read through the inverse
classifier and the strict coherent nerve counit, with its actual endpoints. -/
def chartStrictDirectCounitIso (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (Q).obj (chartSingularMappingKan (chartSmallYonedaSource I) y).obj ≅
      (Q).obj (coherentNerveVertexEquiv chartStrictKanEnrichment.{u} (chartStrictVertexOf (chartSmallYonedaSource I)) ⟶[SSet.{u + 1}]
        coherentNerveVertexEquiv chartStrictKanEnrichment.{u} (chartStrictVertexOf y)) := by
  let x := chartSmallYonedaSource I
  let : IsIso (realizedHomMap R rv E.{u}.inv (x := x) (y := y) rfl rfl) :=
    strictClassifierRealizedHom_isIso I y
  let h := counitHom (C := B.{u}) (x := chartStrictVertexOf x) (y := chartStrictVertexOf y)
  let : IsIso ((Q).map h) := Localization.inverts Q simplicialGeometricWeakEquivalences h
    (strictCounitHom_geometric (chartStrictVertexOf x) (chartStrictVertexOf y))
  exact (singularMappingSpaceIso x y).symm ≪≫
    (Q).mapIso (asIso (realizedHomMap R rv E.{u}.inv (x := x) (y := y) rfl rfl)) ≪≫
    asIso ((Q).map h)

/-- The canonical edge of the chart is sent to that edge's original strict
enriched point by the classifier transport and counit. -/
theorem chartStrictDirectCounitIso_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass e ≫ (chartStrictDirectCounitIso I y).hom =
      Functor.LaxMonoidal.ε Q ≫ (Q).map (coherentNerveEdgePoint (chartStrictSourceEdge I e)) := by
  rw [singularMappingEdgeClass_eq]
  simp only [chartStrictDirectCounitIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  change homotopyEnrichmentEdge e ≫ homotopyHomMap E.{u}.inv rfl rfl ≫ _ = _
  rw [← Category.assoc, homotopyEnrichmentEdge_map]
  exact edgePoint_counit (chartStrictSourceEdge I e)

/-- After the given geometric opposite comparison, the reversed original
edge has that same strict enriched point. -/
theorem chartStrictOppositeCounitIso_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass (opEdge e) ≫
      (singularMappingSpaceOppositeIso (chartSmallYonedaSource I) y).hom ≫
        (chartStrictDirectCounitIso I y).hom =
      Functor.LaxMonoidal.ε Q ≫ (Q).map (coherentNerveEdgePoint (chartStrictSourceEdge I e)) := by
  rw [← Category.assoc, singularMappingSpaceOppositeIso_edge, chartStrictDirectCounitIso_edge]

private abbrev strictChartCounitFunctor :
    coherentRealization.obj spaces.{u} ⟶ B.{u} :=
  R.map E.{u}.inv ≫ coherentRealizationAdjunction.counit.app B.{u}

private abbrev strictChartSingularFunctor :=
  (cgRealizationEnrichmentFunctor.{u + 1} ⋙ cgSingularEnrichmentFunctor.{u + 1}).map
    strictChartCounitFunctor.{u}

/-- The original test vertex under the strict Kan presentation. -/
abbrev chartStrictObject (y : spaces.{u} _⦋0⦌) : chartStrictKanEnrichment.{u} :=
  coherentNerveVertexEquiv chartStrictKanEnrichment.{u} (chartStrictVertexOf y)

/-- The singular model of the same strict Kan object. -/
abbrev chartStrictSingularObject (y : spaces.{u} _⦋0⦌) :=
  (cgEnrichmentAdjunction.unit.app chartStrictKanEnrichment.{u}).obj (chartStrictObject y)

private theorem strictChartCounitFunctor_obj (y : spaces.{u} _⦋0⦌) :
    strictChartCounitFunctor.{u}.obj (vertex R rv y) = chartStrictObject y :=
  (congrArg (coherentRealizationAdjunction.counit.app B.{u}).obj
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map R rv E.{u}.inv y)).trans
      (coherentNerveVertexEquiv_apply (chartStrictVertexOf y)).symm

private theorem strictChartSingularFunctor_obj (y : spaces.{u} _⦋0⦌) :
    strictChartSingularFunctor.{u}.obj (printedYonedaObject y) = chartStrictSingularObject y := by
  let I := cgEnrichmentAdjunction.unit
  have h := congrArg (fun f : (R.obj spaces.{u}) ⟶ _ ↦ f.obj (vertex R rv y))
    (I.naturality strictChartCounitFunctor.{u}).symm
  exact h.trans (congrArg (I.app B.{u}).obj (strictChartCounitFunctor_obj y))

/-- The underlying Hom map of the classifier action followed by the
strict nerve counit, after singular enrichment. -/
def chartStrictSingularCounitMap (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (chartSingularMappingKan (chartSmallYonedaSource I) y).obj ⟶
      (chartStrictSingularObject (chartSmallYonedaSource I) ⟶[SSet.{u + 1}] chartStrictSingularObject y) :=
  homMap strictChartSingularFunctor.{u}
    (strictChartSingularFunctor_obj (chartSmallYonedaSource I)) (strictChartSingularFunctor_obj y)

private theorem chartStrictSingularCounitMap_unit (I : Type u) (y : spaces.{u} _⦋0⦌) :
    let x := chartSmallYonedaSource I
    (realizationSingularUnit spaces.{u}).map (vertex R rv x) (vertex R rv y) ≫
        chartStrictSingularCounitMap I y =
      realizedHomMap R rv E.{u}.inv (x := x) (y := y) rfl rfl ≫
        counitHom (C := B.{u}) (x := chartStrictVertexOf x) (y := chartStrictVertexOf y) ≫
          (cgEnrichmentAdjunction.unit.app B.{u}).map (chartStrictObject x) (chartStrictObject y) := by
  intro x
  let U₀ := realizationSingularUnit spaces.{u}
  let U₁ := cgEnrichmentAdjunction.unit.app B.{u}
  let F := strictChartCounitFunctor.{u}
  let J := strictChartSingularFunctor.{u}
  have hNat : U₀.comp SSet.{u + 1} J = F.comp SSet.{u + 1} U₁ :=
    (cgEnrichmentAdjunction.unit.naturality F).symm
  have hL := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp hNat
    (a := vertex R rv x) (b := vertex R rv y) rfl rfl
    (strictChartSingularFunctor_obj x) (strictChartSingularFunctor_obj y)
    (congrArg U₁.obj (strictChartCounitFunctor_obj x))
    (congrArg U₁.obj (strictChartCounitFunctor_obj y))
  have hR := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
    (F := F) (G := U₁) rfl (strictChartCounitFunctor_obj x) (strictChartCounitFunctor_obj y)
    (show U₁.obj (chartStrictObject x) = chartStrictSingularObject x from rfl)
    (show U₁.obj (chartStrictObject y) = chartStrictSingularObject y from rfl)
    (congrArg U₁.obj (strictChartCounitFunctor_obj x))
    (congrArg U₁.obj (strictChartCounitFunctor_obj y))
  have hF := LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp
    (F := R.map E.{u}.inv) (G := coherentRealizationAdjunction.counit.app B.{u}) rfl
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map R rv E.{u}.inv x)
    (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map R rv E.{u}.inv y)
    (coherentNerveVertexEquiv_apply (chartStrictVertexOf x)).symm
    (coherentNerveVertexEquiv_apply (chartStrictVertexOf y)).symm
    (strictChartCounitFunctor_obj x) (strictChartCounitFunctor_obj y)
  have h₀ : homMap U₀ (a := vertex R rv x) (b := vertex R rv y) rfl rfl =
      U₀.map (vertex R rv x) (vertex R rv y) := by
    simp only [homMap, eqToHom_refl, Category.comp_id]
  have h₁ : homMap U₁ (a := chartStrictObject x) (b := chartStrictObject y) rfl rfl =
      U₁.map (chartStrictObject x) (chartStrictObject y) := by
    simp only [homMap, eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, show realizedHomMap R rv E.{u}.inv (x := x) (y := y) rfl rfl ≫
      counitHom (C := B.{u}) (x := chartStrictVertexOf x) (y := chartStrictVertexOf y) =
      homMap F (strictChartCounitFunctor_obj x) (strictChartCounitFunctor_obj y) from hF]
  rw [← h₀, ← h₁, hR]
  exact hL

/-- Cancel the original singular comparison in the counit square.
The geometric map of the two strict direct transport steps agrees with
the inverse-classifier counit read followed by the strict singular unit. -/
theorem chartStrictSingularCounitMap_eq (I : Type u) (y : spaces.{u} _⦋0⦌) :
    (Q).map (chartStrictSingularCounitMap I y) =
      (chartStrictDirectCounitIso I y).hom ≫
        (Q).map ((cgEnrichmentAdjunction.unit.app chartStrictKanEnrichment.{u}).map
          (chartStrictObject (chartSmallYonedaSource I)) (chartStrictObject y)) := by
  have hu := congrArg (Q).map (chartStrictSingularCounitMap_unit I y)
  simp only [Functor.map_comp] at hu
  apply (cancel_epi (singularMappingSpaceIso (chartSmallYonedaSource I) y).hom).1
  simp only [chartStrictDirectCounitIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [Iso.hom_inv_id_assoc, singularMappingSpaceIso_hom]
  exact hu

/-- In the actual counit Hom map, the original edge goes to the strict
nerve edge followed by the strict singular unit. -/
theorem chartStrictSingularCounitMap_edge (I : Type u) {y : spaces.{u} _⦋0⦌}
    (e : Edge (chartSmallYonedaSource I) y) :
    singularMappingEdgeClass e ≫ (Q).map (chartStrictSingularCounitMap I y) =
      Functor.LaxMonoidal.ε Q ≫ (Q).map (coherentNerveEdgePoint (chartStrictSourceEdge I e)) ≫
        (Q).map ((cgEnrichmentAdjunction.unit.app chartStrictKanEnrichment.{u}).map
          (chartStrictObject (chartSmallYonedaSource I)) (chartStrictObject y)) := by
  rw [chartStrictSingularCounitMap_eq, ← Category.assoc, chartStrictDirectCounitIso_edge, Category.assoc]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
