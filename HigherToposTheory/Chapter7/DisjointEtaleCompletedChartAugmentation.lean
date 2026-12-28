module

public import HigherToposTheory.Chapter7.DisjointEtaleChartAugmentationCylinder
import all HigherToposTheory.Chapter7.DisjointEtaleChartAugmentationCylinder
import all HigherToposTheory.Chapter7.DisjointEtaleComponentMapping
public import HigherToposTheory.Chapter7.HypercoverMappingSpaces
import all HigherToposTheory.Chapter7.HypercoverMappingSpaces
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.OriginalRefinementComponents
public import HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter5.CompactFilteredLifts
public import HigherToposTheory.Chapter7.HypercoverDisplayedColimit
public import HigherToposTheory.Chapter7.HypercoverLocalizationCylinder

/-! Transport the literal chart augmentation to the original completed Kan
test diagram along the same strict refinements. -/

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HypercoverIndex HigherToposTheory.CoherentHypercoverIndex
open HigherToposTheory.HoyoisDegreeZero HigherToposTheory.HoyoisLocalizedComparison
open HigherToposTheory.HypercoverExInfinity HigherToposTheory.LocalModelStructure
open HigherToposTheory.HypercoverColimit
open HigherToposTheory.SliceClassification
open HigherToposTheory.HypercoverDisplayedColimit
open SSet.HomotopyCategory (homMk)
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

set_option backward.isDefEq.respectTransparency false

/-- Complete the literal chart-generated hypercovers without changing their
underlying strict refinement arrows. -/
@[expose] def chartCompletion : ChartGeneratedStrict K ⥤
    KanIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K)) where
  obj a := complete a.obj
  map r := r.hom

/-- Restriction of the original completed strict coefficient mapping diagram
to the actual chart-generated covers and their strict refinements. -/
@[expose] def completedChartKanTests (Y : KanCat.{u}) : (ChartGeneratedStrict K)ᵒᵖ ⥤ KanCat.{u} :=
  (chartCompletion K).op ⋙
    underlyingFunctor (mappingDiagram
      (A := ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))
      (constantCoefficient Y.obj))

/-- The affine colimit readback, followed by the original completion unit. -/
@[expose] def chartAffineToCompleted (Y : KanCat.{u}) :
    chartAffineMappingDiagram K Y ⟶ completedChartKanTests K Y where
  app a := ObjectProperty.homMk
    ((colimitMappingIso a.unop.obj.obj.left Y.obj).inv ≫ exInfinityUnit.app _)
  naturality a b r := by
    apply ObjectProperty.hom_ext
    let f := r.unop.hom.hom.left
    have h := completedStrictMapping_refinement (constantCoefficient Y.obj) r.unop.hom
    change (pre (colimMap f)).app Y.obj ≫
        ((colimitMappingIso _ Y.obj).inv ≫ exInfinityUnit.app _) =
      ((colimitMappingIso _ Y.obj).inv ≫ exInfinityUnit.app _) ≫
        ((completedChartKanTests K Y).map r).hom
    rw [← Category.assoc, colimitMappingIso_precomp, Category.assoc, Category.assoc]
    exact congrArg ((colimitMappingIso _ Y.obj).inv ≫ ·)
      ((exInfinityUnit.naturality (simplicialPresheafMappingPrecomp _ f)).trans
        (congrArg (exInfinityUnit.app _ ≫ ·) h.symm))

/-- The chart augmentation, now at the original completed coefficient end of
the bounded comparison. -/
def chartDiscreteToCompleted (Y : KanCat.{u}) :
    discreteMappingDiagram K Y ⟶ completedChartKanTests K Y :=
  chartDiscreteToAffineMapping K Y ≫ chartAffineToCompleted K Y


/-- The actual inclusion of strict chart refinements in the lifted opposite
completed split index. -/
def completedChartRestriction :
    nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ) ⟶
      (SSet.uliftFunctor.{u + 1, u + 1}).obj (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)) :=
  let T := KanIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))
  nerveMap (asSmallLift.{u + 1, u, u + 1} (chartCompletion K).op) ≫
    (nerveAsSmallIso.{u + 1, u, u + 1} Tᵒᵖ).inv ≫
    (SSet.uliftFunctor.{u + 1, u + 1}).map (ordinaryToSimplicialNerve Tᵒᵖ ≫ (simplicialNerveOppositeIso T).inv)

omit [∀ i, IsSepClosed (K i)] in
/-- The completed chart diagram is the literal restriction of the Book's
original split Kan-test diagram, on all simplices of the strict chart nerve. -/
theorem completedChartRestriction_test (Y : KanCat.{u}) :
    completedChartRestriction K ≫ (SSet.uliftFunctor.{u + 1, u + 1}).map (strictDiagram Y) =
      mappingSpaceDiagram (completedChartKanTests K Y) := by
  let T := KanIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))
  let G := mappingDiagram (A := ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))
    (constantCoefficient Y.obj)
  let V := SSet.uliftFunctor.{u + 1, u + 1}
  have hn : (nerveAsSmallIso.{u + 1, u, u + 1} Tᵒᵖ).inv ≫ V.map (nerveMap (underlyingFunctor G)) =
      nerveMap (asSmallLift.{u + 1, u, u + 1} (underlyingFunctor G)) ≫
        (nerveAsSmallIso.{u + 1, u, u + 1} KanCat.{u}).inv := by
    apply (cancel_mono (nerveAsSmallIso.{u + 1, u, u + 1} KanCat.{u}).hom).1
    rw [Category.assoc, nerveAsSmallIso_naturality (underlyingFunctor G), Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hpair : (simplicialNerveOppositeIso T).inv ≫ (simplicialNerveOppositeIso T).hom ≫
      SimplicialNerve.map G = SimplicialNerve.map G :=
    (simplicialNerveOppositeIso T).inv_hom_id_assoc _
  change completedChartRestriction K ≫ (SSet.uliftFunctor.{u + 1, u + 1}).map
      ((simplicialNerveOppositeIso T).hom ≫ SimplicialNerve.map G) = _
  unfold completedChartRestriction
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
  change nerveMap (asSmallLift (chartCompletion K).op) ≫ (nerveAsSmallIso Tᵒᵖ).inv ≫
    V.map (ordinaryToSimplicialNerve Tᵒᵖ ≫ (simplicialNerveOppositeIso T).inv ≫
      (simplicialNerveOppositeIso T).hom ≫ SimplicialNerve.map G) = _
  rw [hpair]
  rw [ordinaryToSimplicialNerve_comp_map G, CategoryTheory.Functor.map_comp,
    ← Category.assoc (nerveAsSmallIso Tᵒᵖ).inv, hn]
  simp only [← Category.assoc, WeakExponentialLimit.nerveMap_comp_nerveMap]
  rfl

theorem chartDiscreteToCompleted_leg (Y : KanCat.{u}) (a : (ChartGeneratedStrict K)ᵒᵖ) :
    ((chartDiscreteToCompleted K Y).app a).hom =
      (pre (chartAffineAugmentation K a.unop.obj a.unop.property)).app Y.obj ≫
        (colimitMappingIso a.unop.obj.obj.left Y.obj).inv ≫ exInfinityUnit.app _ := by
  change (pre ((chartAffineStageAugmentation K).app a.unop)).app Y.obj ≫
      ((colimitMappingIso _ Y.obj).inv ≫ exInfinityUnit.app _) = _
  rw [chartAffineStageAugmentation_app]

omit [∀ i, IsSepClosed (K i)] in
/-- The actual completed precomposition along the original refinement. -/
theorem completedChartKanTests_refinement (Y : KanCat.{u})
    {a b : ChartGeneratedStrict K} (r : b ⟶ a) :
    ((completedChartKanTests K Y).map (Quiver.Hom.op r)).hom =
      exInfinity.map (simplicialPresheafMappingPrecomp (constantCoefficient Y.obj) r.hom.hom.left) :=
  completedStrictMapping_refinement (constantCoefficient Y.obj) r.hom

/-- Both augmentation legs commute with the actual completed native edge
of the same refinement. The equality is on the Kan complexes themselves. -/
theorem chartDiscreteToCompleted_refinement (Y : KanCat.{u})
    {a b : ChartGeneratedStrict K} (r : b ⟶ a) :
    ((chartDiscreteToCompleted K Y).app (op a)).hom ≫
        exInfinity.map (simplicialPresheafMappingPrecomp (constantCoefficient Y.obj) r.hom.hom.left) =
      ((chartDiscreteToCompleted K Y).app (op b)).hom := by
  have h := congrArg (fun f ↦ f.hom) ((chartDiscreteToCompleted K Y).naturality (Quiver.Hom.op r))
  change 𝟙 _ ≫ ((chartDiscreteToCompleted K Y).app (op b)).hom =
    ((chartDiscreteToCompleted K Y).app (op a)).hom ≫
      ((completedChartKanTests K Y).map (Quiver.Hom.op r)).hom at h
  rw [Category.id_comp, completedChartKanTests_refinement] at h
  exact h.symm

theorem chartDiscreteToCompleted_weakEquivalence (Y : KanCat.{u})
    (a : (ChartGeneratedStrict K)ᵒᵖ) :
    simplicialGeometricWeakEquivalences ((chartDiscreteToCompleted K Y).app a).hom := by
  change simplicialGeometricWeakEquivalences
    (((chartDiscreteToAffineMapping K Y).app a).hom ≫
      (colimitMappingIso a.unop.obj.obj.left Y.obj).inv ≫ exInfinityUnit.app _)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (chartDiscreteToAffineMapping_weakEquivalence K Y a)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit _)))

/-- The original augmentation realized on the native split diagram, restricted
to the strict chart nerve. -/
def completedChartAugmentationCylinder (Y : KanCat.{u}) :
    SSet.Homotopy (mappingSpaceDiagram (discreteMappingDiagram K Y))
      (completedChartRestriction K ≫ (SSet.uliftFunctor.{u + 1, u + 1}).map (strictDiagram Y)) :=
  (completedChartRestriction_test K Y).symm ▸ chartMapCylinder (chartDiscreteToCompleted K Y)

theorem completedChartAugmentationCylinder_leg (Y : KanCat.{u})
    (v : (nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)) _⦋0⦌) :
    (homEdge (completedChartAugmentationCylinder K Y) v).edge =
      ULift.up (spacesEdgeOfHom ((chartDiscreteToCompleted K Y).app
        (AsSmall.down.obj (v.obj 0)))).edge := by
  have edgeCast {A B : SSet.{u + 1}} {f g g' : A ⟶ B} (h : g = g')
      (H : SSet.Homotopy f g) (v : A _⦋0⦌) :
      (homEdge (h ▸ H) v).edge = (homEdge H v).edge := by
    cases h
    rfl
  exact (edgeCast (completedChartRestriction_test K Y).symm _ v).trans
    (chartMapCylinder_leg (chartDiscreteToCompleted K Y) v)

/-- The original split cone restricted along the actual completed chart nerve. -/
def completedChartCone
    (q : simplicialRightCone (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)) ⟶
      spaces.{u}) :=
  simplicialRightConeFunctor.map (completedChartRestriction K) ≫
    (uliftJoinStdIso.{u + 1, u + 1} _ ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u + 1}).map q

omit [∀ i, IsSepClosed (K i)] in
theorem completedChartCone_base (Y : KanCat.{u})
    {q : simplicialRightCone (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)) ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = strictDiagram Y) :
    colimitConeDiagram (completedChartCone K q) = completedChartRestriction K ≫
      (SSet.uliftFunctor.{u + 1, u + 1}).map (strictDiagram Y) := by
  change simplicialRightConeDiagram.app _ ≫ (_ ≫ _) = _
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
  let V := SSet.uliftFunctor.{u + 1, u + 1}
  let T := comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)
  let e := uliftJoinStdIso.{u + 1, u + 1} T ⦋0⦌
  have h : simplicialRightConeDiagram.app (V.obj T) ≫ e.inv =
      V.map (simplicialRightConeDiagram.app T) :=
    ((Iso.eq_comp_inv e).2 (uliftJoinStdIso_inl T ⦋0⦌)).symm
  change completedChartRestriction K ≫ simplicialRightConeDiagram.app (V.obj T) ≫ e.inv ≫
    V.map q = _
  rw [← Category.assoc (simplicialRightConeDiagram.app (V.obj T)), h, ← Functor.map_comp]
  exact congrArg (fun F ↦ completedChartRestriction K ≫ V.map F) hq

/-- In the actual native split cocone, the two composites through the chart
augmentation legs are related by the corresponding edge of the discrete test. -/
theorem completedChartAugmentation_coconeSquare (Y : KanCat.{u})
    {q : simplicialRightCone (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)) ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = strictDiagram Y)
    {v w : (nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)) _⦋0⦌} (e : Edge v w) :
    let H := completedChartAugmentationCylinder K Y
    let p := completedChartCone K q
    let l := displayedConeLeg p (completedChartCone_base K Y hq) rfl
    homMk (e.map (mappingSpaceDiagram (discreteMappingDiagram K Y))) ≫ homMk (homEdge H w) ≫
        homMk (l w) = homMk (homEdge H v) ≫ homMk (l v) := by
  let H := completedChartAugmentationCylinder K Y
  let p := completedChartCone K q
  let hbase := completedChartCone_base K Y hq
  have triangle {F : _ ⟶ _} (hp : colimitConeDiagram p = F) :
      homMk (e.map F) ≫ homMk (displayedConeLeg p hp rfl w) =
        homMk (displayedConeLeg p hp rfl v) := by
    subst F
    have hleg (x) : displayedConeLeg p rfl rfl x = colimitConeLeg p x := by
      apply Edge.ext
      rw [colimitConeLeg_edge, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [hleg, hleg]
    exact homMk_map_comp_homMk_colimitConeLeg p e
  change _ ≫ homMk (homEdge H w) ≫ homMk (displayedConeLeg p hbase rfl w) = _
  rw [← Category.assoc, homEdge_naturality H e, Category.assoc, triangle]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
