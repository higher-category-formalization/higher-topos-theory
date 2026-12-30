module

import all HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter5.AdjointMappingSpaceComponents
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import all HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import all HigherToposTheory.Chapter5.FreeCocompletionCriterion
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter6.EtalePropositionComplete
import all HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import all HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction
import all HigherToposTheory.Chapter6.SquareCorners
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import all HigherToposTheory.Chapter7.SpacesConnectivityInduction
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter4.GeometricUniverseLift

section
/-!
# The represented projection in HTT 6.3.5.25, pp. 630–631

Fix the comparison for the two-variable Yoneda map before evaluating it.
The first variable gives restriction by the slice projection. The second
carries the identity to the given geometric morphism. Both comparisons use
the same isomorphism at (X,Y), including after passing to inverse-image cores.
-/

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
variable {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u+1} Y X) (U : X _⦋0⦌)

/-- One comparison in both variables, before evaluating either of the two edges. -/
private theorem joint :
    AreHomotopic (SSet.uliftFunctor.{u+3,u+2}.map (uncurry (locallySmallYonedaEmbedding
      (LTop.{u} : SSet.{u+2}) isLocallySmallQuasicategory_LTop)) ≫ spacesValueUniverseLift.{u+1})
      (printedYonedaMap (LTop.{u} : SSet.{u+2})) := by
  have h := areHomotopic_uncurry
    (isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding (LTop.{u} : SSet.{u+2}) isLocallySmallQuasicategory_LTop)
  rw [presheavesValueLift, ← Category.assoc, uncurry_natural_right,
    uncurry_map_simplicialULiftExpComparison, printedYonedaEmbedding, uncurry_curry,
    Category.assoc] at h
  have h' := h.comp_left (Functor.OplaxMonoidal.δ SSet.uliftFunctor.{u+3,u+2} (LTop.{u} : SSet.{u+2}).op (LTop.{u} : SSet.{u+2}))
  simpa only [← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp] using h'

private abbrev rho (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌) :=
  ((directProjection f.targetTopos U).map lTopSheaves.{u}.ι).map (evalAtVertex v spaces.{u+1})

private theorem rho_eq (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌) :
    (rho f U v).edge = (uncurry (locallySmallYonedaEmbedding (LTop.{u} : SSet.{u+2}) isLocallySmallQuasicategory_LTop)).app (op ⦋1⦌)
      ((opEdge (sliceLTopEdge f U)).edge, (LTop.{u} : SSet.{u+2}).σ 0 v) := by
  have h := congrArg (fun a ↦ SSet.yonedaEquiv (a ≫ evalAtVertex v spaces.{u+1}))
    (directProjection_eq f.targetTopos U)
  dsimp only at h
  rw [LTopRepresentableSheaves.family, Category.assoc (opEdgeMap _), comp_evalAtVertex (e := flipFamily _), flipFamily,
    uncurry_curry, ← yonedaEquiv_symm_lTopEdge_eq, presheaves.opEdgeMap_edge,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  refine h.trans ?_
  rw [← presheaves.const_app_eq_σ v (opEdge (sliceLTopEdge f U)).edge]
  rfl

private theorem act_eq {v : (LTop.{u} : SSet.{u+2}) _⦋0⦌} (e : Edge (lTopVertexOf f.targetTopos) v) :
    (pointAction (toSheaves.app (op ⦋0⦌) (rTopVertexOf f.targetTopos)).val e).edge =
    (uncurry (locallySmallYonedaEmbedding (LTop.{u} : SSet.{u+2}) isLocallySmallQuasicategory_LTop)).app
      (op ⦋1⦌) ((LTop.{u} : SSet.{u+2}).op.σ 0 (opObjEquiv.symm (lTopVertexOf f.targetTopos)), e.edge) := by
  let z := rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf f.targetTopos)
  change ((functionSpaceVertexEquiv _ _).symm (LTopRepresentableSheaves.family.app (op ⦋0⦌) z)).app
    (op ⦋1⦌) e.edge = _
  have hz : z = opObjEquiv.symm (lTopVertexOf f.targetTopos) :=
    opObjEquiv.eq_symm_apply.mpr (representedIndex f.targetTopos)
  rw [← flipFamily_eval, LTopRepresentableSheaves.family, flipFamily_flipFamily, comp_evalAtVertex,
    ← hz, ← presheaves.const_app_eq_σ z e.edge]
  rfl


private abbrev plainLift :=
  SSet.uliftFunctor.{u+2,u+1}.map
    (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}).inv ≫
    liftedSimplicialNerveMap rawKanLift.{u}

private abbrev upKan (K : KanCat.{u}) : KanCat.{u+1} :=
  rawKanLift.obj K

private abbrev upMap {K M : KanCat.{u}} (g : K ⟶ M) : upKan K ⟶ upKan M :=
  ObjectProperty.homMk (SSet.uliftFunctor.{u+1,u}.map g.hom)

private theorem plainLift_edge {K M : KanCat.{u}} (g : K ⟶ M) :
    plainLift.app (op ⦋1⦌) (ULift.up (spacesEdgeOfHom g).edge) =
      (spacesEdgeOfHom (upMap g)).edge := by
  let D := simplicialEnrichmentULift.{u,u+1} KanCat.{u}
  let p := SSet.unitHomEquiv _ (eHomEquiv SSet.{u} g)
  let i := simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}
  let e := (coherentNerveEdgeEquiv (C := D) K M).symm (ULift.up p)
  have h : i.inv.app (op ⦋1⦌) (spacesEdgeOfHom g).edge = SSet.yonedaEquiv e.val := by
    have he : e.val ≫ i.hom = SSet.yonedaEquiv.symm (spacesEdgeOfHom g).edge :=
      ordinaryIntervalEdge_lift g
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, ← he, Category.assoc, i.hom_inv_id, Category.comp_id]
  change (liftedSimplicialNerveMap rawKanLift).app (op ⦋1⦌)
    (ULift.up (i.inv.app (op ⦋1⦌) (spacesEdgeOfHom g).edge)) = _
  rw [h, liftedSimplicialNerveMap_edge]
  have hp : coherentNerveEdgeEquiv (C := D) K M e = ULift.up p := Equiv.apply_symm_apply _ _
  rw [hp]
  congr 2
  apply (eHomEquiv SSet.{u+1}).injective
  apply (SSet.unitHomEquiv _).injective
  rw [kanHomOfVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact simplicialULiftExpComparison_vertex g.hom

private theorem jointPlain :
    AreHomotopic (SSet.uliftFunctor.{u+3,u+2}.map (uncurry (locallySmallYonedaEmbedding
      (LTop.{u} : SSet.{u+2}) isLocallySmallQuasicategory_LTop)) ≫ plainLift)
      (printedYonedaMap (LTop.{u} : SSet.{u+2})) := by
  exact ((areHomotopic_rawKanLift_kanValueUniverseLift.comp_left
    (SSet.uliftFunctor.{u+3,u+2}.map
      (simplicialNerveEnrichmentULiftIso.{u+1,u+2} KanCat.{u+1}).inv)).comp_left _).trans joint

local notation "Q" => toKanHomotopyCategory
local notation "mk₀" => SSet.HomotopyCategory.mk

private def fromSpaceIso {K M : KanCat.{u}}
    (i : mk₀ (spaces.ofKan K) ≅ mk₀ (spaces.ofKan M)) :
    (Q).obj K.obj ≅ (Q).obj M.obj := by
  let a := (exists_edge_of_homotopyCategory_hom i.hom).choose
  have ha : homMk (spacesEdgeOfHom (spacesHom a)) = i.hom := by
    rw [spacesEdgeOfHom_spacesHom]
    exact (exists_edge_of_homotopyCategory_hom i.hom).choose_spec
  have hi : IsIso (homMk (spacesEdgeOfHom (spacesHom a))) := ha.symm ▸ inferInstanceAs (IsIso i.hom)
  have := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
    ((LocalModelStructure.isIso_homMk_spacesEdgeOfHom_iff _).mp hi)
  exact asIso ((Q).map (spacesHom a).hom)

private theorem fromSpaceIso_natural {K M K' M' : KanCat.{u}}
    (i : mk₀ (spaces.ofKan K) ≅ mk₀ (spaces.ofKan K'))
    (j : mk₀ (spaces.ofKan M) ≅ mk₀ (spaces.ofKan M'))
    (a : K ⟶ M) (b : K' ⟶ M')
    (h : homMk (spacesEdgeOfHom a) ≫ j.hom = i.hom ≫ homMk (spacesEdgeOfHom b)) :
    (Q).map a.hom ≫ (fromSpaceIso j).hom = (fromSpaceIso i).hom ≫ (Q).map b.hom := by
  let r := (exists_edge_of_homotopyCategory_hom i.hom).choose
  let s := (exists_edge_of_homotopyCategory_hom j.hom).choose
  change (Q).map a.hom ≫ (Q).map (spacesHom s).hom = (Q).map (spacesHom r).hom ≫ (Q).map b.hom
  have : M'.obj.KanComplex := M'.property
  rw [← Functor.map_comp, ← Functor.map_comp, toKanHomotopyCategory_map_eq_iff_homotopy]
  apply (homMk_spacesEdgeOfHom_eq_iff_homotopy (a ≫ spacesHom s) (spacesHom r ≫ b)).mp
  rw [homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp, spacesEdgeOfHom_spacesHom,
    spacesEdgeOfHom_spacesHom, show homMk r = i.hom from (exists_edge_of_homotopyCategory_hom i.hom).choose_spec,
    show homMk s = j.hom from (exists_edge_of_homotopyCategory_hom j.hom).choose_spec]
  exact h

private def atIso {D : SSet.{u+1}} {P R : D ⟶ spaces.{u}}
    (i : mapHomotopyCategory P ≅ mapHomotopyCategory R) (x : D _⦋0⦌)
    {k m : spaces.{u} _⦋0⦌} (h : P.app (op ⦋0⦌) x = k) (g : R.app (op ⦋0⦌) x = m) :
    mk₀ k ≅ mk₀ m :=
  eqToIso (congrArg mk₀ h.symm) ≪≫ i.app (mk₀ x) ≪≫ eqToIso (congrArg mk₀ g)

private theorem atIso_square {D : SSet.{u+1}} {P R : D ⟶ spaces.{u}}
    (i : mapHomotopyCategory P ≅ mapHomotopyCategory R)
    {x y : D _⦋0⦌} (e : Edge x y) {k m k' m' : spaces.{u} _⦋0⦌}
    (a : Edge k m) (b : Edge k' m')
    (ha : (e.map P).edge = a.edge) (hb : (e.map R).edge = b.edge)
    (s : P.app (op ⦋0⦌) x = k) (s' : R.app (op ⦋0⦌) x = k')
    (t : P.app (op ⦋0⦌) y = m) (t' : R.app (op ⦋0⦌) y = m') :
    homMk a ≫ (atIso i y t t').hom = (atIso i x s s').hom ≫ homMk b := by
  subst k m k' m'
  rw [← Edge.ext ha, ← Edge.ext hb]
  simpa only [Iso.app_hom, atIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id, mapHomotopyCategory_map_homMk] using! i.hom.naturality (homMk e)

private abbrev preRS {C : SSet.{u}} {x a : C _⦋0⦌} (g : Edge x a) (v : C _⦋0⦌) :
    presheaves.homSpace a v ⟶ presheaves.homSpace x v :=
  ObjectProperty.homMk (precomposeVertex (singularEdgePoint g) (printedYonedaObject v))

private abbrev postRS {C : SSet.{u}} {x v : C _⦋0⦌} (e : Edge x v) :
    presheaves.homSpace x x ⟶ presheaves.homSpace x v :=
  ObjectProperty.homMk ((ρ_ _).inv ≫ _ ◁ singularEdgePoint e ≫
    eComp SSet.{u} (printedYonedaObject x) (printedYonedaObject x) (printedYonedaObject v))

private theorem printed_pre {C : SSet.{u}} {x a : C _⦋0⦌} (g : Edge x a) (v : C _⦋0⦌) :
    (printedYonedaMap C).app (op ⦋1⦌) (ULift.up ((opEdge g).edge, C.σ 0 v)) =
      (spacesEdgeOfHom (preRS g v)).edge := by
  refine Eq.trans ?_ (presheaves.restrictionEdge_yoneda v g)
  change _ = (printedYonedaPresheaf v).app (op ⦋1⦌) (ULift.up (opEdge g).edge)
  rw [printedYonedaPresheaf_eq_restriction, ← presheaves.const_app_eq_σ v (opEdge g).edge]
  change _ = (printedYonedaMap C).app (op ⦋1⦌) ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u}
    C.op C).app (op ⦋1⦌) (_, _))
  rw [liftedProduct_apply]
  rfl

private theorem printed_post {C : SSet.{u}} {x v : C _⦋0⦌} (e : Edge x v) :
    (printedYonedaMap C).app (op ⦋1⦌) (ULift.up (C.op.σ 0 (opObjEquiv.symm x), e.edge)) =
      (spacesEdgeOfHom (postRS e)).edge := by
  refine Eq.trans ?_ (presheaves.valueEdge_yoneda x e)
  change _ = (printedYonedaEmbedding C ≫ evalAtVertex (printedYonedaEvaluationVertex x)
    spaces.{u}).app (op ⦋1⦌) (ULift.up e.edge)
  rw [comp_evalAtVertex, printedYonedaEmbedding, uncurry_curry,
    ← presheaves.const_app_eq_σ (opObjEquiv.symm x) e.edge]
  change _ = (printedYonedaMap C).app (op ⦋1⦌) ((Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u}
    C.op C).app (op ⦋1⦌) (_, _))
  rw [liftedProduct_apply]
  rfl

private def paired {C D : SSet.{u}} {x y : C _⦋0⦌} {v w : D _⦋0⦌}
    (e : Edge x y) (d : Edge v w) : Edge (X := C ⊗ D) (x,v) (y,w) :=
  Edge.mk (X := C ⊗ D) (e.edge, d.edge) (Prod.ext e.src_eq d.src_eq) (Prod.ext e.tgt_eq d.tgt_eq)

private theorem plain_actual {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    plainLift.app (op ⦋1⦌) (ULift.up e.edge) =
      (spacesEdgeOfHom (upMap (spacesHom e))).edge := by
  rw [← plainLift_edge, presheaves.spacesEdgeOfHom_spacesHom_edge]

private abbrev acted {v : (LTop.{u} : SSet.{u+2}) _⦋0⦌} (e : Edge (lTopVertexOf f.targetTopos) v) :=
  pointAction (toSheaves.app (op ⦋0⦌) (rTopVertexOf f.targetTopos)).val e


open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map homMap homMap_comp)
local notation "R" => coherentRealization
local notation "rv" => coherentRealizationObjectsIso
private abbrev nativeFunctor :=
  (R).map lTopNerveIso.{u}.inv ≫ coherentRealizationAdjunction.counit.app lTopSimplicial.{u}

private theorem nativeObj (x : LTopStrict.{u}) :
    nativeFunctor.obj (vertex R rv (lTopVertex x)) = x := by
  change (coherentRealizationAdjunction.counit.app lTopSimplicial.{u}).obj
    (((R).map lTopNerveIso.inv).obj _) = _
  rw [vertex_map, lTopVertex, Iso.hom_inv_id_app_apply, ← coherentNerveVertexEquiv_apply]
  exact coherentNerveVertexEquiv_eval (C := lTopSimplicial.{u}) _

private abbrev nativeMap (x y : LTopStrict.{u}) :=
  homMap nativeFunctor (nativeObj x) (nativeObj y)

private theorem nativePoint {x y : LTopStrict.{u}} (g : x ⟶ y) :
    realizedEdgePoint (nerveIsoEdge lTopNerveIso g) ≫ nativeMap x y = eHomEquiv SSet.{u+2} g := by
  let e := nerveIsoEdge lTopNerveIso g
  let t := SSet.yonedaEquiv.symm e.edge
  let F := (R).map t ≫ nativeFunctor
  have hval : (realizedIntervalNerveEdge.map F).val = (arrowNerveEdge g).val := by
    change coherentRealizationAdjunction.unit.app _ ≫ simplicialNerveFunctor.map F = _
    rw [← coherentRealizationAdjunction.homEquiv_unit (f := F)]
    have hf : F = (coherentRealizationAdjunction.homEquiv _ _).symm (t ≫ lTopNerveIso.inv) := by
      rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    change coherentRealizationAdjunction.homEquiv _ lTopSimplicial.{u} F = _
    rw [hf, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv.symm (lTopNerveIso.hom.app (op ⦋1⦌) (simplicialNerveEdge g).edge) ≫
      lTopNerveIso.inv = SSet.yonedaEquiv.symm (simplicialNerveEdge g).edge
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  have hx := (vertex_map R rv t _).trans (congrArg (vertex R rv) (edgeMap_source e))
  have hy := (vertex_map R rv t _).trans (congrArg (vertex R rv) (edgeMap_target e))
  have sx := (congrArg nativeFunctor.obj hx).trans (nativeObj x)
  have sy := (congrArg nativeFunctor.obj hy).trans (nativeObj y)
  have hm := coherentNerveEdgeEquiv_naturality F realizedIntervalNerveEdge
  rw [coherentNerveEdgeEquiv_realizedIntervalNerveEdge] at hm
  have hc := coherentNerveEdgeEquiv_cast sx sy (realizedIntervalNerveEdge.map F)
    (arrowNerveEdge g) hval (realizedIntervalPoint ≫ F.map _ _) hm
  rw [coherentNerveEdgeEquiv_arrowNerveEdge] at hc
  have hp := (SSet.unitHomEquiv _).injective hc
  have hf := homMap_comp (F := (R).map t) (G := nativeFunctor) (H := F)
    rfl hx hy (nativeObj x) (nativeObj y) sx sy
  change (realizedIntervalPoint ≫ homMap ((R).map t) hx hy) ≫ nativeMap x y = _
  rw [Category.assoc, nativeMap, hf, homMap, ← Category.assoc]
  exact hp.symm

private theorem nativeIso (x y : LTopStrict.{u}) : IsIso ((Q).map (nativeMap x y)) := by
  let t := lTopNerveIso.{u}.inv
  let a := t.app (op ⦋0⦌) (lTopVertex x)
  let b := t.app (op ⦋0⦌) (lTopVertex y)
  let F := (R).map t
  let G := coherentRealizationAdjunction.counit.app lTopSimplicial.{u}
  have hx := vertex_map R rv t (lTopVertex x)
  have hy := vertex_map R rv t (lTopVertex y)
  have gx : G.obj (vertex R rv a) = x := (congrArg G.obj hx.symm).trans (nativeObj x)
  have gy : G.obj (vertex R rv b) = y := (congrArg G.obj hy.symm).trans (nativeObj y)
  have h := homMap_comp (F := F) (G := G) (H := nativeFunctor) rfl hx hy gx gy (nativeObj x) (nativeObj y)
  have : IsIso (homMap F hx hy) := CoherentWeight.isIso_homMap_iso ((R).mapIso lTopNerveIso.symm) hx hy
  let : ∀ a b : lTopSimplicial.{u}, (a ⟶[SSet.{u+2}] b).KanComplex := kanComplex_lTopSimplicial_hom
  have : IsIso ((Q).map (G.map (vertex R rv a) (vertex R rv b))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
      (coherentNerveCounit_geometricWeakEquivalence_vertex lTopSimplicial a b)
  rw [nativeMap, ← h, Functor.map_comp]
  have : IsIso ((Q).map (homMap G gx gy)) := by
    rw [homMap, Functor.map_comp]
    infer_instance
  infer_instance

private abbrev rsMap (x y : LTopStrict.{u}) :=
  (realizationSingularUnit (LTop.{u} : SSet.{u+2})).map (vertex R rv (lTopVertex x))
    (vertex R rv (lTopVertex y))

private theorem rsIso (x y : LTopStrict.{u}) : IsIso ((Q).map (rsMap x y)) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
    (cgGeometricRealization_unit_weakEquivalence _)

private def compareHom (x y : LTopStrict.{u}) :
    (Q).obj (presheaves.homSpace (lTopVertex x) (lTopVertex y)).obj ≅
      (Q).obj (x ⟶[SSet.{u+2}] y) :=
  let := rsIso x y
  let := nativeIso x y
  (asIso ((Q).map (rsMap x y))).symm ≪≫ asIso ((Q).map (nativeMap x y))

private theorem preChange {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {x y z : C} {a b c : D} (hx : F.obj x = a) (hy : F.obj y = b) (hz : F.obj z = c)
    (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    precomposeVertex p z ≫ homMap F hx hz =
      homMap F hy hz ≫ precomposeVertex (p ≫ homMap F hx hy) c := by
  subst a b c
  simp only [homMap, eqToHom_refl, Category.comp_id]
  exact map_precomposeVertex F p z

private theorem postChange {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {x y : C} {a b : D} (hx : F.obj x = a) (hy : F.obj y = b)
    (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    enrichedHomPostcompose x p ≫ homMap F hx hy =
      homMap F hx hx ≫ enrichedHomPostcompose a (p ≫ homMap F hx hy) := by
  subst a b
  simp only [homMap, eqToHom_refl, Category.comp_id]
  exact (enrichedHomPostcompose_commSq F x p).w

private theorem comparePre {x y : LTopStrict.{u}} (g : x ⟶ y) (z : LTopStrict.{u}) :
    (Q).map (preRS (nerveIsoEdge lTopNerveIso g) (lTopVertex z)).hom ≫ (compareHom x z).hom =
      (compareHom y z).hom ≫ (Q).map (eHomWhiskerRight SSet.{u+2} g z) := by
  let e := nerveIsoEdge lTopNerveIso g
  let p := realizedEdgePoint e
  let m := precomposeVertex p (vertex R rv (lTopVertex z))
  have hr : m ≫ rsMap x z = rsMap y z ≫ (preRS e (lTopVertex z)).hom :=
    map_precomposeVertex (realizationSingularUnit _) p _
  have hn : m ≫ nativeMap x z = nativeMap y z ≫ eHomWhiskerRight SSet.{u+2} g z := by
    have h := preChange nativeFunctor (nativeObj x) (nativeObj y) (nativeObj z) p
    change m ≫ nativeMap x z = nativeMap y z ≫ precomposeVertex (p ≫ nativeMap x y) z at h
    rw [show p ≫ nativeMap x y = _ from nativePoint g] at h
    exact h
  let := rsIso y z
  apply (cancel_epi ((Q).map (rsMap y z))).mp
  have hc (a : LTopStrict.{u}) : (Q).map (rsMap a z) ≫ (compareHom a z).hom =
      (Q).map (nativeMap a z) := by simp [compareHom]
  rw [← Category.assoc, ← Functor.map_comp, ← hr, Functor.map_comp, Category.assoc, hc,
    ← Category.assoc, hc, ← Functor.map_comp, ← Functor.map_comp, hn]

private theorem comparePost {x y : LTopStrict.{u}} (g : x ⟶ y) :
    (Q).map (postRS (nerveIsoEdge lTopNerveIso g)).hom ≫ (compareHom x y).hom =
      (compareHom x x).hom ≫ (Q).map (eHomWhiskerLeft SSet.{u+2} x g) := by
  let e := nerveIsoEdge lTopNerveIso g
  let p := realizedEdgePoint e
  let m := enrichedHomPostcompose (vertex R rv (lTopVertex x)) p
  have hr : m ≫ rsMap x y = rsMap x x ≫ (postRS e).hom :=
    (enrichedHomPostcompose_commSq (realizationSingularUnit _) _ p).w
  have hn : m ≫ nativeMap x y = nativeMap x x ≫ eHomWhiskerLeft SSet.{u+2} x g := by
    have h := postChange nativeFunctor (nativeObj x) (nativeObj y) p
    change m ≫ nativeMap x y = nativeMap x x ≫ enrichedHomPostcompose x (p ≫ nativeMap x y) at h
    rw [show p ≫ nativeMap x y = _ from nativePoint g] at h
    exact h
  let := rsIso x x
  apply (cancel_epi ((Q).map (rsMap x x))).mp
  have hc (a : LTopStrict.{u}) : (Q).map (rsMap x a) ≫ (compareHom x a).hom =
      (Q).map (nativeMap x a) := by simp [compareHom]
  rw [← Category.assoc, ← Functor.map_comp, ← hr, Functor.map_comp, Category.assoc, hc,
    ← Category.assoc, hc, ← Functor.map_comp, ← Functor.map_comp, hn]


private abbrev localPair := uncurry (locallySmallYonedaEmbedding
  (LTop.{u} : SSet.{u+2}) isLocallySmallQuasicategory_LTop)
private abbrev bigPair := SSet.uliftFunctor.{u+3,u+2}.map localPair.{u} ≫ plainLift
private abbrev printedPair := printedYonedaMap (LTop.{u} : SSet.{u+2})

/-- Fix the comparison once, before choosing a topos, an object or a morphism. -/
private def jointChoice : mapHomotopyCategory bigPair.{u} ≅ mapHomotopyCategory printedPair.{u} :=
  (AreHomotopic.nonempty_mapHomotopyCategory_iso jointPlain).some

private abbrev indexPair (x y : LTopStrict.{u}) :
    (SSet.uliftFunctor.{u+3,u+2}.obj ((LTop.{u} : SSet.{u+2}).op ⊗ (LTop.{u} : SSet.{u+2}))) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (lTopVertex x), lTopVertex y)

private abbrev actualValue (hX : IsInfinityTopos.{u,u+1} X) (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌) :=
  (evalAtVertex v spaces.{u+1}).app (op ⦋0⦌) (toSheaves.app (op ⦋0⦌) (rTopVertexOf hX)).val

private theorem localValue (hX : IsInfinityTopos.{u,u+1} X) (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌) :
    localPair.app (op ⦋0⦌) (opObjEquiv.symm (lTopVertex (LTopStrict.of hX)),v) =
      actualValue hX v := by
  let z := rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf hX)
  have hz : z = opObjEquiv.symm (lTopVertex (LTopStrict.of hX)) := by
    rw [lTopVertex_eq_lTopVertexOf]
    exact opObjEquiv.eq_symm_apply.mpr (representedIndex hX)
  rw [← hz, actualValue, value_eq]
  change _ = ((functionSpaceVertexEquiv _ _).symm (LTopRepresentableSheaves.family.app (op ⦋0⦌) z)).app
    (op ⦋0⦌) v
  rw [← flipFamily_eval, LTopRepresentableSheaves.family, flipFamily_flipFamily, comp_evalAtVertex]
  change _ = localPair.app (op ⦋0⦌) (((SSet.const z : (LTop.{u} : SSet.{u+2}) ⟶ _).app (op ⦋0⦌) v),v)
  have hz₀ : (SSet.const z : (LTop.{u} : SSet.{u+2}) ⟶ _).app (op ⦋0⦌) v = z := by
    change (LTop.{u} : SSet.{u+2}).op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z
    rw [SimplexCategory.const_eq_id]; simp
  rw [hz₀]

private theorem sourceValue (hX : IsInfinityTopos.{u,u+1} X) (y : LTopStrict.{u})
    {v : (LTop.{u} : SSet.{u+2}) _⦋0⦌} (hv : v = lTopVertex y) :
    bigPair.app (op ⦋0⦌) (indexPair (LTopStrict.of hX) y) =
      spaces.ofKan (upKan (spaces.vertexEquiv (actualValue hX v))) := by
  subst v
  change plainLift.app (op ⦋0⦌) (ULift.up (localPair.app (op ⦋0⦌) (_, _))) = _
  rw [localValue]
  let a := Edge.id (actualValue hX (lTopVertex y))
  let e := (edgeULiftUp.{u+3} a).map plainLift
  exact e.src_eq.symm.trans ((congrArg (spaces.{u+2}.δ 1) (plain_actual a)).trans
    (spacesEdgeOfHom (upMap (spacesHom a))).src_eq)

private theorem targetValue (x y : LTopStrict.{u}) :
    printedPair.app (op ⦋0⦌) (indexPair x y) =
      spaces.ofKan (presheaves.homSpace (lTopVertex x) (lTopVertex y)) := by
  let g := Edge.id (lTopVertex x)
  let e := (edgeULiftUp.{u+3} (paired (opEdge g) (Edge.id (lTopVertex y)))).map printedPair
  exact e.src_eq.symm.trans ((congrArg (spaces.{u+2}.δ 1) (printed_pre g (lTopVertex y))).trans
    (spacesEdgeOfHom (preRS g (lTopVertex y))).src_eq)

private def valueComparison (hX : IsInfinityTopos.{u,u+1} X) (y : LTopStrict.{u})
    {v : (LTop.{u} : SSet.{u+2}) _⦋0⦌} (hv : v = lTopVertex y) :
    liftedValue (actualValue hX v) ≅ (Q).obj (LTopStrict.of hX ⟶[SSet.{u+2}] y) :=
  fromSpaceIso (atIso jointChoice _ (sourceValue hX y hv) (targetValue _ _)) ≪≫
    compareHom (LTopStrict.of hX) y

private abbrev liftAction {s t : spaces.{u+1} _⦋0⦌} (a : Edge s t) :
    liftedValue s ⟶ liftedValue t :=
  (Q).map ((SSet.uliftFunctor.{u+2,u+1}).map (spacesHom a).hom)

private theorem viaJoint {Z : SSet.{u+1}} {hX : IsInfinityTopos.{u,u+1} X}
    {hZ : IsInfinityTopos.{u,u+1} Z} {y w : LTopStrict.{u}}
    {v t : (LTop.{u} : SSet.{u+2}) _⦋0⦌} (hv : v = lTopVertex y) (ht : t = lTopVertex w)
    (a : Edge (actualValue hX v) (actualValue hZ t))
    (d : Edge (indexPair (LTopStrict.of hX) y) (indexPair (LTopStrict.of hZ) w))
    (b : presheaves.homSpace (lTopVertex (LTopStrict.of hX)) (lTopVertex y) ⟶
      presheaves.homSpace (lTopVertex (LTopStrict.of hZ)) (lTopVertex w))
    (m : (LTopStrict.of hX ⟶[SSet.{u+2}] y) ⟶ (LTopStrict.of hZ ⟶[SSet.{u+2}] w))
    (ha : (d.map bigPair).edge = (spacesEdgeOfHom (upMap (spacesHom a))).edge)
    (hb : (d.map printedPair).edge = (spacesEdgeOfHom b).edge)
    (hm : (Q).map b.hom ≫ (compareHom (LTopStrict.of hZ) w).hom =
      (compareHom (LTopStrict.of hX) y).hom ≫ (Q).map m) :
    liftAction a ≫ (valueComparison hZ w ht).hom =
      (valueComparison hX y hv).hom ≫ (Q).map m := by
  have h := fromSpaceIso_natural _ _ (upMap (spacesHom a)) b
    (atIso_square jointChoice d _ _ ha hb (sourceValue hX y hv) (targetValue _ _)
      (sourceValue hZ w ht) (targetValue _ _))
  unfold valueComparison
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, show liftAction a = (Q).map
    (upMap (spacesHom a)).hom from rfl, h, Category.assoc, hm, Category.assoc]

private abbrev postF :=
  eHomWhiskerLeft SSet.{u+2} (LTopStrict.of f.targetTopos)
    (LTopStrict.hom (X := LTopStrict.of f.targetTopos) (Y := LTopStrict.of f.sourceTopos)
      (.of_geometricMorphism f))

private abbrev selfComparison (hX : IsInfinityTopos.{u,u+1} X) :=
  valueComparison hX (LTopStrict.of hX) (lTopVertex_eq_lTopVertexOf hX).symm

/-- The two legs use the very same comparison at (X,Y). -/
private theorem representedActions {v : (LTop.{u} : SSet.{u+2}) _⦋0⦌}
    (e : Edge (lTopVertexOf f.targetTopos) v) (he : SSet.yonedaEquiv.symm e.edge = f.lTopEdge) :
    let hv := (targetVertex_eq_of_lTopEdge f e he).1
    let i := valueComparison (sliceProjection f.targetTopos U).sourceTopos (LTopStrict.of f.sourceTopos) hv
    let k := valueComparison f.targetTopos (LTopStrict.of f.sourceTopos) hv
    liftAction (rho f U v) ≫ k.hom = i.hom ≫ (Q).map (lTopPrecompMap f U) ∧
    liftAction (acted f e) ≫ k.hom = (selfComparison f.targetTopos).hom ≫ (Q).map (postF f) := by
  obtain ⟨hv, _, hedge⟩ := targetVertex_eq_of_lTopEdge f e he
  subst v
  let x := lTopVertex (LTopStrict.of f.targetTopos)
  let w := lTopVertex (LTopStrict.of f.sourceTopos)
  constructor
  · refine viaJoint (hX := (sliceProjection f.targetTopos U).sourceTopos) (hZ := f.targetTopos)
      rfl rfl (rho f U w) (edgeULiftUp (paired (opEdge (sliceLTopEdge f U)) (Edge.id w)))
      (preRS (sliceLTopEdge f U) w) (lTopPrecompMap f U) ?_ (printed_pre _ _) (comparePre _ _)
    refine Eq.trans ?_ (plain_actual (rho f U w))
    rw [rho_eq]
    rfl
  · refine viaJoint (hX := f.targetTopos) (hZ := f.targetTopos)
      (lTopVertex_eq_lTopVertexOf f.targetTopos).symm rfl (acted f e)
      (edgeULiftUp (paired (Edge.id (opObjEquiv.symm x)) (morphismLTopEdge f)))
      (postRS (morphismLTopEdge f)) (postF f) ?_ (printed_post _) (comparePost _)
    refine Eq.trans ?_ (plain_actual (acted f e))
    unfold acted
    rw [act_eq f e, hedge, ← lTopVertex_eq_lTopVertexOf]
    rfl

private theorem liftAction_comp {x y z : spaces.{u+1} _⦋0⦌} (a : Edge x y) (b : Edge y z) :
    liftAction (a.comp b) = liftAction a ≫ liftAction b := by
  obtain ⟨K,rfl⟩ : ∃ K, spaces.ofKan K = x := ⟨_, spaces.ofKan_vertexEquiv x⟩
  obtain ⟨M,rfl⟩ : ∃ M, spaces.ofKan M = y := ⟨_, spaces.ofKan_vertexEquiv y⟩
  obtain ⟨N,rfl⟩ : ∃ N, spaces.ofKan N = z := ⟨_, spaces.ofKan_vertexEquiv z⟩
  have h : Nonempty (SSet.Homotopy (spacesHom (a.comp b)).hom (spacesHom a ≫ spacesHom b).hom) := by
    apply (homMk_spacesEdgeOfHom_eq_iff_homotopy _ _).mp
    rw [homMk_spacesEdgeOfHom_comp, spacesEdgeOfHom_spacesHom, spacesEdgeOfHom_spacesHom,
      spacesEdgeOfHom_spacesHom, HomotopyCategory.homMk_comp_homMk (a.compStruct b)]
  let : N.obj.KanComplex := N.property
  let : (SSet.uliftFunctor.{u+2,u+1}.obj N.obj).KanComplex := (kanComplex_ulift_iff _).mpr N.property
  unfold liftAction
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).mpr ⟨uliftHomotopy h.some⟩

private abbrev identityPoint (hX : IsInfinityTopos.{u,u+1} X) :
    (Δ[0] : SSet.{u+2}) ⟶ (LTopStrict.of hX ⟶[SSet.{u+2}] LTopStrict.of hX) :=
  SSet.const ((eId SSet.{u+2} (LTopStrict.of hX)).app (op ⦋0⦌) PUnit.unit)

private theorem identity_post (x y : LTopStrict.{u}) (g : x ⟶ y) :
    eId SSet.{u+2} x ≫ eHomWhiskerLeft SSet.{u+2} x g = eHomEquiv SSet.{u+2} g := by
  have h := eHomEquiv_comp SSet.{u+2} (𝟙 x) g
  rw [Category.id_comp, eHomEquiv_id, tensorHom_def] at h
  rw [eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, ← unitors_inv_equal]
  simpa only [Category.assoc] using h.symm

private theorem identityPoint_postF :
    identityPoint f.targetTopos ≫ postF f = lTopBasepointF f := by
  unfold identityPoint postF lTopBasepointF lTopHomPoint
  rw [SSet.const_comp]
  exact congrArg SSet.const (ConcreteCategory.congr_hom
    (congr_app (identity_post _ _ (LTopStrict.hom (X := LTopStrict.of f.targetTopos)
      (Y := LTopStrict.of f.sourceTopos) (.of_geometricMorphism f))) (op ⦋0⦌)) PUnit.unit)

private abbrev collapse (t : spaces.{u+1} _⦋0⦌) : liftedValue t ⟶ (Q).obj (Δ[0] : SSet.{u+2}) :=
  (Q).map (stdSimplex.isTerminalObj₀.from _)

private abbrev IsIdentityMark (hX : IsInfinityTopos.{u,u+1} X) {t : spaces.{u+1} _⦋0⦌}
    (p : Edge t (actualValue hX (lTopVertexOf hX))) : Prop :=
  liftAction p ≫ (selfComparison hX).hom = collapse t ≫ (Q).map (identityPoint hX)

/-- The remaining compatibility for a supplied point is entirely at X. -/
private theorem markedActions {v : (LTop.{u} : SSet.{u+2}) _⦋0⦌}
    (e : Edge (lTopVertexOf f.targetTopos) v) (he : SSet.yonedaEquiv.symm e.edge = f.lTopEdge)
    {t : spaces.{u+1} _⦋0⦌} (p : Edge t (actualValue f.targetTopos (lTopVertexOf f.targetTopos)))
    (hp : IsIdentityMark f.targetTopos p) :
    let hv := (targetVertex_eq_of_lTopEdge f e he).1
    let i := valueComparison (sliceProjection f.targetTopos U).sourceTopos (LTopStrict.of f.sourceTopos) hv
    let k := valueComparison f.targetTopos (LTopStrict.of f.sourceTopos) hv
    liftAction (rho f U v) ≫ k.hom = i.hom ≫ (Q).map (lTopPrecompMap f U) ∧
    liftAction (p.comp (acted f e)) ≫ k.hom = collapse t ≫ (Q).map (lTopBasepointF f) := by
  obtain ⟨ha,hb⟩ := representedActions f U e he
  refine ⟨ha, ?_⟩
  rw [liftAction_comp, Category.assoc, hb, ← Category.assoc, hp, Category.assoc,
    ← Functor.map_comp, identityPoint_postF]

/-- Realize a marked class by one vertex, uniformly for all choices of final space. -/
private theorem pointRepresentative (s : spaces.{u+1} _⦋0⦌)
    (q : (Q).obj (Δ[0] : SSet.{u+2}) ⟶ liftedValue s) :
    ∃ a : (spaces.vertexEquiv s).obj _⦋0⦌, ∀ (t : spaces.{u+1} _⦋0⦌),
      ∃ p : Edge t s, (spacesHom p).hom = SSet.const a ∧ liftAction p = collapse t ≫ q := by
  obtain ⟨M,rfl⟩ : ∃ M, spaces.ofKan M = s := ⟨_, spaces.ofKan_vertexEquiv s⟩
  let W := SSet.uliftFunctor.{u+2,u+1}
  let : (W.obj M.obj).KanComplex := (kanComplex_ulift_iff _).mpr M.property
  obtain ⟨r, hr⟩ := surjective_map_into_kan_of_geometric_localization (Q)
    (X := (Δ[0] : SSet.{u+2})) (Y := W.obj M.obj) q
  let a := (SSet.yonedaEquiv r).down
  refine ⟨a, fun t ↦ ?_⟩
  obtain ⟨K,rfl⟩ : ∃ K, spaces.ofKan K = t := ⟨_, spaces.ofKan_vertexEquiv t⟩
  let c : K ⟶ M := ObjectProperty.homMk (SSet.const a)
  refine ⟨spacesEdgeOfHom c, by rw [spacesHom_spacesEdgeOfHom]; rfl, ?_⟩
  have h : r = SSet.const (ULift.up a) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  unfold liftAction collapse
  rw [spacesHom_spacesEdgeOfHom, ← hr, ← Functor.map_comp, h, SSet.comp_const]
  rfl

private theorem exists_identityMark (hX : IsInfinityTopos.{u,u+1} X) :
    ∃ a : (spaces.vertexEquiv (actualValue hX (lTopVertexOf hX))).obj _⦋0⦌,
      ∀ (t : spaces.{u+1} _⦋0⦌), ∃ p : Edge t (actualValue hX (lTopVertexOf hX)),
        (spacesHom p).hom = SSet.const a ∧ IsIdentityMark hX p := by
  obtain ⟨a,ha⟩ := pointRepresentative _ ((Q).map (identityPoint hX) ≫ (selfComparison hX).inv)
  refine ⟨a, fun t ↦ ?_⟩
  obtain ⟨p,hp,hm⟩ := ha t
  refine ⟨p,hp,?_⟩
  rw [IsIdentityMark, hm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end
end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
open SliceClassification
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X : SSet.{u + 1}} (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌)
variable (f : GeometricMorphism.{u, u+1} (catInfinity.vertexEquiv v.val).1 X)
variable {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})}
  {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
  {η : (largeSheaves.{u} X : SSet.{u+2}).Edge tX
    ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))}
  {d : EtaleFiberData α f.targetTopos tX η}

/-- Fix the identity in the represented target before choosing the test topos. -/
private def identityVertex (hX : IsInfinityTopos.{u,u+1} X) :=
  (exists_identityMark hX).choose

end
end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
open SliceClassification
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X Y : SSet.{u+1}}

private theorem basepoint_onto (hX : IsInfinityTopos.{u,u+1} X)
    (hY : IsInfinityTopos.{u,u+1} Y)
    (r : (Δ[0] : SSet.{u+2}) ⟶ (LTopStrict.of hX ⟶[SSet.{u+2}] LTopStrict.of hY)) :
    ∃ f : GeometricMorphism.{u,u+1} Y X, r = lTopBasepointF f := by
  let i := lTopHomIso (LTopStrict.of hX) (LTopStrict.of hY)
  let a : (inverseImageCore X Y) _⦋0⦌ := (SSet.yonedaEquiv (r ≫ i.hom)).down
  let F := (functionSpaceVertexEquiv X Y).symm a.val.val
  have hF : IsInverseImageFunctor F := mem_inverseImageFunctors.1 a.val.property
  let : X.Quasicategory := hX.quasicategory
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨R, adj⟩ := hX.exists_rightAdjoint hY hF.1
  let f : GeometricMorphism.{u,u+1} Y X := ⟨hY,hX,R,F,adj,hF.2⟩
  refine ⟨f, (cancel_mono i.hom).1 ?_⟩
  unfold lTopBasepointF
  dsimp only [i]
  rw [lTopHomPoint_homIso]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply ULift.ext
  apply Subtype.ext
  apply Subtype.ext
  dsimp only
  rw [inverseImageCoreVertex_val, inverseImageVertex_val]
  exact (Equiv.apply_symm_apply (functionSpaceVertexEquiv X Y) a.val.val).symm


private theorem geometricTest (hX : IsInfinityTopos.{u,u+1} X)
    (hY : IsInfinityTopos.{u,u+1} Y)
    {v : (LTop.{u} : SSet.{u+2}) _⦋0⦌} (hv : v = lTopVertex (LTopStrict.of hY))
    (y : (spaces.vertexEquiv (actualValue hX v)).obj _⦋0⦌) :
    let z : (Δ[0] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj
      (spaces.vertexEquiv (actualValue hX v)).obj := SSet.const (ULift.up y)
    ∃ f : GeometricMorphism.{u,u+1} Y X,
      toKanHomotopyCategory.map z ≫ (valueComparison hX (LTopStrict.of hY) hv).hom =
        toKanHomotopyCategory.map (lTopBasepointF f) := by
  intro z
  let i := valueComparison hX (LTopStrict.of hY) hv
  let A := LTopStrict.of hX
  let B := LTopStrict.of hY
  let : (A ⟶[SSet.{u+2}] B).KanComplex := kanComplex_lTopSimplicial_hom A B
  obtain ⟨r, hr⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory
    (X := (Δ[0] : SSet.{u+2})) (Y := (A ⟶[SSet.{u+2}] B))
      (toKanHomotopyCategory.map z ≫ i.hom)
  obtain ⟨f, rfl⟩ := basepoint_onto hX hY r
  exact ⟨f, hr.symm⟩


private def edgeAt (f : GeometricMorphism.{u,u+1} Y X) :
    Edge (lTopVertexOf f.targetTopos) (lTopVertex (LTopStrict.of f.sourceTopos)) :=
  ⟨(morphismLTopEdge f).edge, (morphismLTopEdge f).src_eq.trans
    (lTopVertex_eq_lTopVertexOf f.targetTopos), (morphismLTopEdge f).tgt_eq⟩

private theorem identityHits (hX : IsInfinityTopos.{u,u+1} X) (U : X _⦋0⦌)
    (hY : IsInfinityTopos.{u,u+1} Y)
    (t : spaces.{u+1} _⦋0⦌) (t₀ : (spaces.vertexEquiv t).obj _⦋0⦌)
    (y : (spaces.vertexEquiv (actualValue hX (lTopVertex (LTopStrict.of hY)))).obj _⦋0⦌) :
    let M := (SSet.uliftFunctor.{u+2,u+1}).obj
      (spaces.vertexEquiv (actualValue hX (lTopVertex (LTopStrict.of hY)))).obj
    ∃ f : GeometricMorphism.{u,u+1} Y X,
      toKanHomotopyCategory.map (SSet.const (ULift.up ((spacesHom
        (acted f (edgeAt f))).hom.app (op ⦋0⦌) (identityVertex hX))) :
          (Δ[0] : SSet.{u+2}) ⟶ M) =
      toKanHomotopyCategory.map (SSet.const (ULift.up y) : (Δ[0] : SSet.{u+2}) ⟶ M) := by
  intro M
  obtain ⟨f,hf⟩ := geometricTest hX hY rfl y
  let e := edgeAt f
  obtain ⟨p,hp,hm⟩ := (exists_identityMark hX).choose_spec t
  have h₂ := (markedActions f U e (yonedaEquiv_symm_lTopEdge_eq f) p hm).2
  let z : (Δ[0] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj (spaces.vertexEquiv t).obj :=
    SSet.const (ULift.up t₀)
  have hz : toKanHomotopyCategory.map z ≫ collapse t = 𝟙 _ := by
    unfold collapse
    rw [← Functor.map_comp, ← toKanHomotopyCategory.map_id]
    exact congrArg toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have H := congrArg (fun m ↦ toKanHomotopyCategory.map z ≫ m) h₂
  dsimp only at H
  rw [← Category.assoc (toKanHomotopyCategory.map z) (collapse t), hz, Category.id_comp,
    liftAction_comp, ← Category.assoc, ← Category.assoc] at H
  unfold liftAction at H
  rw [← Functor.map_comp, ← Functor.map_comp, show z = SSet.const (ULift.up t₀) from rfl,
    SSet.const_comp, SSet.const_comp] at H

  have hp₀ : (spacesHom p).hom.app (op ⦋0⦌) t₀ = identityVertex hX := by
    rw [hp]
    change (spaces.vertexEquiv (actualValue hX (lTopVertexOf hX))).obj.map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (identityVertex hX) = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
  refine ⟨f,(cancel_mono (valueComparison hX (LTopStrict.of hY) rfl).hom).1 ?_⟩
  rw [hf, ← hp₀]
  exact H

private theorem componentDown {K : SSet.{u+1}} [K.KanComplex] (a b : K _⦋0⦌)
    (h : toKanHomotopyCategory.map (SSet.const (ULift.up a) :
        (Δ[0] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj K) =
      toKanHomotopyCategory.map (SSet.const (ULift.up b) :
        (Δ[0] : SSet.{u+2}) ⟶ (SSet.uliftFunctor.{u+2,u+1}).obj K)) :
    π₀.mk a = π₀.mk b := by
  let : ((SSet.uliftFunctor.{u+2,u+1}).obj K).KanComplex := (kanComplex_ulift_iff K).mpr inferInstance
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).mp h
  have e := edgeULiftDown (homEdge H (stdSimplex.obj₀Equiv.symm 0))
  have h₀ (x : K _⦋0⦌) : ((SSet.const (ULift.up x) : (Δ[0] : SSet.{u+2}) ⟶
      (SSet.uliftFunctor.{u+2,u+1}).obj K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).down = x := by
    change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
  exact (congrArg π₀.mk (h₀ a)).symm.trans ((π₀.sound e).trans (congrArg π₀.mk (h₀ b)))

private theorem identityComponents (hX : IsInfinityTopos.{u,u+1} X) (U : X _⦋0⦌)
    (hY : IsInfinityTopos.{u,u+1} Y)
    (t : spaces.{u+1} _⦋0⦌) (t₀ : (spaces.vertexEquiv t).obj _⦋0⦌)
    (y : (spaces.vertexEquiv (actualValue hX (lTopVertex (LTopStrict.of hY)))).obj _⦋0⦌) :
    ∃ f : GeometricMorphism.{u,u+1} Y X,
      mapπ₀ (spacesHom (acted f (edgeAt f))).hom (π₀.mk (identityVertex hX)) = π₀.mk y := by
  obtain ⟨f,h⟩ := identityHits hX U hY t t₀ y
  let : (spaces.vertexEquiv (actualValue hX (lTopVertex (LTopStrict.of hY)))).obj.KanComplex :=
    (spaces.vertexEquiv _).property
  refine ⟨f, ?_⟩
  rw [mapπ₀_mk]
  exact componentDown _ _ h

end
end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleGroupoidResolution
open SliceClassification
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X Y : SSet.{u+1}}

private theorem fixedIdentityAtVertex (hX : IsInfinityTopos.{u,u+1} X) (U : X _⦋0⦌)
    (hY : IsInfinityTopos.{u,u+1} Y)
    (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌) (hv : v = lTopVertex (LTopStrict.of hY))
    (y : (spaces.vertexEquiv (actualValue hX v)).obj _⦋0⦌) :
    ∃ (f : GeometricMorphism.{u,u+1} Y X) (e : Edge (lTopVertexOf hX) v),
      SSet.yonedaEquiv.symm e.edge = f.lTopEdge ∧
      mapπ₀ (spacesHom (acted f e)).hom (π₀.mk (identityVertex hX)) = π₀.mk y := by
  subst v
  obtain ⟨f, hf⟩ := identityComponents hX U hY _ y y
  exact ⟨f, edgeAt f, yonedaEquiv_symm_lTopEdge_eq f, hf⟩

variable {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})}

/-- Use a single identity mark before all tests, and the very edge g chosen for the lift. -/
private theorem fixedTargetPoint (hX : IsInfinityTopos.{u,u+1} X) (U : X _⦋0⦌)
    (g : Edge (toSheaves.app (op ⦋0⦌) (rTopVertexOf hX)) (edgeTgt α))
    (hg : IsIso (homMk g)) (v : (LTop.{u} : SSet.{u+2}) _⦋0⦌)
    (y : (spaces.vertexEquiv ((evalAtVertex v spaces.{u+1}).app (op ⦋0⦌)
      (edgeTgt α).val)).obj _⦋0⦌) :
    ∃ (f : GeometricMorphism.{u,u+1} (catInfinity.vertexEquiv v.val).1 X)
      (e : Edge (lTopVertexOf hX) v), SSet.yonedaEquiv.symm e.edge = f.lTopEdge ∧
      mapπ₀ (spacesHom ((g.map lTopSheaves.{u}.ι).map (evalAtVertex v spaces.{u+1}))).hom
        (mapπ₀ (spacesHom (acted f e)).hom (π₀.mk (identityVertex hX))) = π₀.mk y := by
  let E := evalAtVertex v spaces.{u+1}
  let i := spacesπ₀.mapIso ((mapHomotopyCategory E).mapIso
    ((mapHomotopyCategory lTopSheaves.{u}.ι).mapIso (asIso (homMk g))))
  obtain ⟨z,hz⟩ := π₀.mk_surjective (i.inv (π₀.mk y))
  let hY := (mem_LTop_vertex_iff v.1).1 v.2
  have hv : v = lTopVertex (LTopStrict.of hY) := by
    apply Subtype.ext
    apply catInfinity.vertexEquiv.injective
    exact (vertexEquiv_lTopVertex (LTopStrict.of hY)).symm
  obtain ⟨f,e,he,hf⟩ := fixedIdentityAtVertex hX U hY v hv z
  refine ⟨f,e,he,?_⟩
  rw [hf, ← spacesπ₀_map_homMk, ← mapHomotopyCategory_map_homMk,
    ← mapHomotopyCategory_map_homMk]
  change i.hom (π₀.mk z) = _
  rw [hz, Iso.inv_hom_id_apply]

end
end HigherToposTheory.EtaleGroupoidResolution

end
