module

public import HigherToposTheory.Chapter7.WielandOrbitCharts
public import HigherToposTheory.Chapter7.WielandSieveRightKanIndex
public import HigherToposTheory.Chapter7.WielandFiniteOrbitProducts
import all HigherToposTheory.Chapter7.WielandSieveRightKanIndex
import all HigherToposTheory.Chapter7.WielandFiniteOrbitProducts
import all HigherToposTheory.Chapter6.ConnectivityUniverseLift
import all HigherToposTheory.Chapter5.StrictProductDiagrams
import all HigherToposTheory.Chapter6.CanonicalSheafProducts
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter7.HomotopyCategorySheaves
public import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter1.FullSimplicialSubcategoryNerve
import HigherToposTheory.Chapter1.ReedyStage.Filtration
import HigherToposTheory.Chapter6.Hypercoverings
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter7.ToposSpaceTensoring
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated

/-! # The right-extension unit on Wieland's finite-action site

For the finite-action presentation of
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 2017, printed p. 736), the opposite probe category over a finite
action has an initial discrete chart, given by the inclusions of its actual orbits.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.OrdinaryPresheafDensity (Index siteVertex)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite.SieveComponents

noncomputable section

variable (p : ℕ) [Fact p.Prime] (X : FiniteSite p)

set_option backward.isDefEq.respectTransparency false

private abbrev Probe := orbitRightKanComma X

private def topProbesToComma : (restrictedOver (⊤ : Sieve X))ᵒᵖ ⥤ orbitRightKanComma X :=
  (eligible (⊤ : Sieve X)).ι.op ⋙ (costructuredArrowOpEquivalence (orbitInclusion p) X).functor

private theorem topProbesToComma_isEquivalence : (topProbesToComma p X).IsEquivalence := by
  have : ((eligible (⊤ : Sieve X)).ι).IsEquivalence :=
    ObjectProperty.isEquivalence_ι rfl
  unfold topProbesToComma
  infer_instance

/-- Each tag in the discrete chart denotes the actual inclusion into the finite action. -/
@[expose] def orbitCommaChart : Discrete (Branch p X) ⥤ orbitRightKanComma X :=
  Discrete.functor fun c ↦ StructuredArrow.mk (finiteOrbitι p X c).op

/-- The chart object is the original orbit arrow, viewed in the opposite site. -/
theorem orbitCommaChart_obj (c : Branch p X) :
    (orbitCommaChart p X).obj ⟨c⟩ =
      StructuredArrow.mk (finiteOrbitι p X c).op := rfl

/-- The discrete chart in the native pointwise right Kan index. -/
def liftedOrbitCommaChart :
    (SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete (Branch p X))) ⟶ orbitRightKanIndex p X :=
  (SSet.uliftFunctor.{1, 0}).map (nerveMap (orbitCommaChart p X)) ≫
    (liftedOrbitRightKanIndexIso p X).hom

/-- The chart computes limits over the actual pointwise index, including for an empty action. -/
theorem isLeftCofinal_liftedOrbitCommaChart : IsLeftCofinal (liftedOrbitCommaChart p X) := by
  have := topProbesToComma_isEquivalence p X
  have hc : IsCofinal (SSet.opFunctor.map (nerveMap (topProbesToComma p X))) :=
    isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ ((categoricalEquivalences_op_iff _).2
        (categoricalEquivalences_nerveMap _)))
  have hChart : orbitCommaChart p X = orbitChartTopInclusion p X ⋙ topProbesToComma p X :=
    Discrete.functor_ext fun _ ↦ rfl
  have h : IsCofinal (SSet.opFunctor.map (nerveMap (orbitCommaChart p X))) := by
    rw [hChart]
    change IsCofinal (SSet.opFunctor.map
      (nerveMap (orbitChartTopInclusion p X) ≫ nerveMap (topProbesToComma p X)))
    rw [Functor.map_comp]
    exact (orbitChartTopInclusion_op_cofinal p X).comp hc
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  rw [liftedOrbitCommaChart, Functor.map_comp]
  exact ((isCofinal_cofinalLift_iff _).2 h).comp (isCofinal_of_isIso _)

/-- Restricting a cone to the chosen chart preserves and detects the limit property. -/
theorem isLimitDiagram_iff_orbitCommaChart {D : SSet.{1}} [D.Quasicategory]
    (q : simplicialLeftCone (orbitRightKanIndex p X) ⟶ D) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialLeftConeFunctor.map (liftedOrbitCommaChart p X) ≫ q) :=
  isLimitDiagram_restrict_iff_of_op_cofinal
    ((isLeftCofinal_iff_isCofinal_opFunctor _).1 (isLeftCofinal_liftedOrbitCommaChart p X)) q

private abbrev U := SSet.uliftFunctor.{1, 0}

private abbrev orbitIndexMap :=
  U.map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))

private abbrev orbitPoint :=
  (SSet.const (siteVertex X) : (Δ[0] : SSet.{1}) ⟶ Index (D := FiniteSite p))

private abbrev orbitCommaEvaluation :=
  coLinkEvaluation (orbitIndexMap p) (orbitPoint p X)

private abbrev chartTag (c : Branch p X) :
    (U.obj (nerve (Discrete (Branch p X)))) _⦋0⦌ :=
  ULift.up (discreteVertex c)

private abbrev orbitCommaSymmetry :=
  pullbackSymmetry (orbitIndexMap p) (simplicialUndercategoryProjection (orbitPoint p X))

/-- The leg from the finite action to a chart probe in the opposite site
is the opposite of the original orbit inclusion. -/
private theorem orbitCommaEvaluation_leg (c : Branch p X) :
    (limitConeLeg (orbitCommaEvaluation p X)
      ((orbitCommaSymmetry p X).hom.app (op ⦋0⦌)
        ((liftedOrbitCommaChart p X).app (op ⦋0⦌) (chartTag p X c)))).edge =
      (SiteSheaves.uliftEdge (opEdge (finiteOrbitEdge p X (ULift.up c)))).edge := by
  let a : Probe p X := (orbitCommaChart p X).obj ⟨c⟩
  let q₀ := (SSet.const (nerveVertex (op X)) : (Δ[0] : SSet.{0}) ⟶ nerve (FiniteSite p)ᵒᵖ)
  let q₁ := (SSet.const (ULift.up (nerveVertex (op X))) :
    (Δ[0] : SSet.{1}) ⟶ U.obj (nerve (FiniteSite p)ᵒᵖ))
  let e := U.mapIso (nerveOpIso (FiniteSite p))
  let z := ((nerveStructuredArrowToPullback (orbitInclusion p).op (op X) ≫ pullback.snd _ _).app
    (op ⦋0⦌) (nerveVertex a))
  let t := (IndAmbient.liftUnderIso.{0, 1} (nerveVertex (op X))).hom.app (op ⦋0⦌) (ULift.up z)
  have hpr : liftedOrbitCommaChart p X ≫ (orbitCommaSymmetry p X).hom ≫ pullback.fst _ _ =
      U.map (nerveMap (orbitCommaChart p X) ≫ nerveStructuredArrowToPullback (orbitInclusion p).op (op X) ≫
        pullback.snd _ _) ≫ (IndAmbient.liftUnderIso.{0, 1} (nerveVertex (op X))).hom ≫
        (orbitRightKanSliceIso p X).hom := by
    unfold liftedOrbitCommaChart liftedOrbitRightKanIndexIso
    simp only [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
    rw [show (orbitRightKanPointPullback p X).isoPullback.hom ≫
      pullback.snd (orbitIndexMap p) (simplicialUndercategoryProjection (orbitPoint p X)) =
        _ from (orbitRightKanPointPullback p X).isoPullback_hom_snd,
      liftedOrbitRightKanCommaIso, Functor.mapIso_hom]
    simp only [← Functor.map_comp_assoc]
    rfl
  have hp : (pullback.fst (simplicialUndercategoryProjection (orbitPoint p X)) (orbitIndexMap p)).app (op ⦋0⦌)
      ((orbitCommaSymmetry p X).hom.app (op ⦋0⦌)
        ((liftedOrbitCommaChart p X).app (op ⦋0⦌) (chartTag p X c))) =
      (orbitRightKanSliceIso p X).hom.app (op ⦋0⦌) t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hpr (op ⦋0⦌)) (chartTag p X c)
  rw [limitConeLeg_edge, orbitCommaEvaluation, coLinkEvaluation,
    ← simplicialUndercategoryHomEquiv_naturality, ← SSet.yonedaEquiv_symm_zero,
    SSet.yonedaEquiv_symm_comp, ← simplicialUndercategoryVertexEquiv_apply_val, hp]
  have ht : (simplicialUndercategoryVertexEquiv (orbitPoint p X)
      ((orbitRightKanSliceIso p X).hom.app (op ⦋0⦌) t)).val =
      (simplicialUndercategoryVertexEquiv q₁ t).val ≫ e.hom := by
    unfold orbitRightKanSliceIso
    rw [simplicialUndercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialUndercategoryHomEquiv_change, ← simplicialUndercategoryVertexEquiv_apply_val]
    rw [← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]
  have hz : SSet.yonedaEquiv ((simplicialJoinStdIso.{0} 0 0).inv ≫
      (simplicialUndercategoryVertexEquiv q₀ z).val) =
      (nerve.edgeMk (finiteOrbitι p X c).op).edge := by
    have h := nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd
      (orbitInclusion p).op (op X) (nerveVertex a)
    have hcomp : SSet.yonedaEquiv.symm z = SSet.yonedaEquiv.symm (nerveVertex a) ≫
        nerveStructuredArrowToPullback (orbitInclusion p).op (op X) ≫ pullback.snd _ _ := by
      rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      rfl
    rw [← hcomp] at h
    change joinPointChainEquiv 0
      (simplicialUndercategoryHomEquiv q₀ _ (SSet.yonedaEquiv.symm z)).val = _ at h
    rw [← simplicialUndercategoryVertexEquiv_apply_val, joinPointChainEquiv_apply] at h
    have hi : joinPointStdIso.{0} 0 = simplicialJoinStdIso.{0} 0 0 :=
      RelativeNerve.iso_to_stdSimplex_eq _ _
    rw [hi] at h
    refine h.trans ?_
    show ComposableArrows.precomp _ _ = ComposableArrows.mk₁ (finiteOrbitι p X c).op
    have ha : a = StructuredArrow.mk (finiteOrbitι p X c).op := orbitCommaChart_obj p X c
    rw [ha]
    refine ComposableArrows.ext₁ (by rfl) (by rfl) ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [ht, IndAmbient.liftUnderIso_vertex]
  have hj : (simplicialJoinStdIso.{1} 0 0).inv ≫
      simplicialJoinBifunctor.map ((uliftStdIso.{0, 1} ⦋0⦌).inv ×ₘ 𝟙 Δ[0]) ≫
        (uliftJoinStdIso.{0, 1} (Δ[0] : SSet.{0}) ⦋0⦌).inv =
      (uliftStdIso.{0, 1} ⦋1⦌).inv ≫ U.map (simplicialJoinStdIso.{0} 0 0).inv := by
    let i := uliftJoinStdIso.{0, 1} (Δ[0] : SSet.{0}) ⦋0⦌ ≪≫
      simplicialJoinBifunctor.mapIso ((uliftStdIso.{0, 1} ⦋0⦌).prod (Iso.refl _))
    have h : i ≪≫ simplicialJoinStdIso.{1} 0 0 =
        U.mapIso (simplicialJoinStdIso.{0} 0 0) ≪≫ uliftStdIso.{0, 1} ⦋1⦌ :=
      RelativeNerve.iso_to_stdSimplex_eq _ _
    simpa only [i, Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
      using congrArg Iso.inv h
  rw [IndAmbient.liftCone]
  simp only [Category.assoc]
  rw [reassoc_of% hj, ← Functor.map_comp_assoc, ← Category.assoc _ _ e.hom,
    SSet.yonedaEquiv_comp, ← uliftStdMapEquiv_apply]
  have hz' := congrArg SSet.yonedaEquiv.symm hz
  rw [Equiv.symm_apply_apply] at hz'
  rw [hz', ← IndAmbient.liftEdge_map, Equiv.apply_symm_apply]
  apply ULift.ext
  apply SSet.opObjEquiv.injective
  let f := finiteOrbitι p X c
  change SSet.opObjEquiv ((nerveOpIso (FiniteSite p)).hom.app (op ⦋1⦌)
    (ComposableArrows.mk₁ f.op)) = ComposableArrows.mk₁ f
  refine ComposableArrows.ext₁ (by rfl) (by rfl) ?_
  · change (SSet.opObjEquiv ((nerveOpIso (FiniteSite p)).hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ f.op))).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = _
    erw [nerveOpIso_hom_app_map]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

private def chartIndexIso :
    nerve (Discrete (liftedFiniteOrbitIndex p X)) ≅ U.obj (nerve (Discrete (Branch p X))) :=
  StrictProductDiagrams.discreteLift Equiv.ulift

private theorem chartIndexIso_vertex (c : liftedFiniteOrbitIndex p X) :
    (chartIndexIso p X).hom.app (op ⦋0⦌) (discreteVertex c) = chartTag p X c.down :=
  ULift.ext (ComposableArrows.ext₀ rfl)

/-- The initial chart in the outgoing comma, indexed by the same discrete nerve
as the finite sheaf product. -/
def orbitRestrictionChart :
    nerve (Discrete (liftedFiniteOrbitIndex p X)) ⟶
      relativeCoLink ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))))
        (SSet.const (siteVertex X) : Δ[0] ⟶ Index (D := FiniteSite p)) :=
  (chartIndexIso p X).hom ≫ liftedOrbitCommaChart p X ≫ (orbitCommaSymmetry p X).hom

theorem isLeftCofinal_orbitRestrictionChart : IsLeftCofinal (orbitRestrictionChart p X) := by
  rw [isLeftCofinal_iff_isCofinal_opFunctor, orbitRestrictionChart, Functor.map_comp, Functor.map_comp]
  exact (isCofinal_of_isIso _).comp
    (((isLeftCofinal_iff_isCofinal_opFunctor _).1 (isLeftCofinal_liftedOrbitCommaChart p X)).comp
      (isCofinal_of_isIso _))

private theorem discreteLeftCone_ext {A : Type 1} {B : SSet.{1}}
    {q r : simplicialLeftCone (nerve (Discrete A)) ⟶ B}
    (h : simplicialJoinInl _ _ ≫ q = simplicialJoinInl _ _ ≫ r)
    (hleg : ∀ a : A, (limitConeLeg q (discreteVertex a)).edge =
      (limitConeLeg r (discreteVertex a)).edge) : q = r := by
  let Z := nerve (Discrete A)
  let σ : Δ[0] ⟶ B := simplicialJoinInl _ _ ≫ r
  let E := simplicialUndercategoryHomEquiv σ Z
  suffices E.symm ⟨q, h⟩ = E.symm ⟨r, rfl⟩ from congrArg Subtype.val (E.symm.injective this)
  apply SiteSheaves.discreteNerve_ext
  intro a
  apply (simplicialUndercategoryHomEquiv σ _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, simplicialUndercategoryHomEquiv_naturality,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (cancel_epi (simplicialJoinStdIso.{1} 0 0).inv).1
  have ha := hleg a
  rw [limitConeLeg_edge, limitConeLeg_edge] at ha
  exact SSet.yonedaEquiv.injective ha

private theorem chartToCoLink_cone :
    simplicialLeftConeFunctor.map (orbitRestrictionChart p X) ≫ orbitCommaEvaluation p X =
      productIndexCone p X := by
  apply discreteLeftCone_ext
  · change simplicialJoinInl _ _ ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ orbitRestrictionChart p X) ≫
          orbitCommaEvaluation p X = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    erw [coLinkEvaluation_inl (orbitIndexMap p) (orbitPoint p X)]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (productIndexCone_apex p X).symm
  · intro a
    rw [show simplicialLeftConeFunctor.map (orbitRestrictionChart p X) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ orbitRestrictionChart p X) from rfl, reindex_leg]
    have hv : (orbitRestrictionChart p X).app (op ⦋0⦌) (discreteVertex a) =
        (orbitCommaSymmetry p X).hom.app (op ⦋0⦌)
          ((liftedOrbitCommaChart p X).app (op ⦋0⦌) (chartTag p X a.down)) := by
      change (orbitCommaSymmetry p X).hom.app (op ⦋0⦌)
          ((liftedOrbitCommaChart p X).app (op ⦋0⦌)
            ((chartIndexIso p X).hom.app (op ⦋0⦌) (discreteVertex a))) = _
      rw [chartIndexIso_vertex]
    erw [hv, orbitCommaEvaluation_leg]
    rw [productIndexCone, reindex_leg, liftedOppositeCone, postcomp_leg]
    have h := (opp_leg (finiteOrbitCone p X) (SSet.yonedaEquiv (discreteNerveVertex _ a))).trans
      (congrArg opObjEquiv.symm (finiteOrbitCone_leg p X a))
    exact (congrArg (fun z ↦ (liftedOppositeIso (nerve (FiniteSite p))).inv.app _ z) h).symm

/-- The restriction cone of a finite-site space sheaf on the actual outgoing
orbit-probe category over the finite action. Its apex is the sheaf value at
the finite action. -/
def nativeOrbitRestrictionCone (G : (finiteInfinitySheaves p) _⦋0⦌) :
    simplicialLeftCone
      (relativeCoLink ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))))
        (SSet.const (siteVertex X) : Δ[0] ⟶ Index (D := FiniteSite p))) ⟶ spaces.{0} :=
  orbitCommaEvaluation p X ≫ (functionSpaceVertexEquiv _ _).symm G.val

/-- The chart restriction is the existing product cone, with the literal
restriction along each chosen inclusion as its edge. -/
theorem nativeOrbitRestrictionCone_chart (G : (finiteInfinitySheaves p) _⦋0⦌) :
    simplicialLeftConeFunctor.map (orbitRestrictionChart p X) ≫ nativeOrbitRestrictionCone p X G =
      finiteOrbitValueCone p X G := by
  rw [nativeOrbitRestrictionCone, ← Category.assoc, chartToCoLink_cone]
  rfl

/-- A finite-site space sheaf sends the outgoing orbit probes to a limit
cone. The discrete chart identifies this limit with its orbit product,
also when the action is empty. -/
theorem isLimitDiagram_nativeOrbitRestrictionCone (G : (finiteInfinitySheaves p) _⦋0⦌) :
    IsLimitDiagram (nativeOrbitRestrictionCone p X G) := by
  apply (isLimitDiagram_restrict_iff_of_op_cofinal
    ((isLeftCofinal_iff_isCofinal_opFunctor _).1 (isLeftCofinal_orbitRestrictionChart p X)) _).2
  change IsLimitDiagram (simplicialLeftConeFunctor.map (orbitRestrictionChart p X) ≫
    nativeOrbitRestrictionCone p X G)
  rw [nativeOrbitRestrictionCone_chart]
  exact isProductDiagram_finiteOrbitValueCone p X G


private theorem orbitInclusion_obj_injective : Function.Injective (orbitInclusion p).obj := by
  intro a b h
  have f : a ⟶ b := (orbitInclusion p).preimage (eqToHom h)
  have g : b ⟶ a := (orbitInclusion p).preimage (eqToHom h.symm)
  cases a
  cases b
  congr
  exact le_antisymm (le_of_hom g) (le_of_hom f)

private theorem mono_orbitIndexMap : Mono (orbitIndexMap p) := by
  let i₀ : WielandObj p ⥤ FiniteSite p := orbitInclusion p
  let : i₀.Faithful :=
    ((orbitActionsFullyFaithful p).comp ((finiteSiteEquiv p).symm.fullyFaithfulFunctor)).faithful
  let : Mono (nerveMap i₀) :=
    ReedyStage.mono_nerveMap_of_obj_injective i₀ (orbitInclusion_obj_injective p)
  let j := SSet.opFunctor.map (nerveMap (orbitInclusion p))
  change Mono (U.map j)
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  intro x y h
  apply ULift.ext
  apply SSet.opObjEquiv.injective
  let i := nerveMap (orbitInclusion p)
  exact (mono_iff_injective (i.app _)).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance _)
    (congrArg (fun z ↦ SSet.opObjEquiv z.down) h)

private theorem full_lifted_orbit_nerve :
    IsFullOnVertices (U.map (nerveMap (orbitInclusion p).op)) := by
  apply IsFullOnVertices.of_le
  intro n σ hσ
  let σ₀ : ComposableArrows (FiniteSite p)ᵒᵖ n.unop.len := σ.down
  have hv (i : Fin (n.unop.len + 1)) :
      ∃ a : (WielandObj p)ᵒᵖ, (orbitInclusion p).op.obj a = σ₀.obj i := by
    let v : ⦋0⦌ ⟶ n.unop := SimplexCategory.const _ _ i
    obtain ⟨a, ha⟩ := hσ v
    refine ⟨a.down.obj 0, ?_⟩
    exact congrArg (fun z ↦ z.down.obj 0) ha
  let x (i : Fin (n.unop.len + 1)) := (hv i).choose
  let hx (i : Fin (n.unop.len + 1)) := (hv i).choose_spec
  let f (i : Fin n.unop.len) : x i.castSucc ⟶ x i.succ :=
    (orbitInclusion p).op.preimage
      (eqToHom (hx i.castSucc) ≫ σ₀.map' i.val (i.val + 1) ≫ eqToHom (hx i.succ).symm)
  refine ⟨ULift.up (ComposableArrows.mkOfObjOfMapSucc x f), ULift.ext ?_⟩
  change ComposableArrows.mkOfObjOfMapSucc x f ⋙ (orbitInclusion p).op = σ₀
  refine ComposableArrows.ext hx fun i hi ↦ ?_
  change (orbitInclusion p).op.map ((ComposableArrows.mkOfObjOfMapSucc x f).map' i (i + 1)) =
    eqToHom (hx _) ≫ σ₀.map' i (i + 1) ≫ eqToHom (hx _).symm
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi]
  exact (orbitInclusion p).op.map_preimage _

private theorem full_orbitIndexMap : IsFullOnVertices (orbitIndexMap p) := by
  let i := U.map (nerveMap (orbitInclusion p).op)
  let eA := U.mapIso (nerveOpIso (WielandObj p))
  let eB := U.mapIso (nerveOpIso (FiniteSite p))
  have h := (full_lifted_orbit_nerve p).comp_iso eB
  have he : eA.hom ≫ orbitIndexMap p = i ≫ eB.hom := (liftedOrbitRightKan_base (p := p)).symm
  rw [← he] at h
  unfold IsFullOnVertices at h ⊢
  have hr : Subcomplex.range (eA.hom ≫ orbitIndexMap p) = Subcomplex.range (orbitIndexMap p) := by
    apply le_antisymm
    · intro n σ hσ
      obtain ⟨a, ha⟩ := hσ
      exact ⟨eA.hom.app n a, ha⟩
    · intro n σ hσ
      obtain ⟨a, ha⟩ := hσ
      exact ⟨eA.inv.app n a, by rw [← NatTrans.comp_app_apply, Iso.inv_hom_id_assoc]; exact ha⟩
  have hp : rangeVertexProperty (eA.hom ≫ orbitIndexMap p) = rangeVertexProperty (orbitIndexMap p) := by
    funext y
    exact congrArg (fun S : (Index (D := FiniteSite p)).Subcomplex ↦
      HomotopyCategory.objEquiv y ∈ S.obj (op ⦋0⦌)) hr
  rwa [hr, hp] at h

private abbrev A := Index (D := WielandObj p)
private abbrev B := Index (D := FiniteSite p)
private abbrev Q := presheaves (nerve (WielandObj p))
private abbrev P := presheaves (nerve (FiniteSite p))
private abbrev D := spaces.{0}

private abbrev res := CoveringSievePlus.restrict (nerveMap (orbitInclusion p))

private instance : (B p).Quasicategory :=
  (quasicategory_ulift_iff _).2 quasicategory_op

private abbrev orbitProperty := rangeVertexProperty (orbitIndexMap p)

private def orbitFullIso :
    A p ≅ (fullSubcategory (B p) (orbitProperty p) : SSet.{1}) :=
  let : Mono (orbitIndexMap p) := mono_orbitIndexMap p
  fullOnVerticesIso _ (full_orbitIndexMap p)

private theorem orbitFullIso_ι :
    (orbitFullIso p).hom ≫ (fullSubcategory (B p) (orbitProperty p)).ι = orbitIndexMap p := by
  let : Mono (orbitIndexMap p) := mono_orbitIndexMap p
  exact fullOnVerticesIso_hom_ι _ _

private theorem isPointwiseRightKan_finiteOrbitSheaf
    (G : (finiteInfinitySheaves p) _⦋0⦌) :
    IsPointwiseRightKan (orbitProperty p) ((functionSpaceVertexEquiv (B p) D).symm G.val) := by
  intro x
  obtain ⟨X, rfl⟩ := OrdinaryPresheafDensity.siteVertex_surjective x
  let σ : Δ[0] ⟶ B p := SSet.yonedaEquiv.symm (siteVertex X)
  let i := (fullSubcategory (B p) (orbitProperty p)).ι
  let δ := orbitIndexMap p
  let S := simplicialUndercategoryProjection σ
  let E := orbitFullIso p
  have hpb : IsPullback (pullback.fst S δ) (pullback.snd S δ ≫ E.hom) S i := by
    apply (IsPullback.of_hasPullback S δ).of_iso (Iso.refl _) (Iso.refl _) E (Iso.refl _)
    · simp
    · simp
    · simp
    · simpa only [Iso.refl_hom, Category.comp_id] using (orbitFullIso_ι p).symm
  let β := hpb.isoPullback
  let F := (functionSpaceVertexEquiv (B p) D).symm G.val
  change IsLimitDiagram (coLinkEvaluation i σ ≫ F)
  apply (isLimitDiagram_restrict_iff_of_op_cofinal (g := β.hom) (isCofinal_of_isIso _) _).2
  have h : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ β.hom) ≫
      coLinkEvaluation i σ = coLinkEvaluation δ σ := by
    unfold coLinkEvaluation
    rw [← simplicialUndercategoryHomEquiv_naturality, hpb.isoPullback_hom_fst]
  rw [← Category.assoc, h]
  exact (congrArg (fun q : Δ[0] ⟶ B p ↦ IsLimitDiagram (coLinkEvaluation δ q ≫ F))
    (SSet.yonedaEquiv_symm_zero (siteVertex X)).symm).mp (isLimitDiagram_nativeOrbitRestrictionCone p X G)

private theorem bijective_pre_of_fullIso
    {A B D : SSet.{1}} [B.Quasicategory] [D.Quasicategory]
    {δ : A ⟶ B} (J : ObjectProperty B.HomotopyCategory)
    (E : A ≅ (fullSubcategory B J : SSet.{1}))
    (he : E.hom ≫ (fullSubcategory B J).ι = δ)
    (F G : B ⟶ D) (hG : IsPointwiseRightKan J G) :
    Function.Bijective ((mapHomotopyCategory ((MonoidalClosed.pre δ).app D)).map
      (X := HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F))
      (Y := HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G))) := by
  let FF : (mapHomotopyCategory ((MonoidalClosed.pre E.hom).app D)).FullyFaithful :=
    CoveringSievePlus.mapHomotopyCategory_fullyFaithful_of_iso
      ((MonoidalClosed.internalHom.mapIso E.op).app D)
  rw [← he, MonoidalClosed.pre_map, NatTrans.comp_app, mapHomotopyCategory_comp]
  exact (FF.map_bijective _ _).comp (bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan J F G hG)

private theorem bijective_orbitRestriction_of_finiteOrbitSheaf
    (G : (finiteInfinitySheaves p) _⦋0⦌)
    (hG : IsPointwiseRightKan (orbitProperty p) ((functionSpaceVertexEquiv (B p) D).symm G.val))
    (H : (P p).HomotopyCategory) :
    Function.Bijective ((mapHomotopyCategory (res p)).map (X := H) (Y := HomotopyCategory.mk G.val)) := by
  let F₀ := (functionSpaceVertexEquiv (B p) D).symm (HomotopyCategory.objEquiv H)
  let G₀ := (functionSpaceVertexEquiv (B p) D).symm G.val
  have hh : Function.Bijective ((mapHomotopyCategory (res p)).map
      (X := HomotopyCategory.mk (functionSpaceVertexEquiv (B p) D F₀))
      (Y := HomotopyCategory.mk (functionSpaceVertexEquiv (B p) D G₀))) :=
    bijective_pre_of_fullIso (orbitProperty p) (orbitFullIso p) (orbitFullIso_ι p) F₀ G₀ hG
  have hF : HomotopyCategory.mk (functionSpaceVertexEquiv (B p) D F₀) = H :=
    (congrArg HomotopyCategory.mk (Equiv.apply_symm_apply (functionSpaceVertexEquiv (B p) D) _)).trans
      (HomotopyCategory.objEquiv.symm_apply_apply H)
  have hG₀ : functionSpaceVertexEquiv (B p) D G₀ = G.val := Equiv.apply_symm_apply _ _
  rwa [hF, hG₀] at hh

private theorem isIso_orbitUnit_of_finiteOrbitSheaf
    {R : Q p ⟶ P p} (adj : mapHomotopyCategory (res p) ⊣ mapHomotopyCategory R)
    (G : (finiteInfinitySheaves p) _⦋0⦌)
    (hG : IsPointwiseRightKan (orbitProperty p) ((functionSpaceVertexEquiv (B p) D).symm G.val)) :
    IsIso (adj.unit.app (HomotopyCategory.mk G.val)) := by
  apply isIso_of_yoneda_map_bijective
  intro H
  let L := mapHomotopyCategory (res p)
  let G₀ := HomotopyCategory.mk G.val
  have h := (adj.homEquiv H (L.obj G₀)).bijective.comp
    (bijective_orbitRestriction_of_finiteOrbitSheaf p G hG H)
  convert h using 1
  funext f
  rw [Function.comp_apply, adj.homEquiv_unit]
  exact adj.unit.naturality f

/-- The chosen pointwise right Kan extension along the original inclusion. -/
def orbitRightExtension :
    presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p)) :=
  (HomotopyCategorySheaves.exists_restrict_rightAdjoint (nerveMap (orbitInclusion p))).choose

/-- The Book's right adjoint to the literal restriction has its pointwise Kan property. -/
theorem orbitRightExtension_pointwise :
    CoveringSievePlus.IsPointwiseRightExtensionFunctor
      ((SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p))))
      (orbitRightExtension p) :=
  (HomotopyCategorySheaves.exists_restrict_rightAdjoint (nerveMap (orbitInclusion p))).choose_spec.2

private theorem orbitRightExtension_adjunction :
    IsQuasicategoryLeftAdjoint (res p) (orbitRightExtension p) :=
  (HomotopyCategorySheaves.exists_restrict_rightAdjoint (nerveMap (orbitInclusion p))).choose_spec.1

private theorem exists_orbitRightExtension_unit :
    ∃ η : AdjunctionUnitTransformation (res p) (orbitRightExtension p), η.IsUnit :=
  (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 (orbitRightExtension_adjunction p)

/-- The unit of the chosen restriction and right-extension adjunction. -/
def orbitRightExtensionUnit :
    AdjunctionUnitTransformation (CoveringSievePlus.restrict (nerveMap (orbitInclusion p)))
      (orbitRightExtension p) :=
  (exists_orbitRightExtension_unit p).choose

private theorem orbitRightExtensionUnit_isUnit :
    (orbitRightExtensionUnit p).IsUnit :=
  (exists_orbitRightExtension_unit p).choose_spec

/-- The induced adjunction on homotopy categories with the same unit. -/
def orbitRightExtensionHoAdjunction :
    mapHomotopyCategory (CoveringSievePlus.restrict (nerveMap (orbitInclusion p))) ⊣
      mapHomotopyCategory (orbitRightExtension p) :=
  ordinaryAdjunction (orbitRightExtensionUnit p) (orbitRightExtensionUnit_isUnit p)

private theorem orbitRightExtensionHoAdjunction_unit (G : (P p) _⦋0⦌) :
    (orbitRightExtensionHoAdjunction p).unit.app (HomotopyCategory.mk G) =
      HomotopyCategory.homMk ((orbitRightExtensionUnit p).component G) :=
  ordinaryAdjunction_unit_app _ _ _

/-- The actual presheaf unit is an equivalence at each finite-site space sheaf. -/
theorem isIso_orbitRightExtensionUnit (G : (finiteInfinitySheaves p) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk ((orbitRightExtensionUnit p).component G.val)) := by
  rw [← orbitRightExtensionHoAdjunction_unit]
  exact isIso_orbitUnit_of_finiteOrbitSheaf p (orbitRightExtensionHoAdjunction p) G
    (isPointwiseRightKan_finiteOrbitSheaf p G)

/-- Evaluating the actual unit at any finite action, including the empty action,
gives an equivalence of spaces. -/
theorem isIso_evaluation_orbitRightExtensionUnit
    (X : FiniteSite p) (G : (finiteInfinitySheaves p) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (((orbitRightExtensionUnit p).component G.val).map
      (presheaves.evaluation (C := nerve (FiniteSite p)) (nerveEquiv.symm X)))) := by
  let : IsIso (HomotopyCategory.homMk ((orbitRightExtensionUnit p).component G.val)) :=
    isIso_orbitRightExtensionUnit p G
  rw [← mapHomotopyCategory_map_homMk]
  infer_instance

/-- Restricting the actual presheaf unit to finite-site space sheaves gives a
natural transformation from their inclusion to restriction followed by right extension. -/
def finiteSheafOrbitRightExtensionUnit :
    SSet.Homotopy
      ((SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι ≫ 𝟙 (presheaves (nerve (FiniteSite p))))
      ((SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι ≫
        (CoveringSievePlus.restrict (nerveMap (orbitInclusion p)) ≫ orbitRightExtension p)) :=
  SliceClassification.homotopyPrecomp (SiteSheaves.sheavesOnSite (finiteInfinityTopology p)).ι (orbitRightExtensionUnit p)

/-- This natural transformation is a natural equivalence. -/
theorem isIso_finiteSheafOrbitRightExtensionUnit :
    IsIso (HomotopyCategory.homMk ((functorSimplicialSetEdgeEquiv _ _).symm
      (finiteSheafOrbitRightExtensionUnit p))) := by
  refine SliceClassification.isIso_homMk_of_homEdge _ fun G ↦ ?_
  unfold finiteSheafOrbitRightExtensionUnit
  rw [SliceClassification.homEdge_homotopyPrecomp]
  have h : SliceClassification.homEdge (orbitRightExtensionUnit p) G.val =
      (orbitRightExtensionUnit p).component G.val := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [SliceClassification.homEdge_yoneda]
    exact ((orbitRightExtensionUnit p).component_yoneda G.val).symm
  erw [h]
  exact isIso_orbitRightExtensionUnit p G

private abbrev eval {D : SSet.{1}} (x : D _⦋0⦌) :=
  mapHomotopyCategory (evalAtVertex x spaces.{0})

private theorem evalValue {D : SSet.{1}} (x : D _⦋0⦌) (F : ((ihom D).obj spaces.{0}) _⦋0⦌) :
    (evalAtVertex x spaces.{0}).app (op ⦋0⦌) F =
      ((functionSpaceVertexEquiv _ _).symm F).app (op ⦋0⦌) x := by
  have h := eval_functionSpaceVertex ((functionSpaceVertexEquiv D spaces.{0}).symm F) x
  rwa [Equiv.apply_symm_apply] at h

private def restrictionAlong {D : SSet.{1}} {x y : D _⦋0⦌} (e : Edge x y)
    (F : ((ihom D).obj spaces.{0}).HomotopyCategory) :
    (eval x).obj F ⟶ (eval y).obj F :=
  let F₀ := HomotopyCategory.objEquiv F
  HomotopyCategory.homMk
    ((e.map ((functionSpaceVertexEquiv _ _).symm F₀)).ofEq (evalValue x F₀).symm (evalValue y F₀).symm)

private theorem restrictionAlong_natural {D : SSet.{1}} {x y : D _⦋0⦌} (e : Edge x y)
    {F G : ((ihom D).obj spaces.{0}).HomotopyCategory} (f : F ⟶ G) :
    restrictionAlong e F ≫ (eval y).map f = (eval x).map f ≫ restrictionAlong e G := by
  obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  let F₀ := HomotopyCategory.objEquiv F
  let G₀ := HomotopyCategory.objEquiv G
  let g' := g.ofEq
    (Equiv.apply_symm_apply (functionSpaceVertexEquiv D spaces.{0}) F₀).symm
    (Equiv.apply_symm_apply (functionSpaceVertexEquiv D spaces.{0}) G₀).symm
  have he (z : D _⦋0⦌) : (g.map (evalAtVertex z spaces.{0})) =
      (functionSpaceEdgeValue g' z).ofEq (evalValue z F₀).symm (evalValue z G₀).symm := by
    apply Edge.ext
    rfl
  unfold eval
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, he x, he y]
  simp only [restrictionAlong, homMk_ofEq, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  have h := functionSpaceEdgeValue_naturality g' e
  simpa only [Category.assoc] using congrArg
    (fun u ↦ eqToHom (congrArg HomotopyCategory.mk (evalValue x F₀)) ≫
      u ≫ eqToHom (congrArg HomotopyCategory.mk (evalValue y G₀).symm)) h


private abbrev evalFinite (X : FiniteSite p) : (P p).HomotopyCategory ⥤ spaces.{0}.HomotopyCategory :=
  eval (siteVertex X)

private abbrev evalOrbit (a : WielandObj p) : (Q p).HomotopyCategory ⥤ spaces.{0}.HomotopyCategory :=
  eval (siteVertex a)

private theorem eval_res (a : WielandObj p) :
    mapHomotopyCategory (res p) ⋙ evalOrbit p a = evalFinite p ((orbitInclusion p).obj a) := by
  rw [← mapHomotopyCategory_comp]
  let i := (SSet.uliftFunctor.{1, 0}).map (SSet.opFunctor.map (nerveMap (orbitInclusion p)))
  have h := ToposSpaceTensoring.pre_comp_evalAtVertex (X := spaces.{0}) i (siteVertex a)
  have hv : i.app (op ⦋0⦌) (siteVertex a) = siteVertex ((orbitInclusion p).obj a) :=
    ULift.ext (SSet.opObjEquiv.injective (ComposableArrows.ext₀ rfl))
  rw [hv] at h
  exact congrArg mapHomotopyCategory h


private def eval_res_iso (a : WielandObj p) :
    mapHomotopyCategory (res p) ⋙ evalOrbit p a ≅ evalFinite p ((orbitInclusion p).obj a) :=
  eqToIso (eval_res p a)

private abbrev leg {X : FiniteSite p} {a : WielandObj p} (f : (orbitInclusion p).obj a ⟶ X) :
    Edge (X := B p) (siteVertex X) (siteVertex ((orbitInclusion p).obj a)) :=
  SiteSheaves.uliftEdge (opEdge (nerve.edgeMk f))

/-- Restriction of a finite-site presheaf along an original orbit probe, with
the target written as evaluation of the presheaf restricted to the orbit site. -/
def orbitProbeRestriction
    (G : (presheaves (nerve (FiniteSite p))).HomotopyCategory)
    {X : FiniteSite p} {a : WielandObj p} (f : (orbitInclusion p).obj a ⟶ X) :
    (mapHomotopyCategory (presheaves.evaluation (C := nerve (FiniteSite p)) (nerveEquiv.symm X))).obj G ⟶
      (mapHomotopyCategory (presheaves.evaluation (C := nerve (WielandObj p)) (nerveEquiv.symm a))).obj
        ((mapHomotopyCategory (CoveringSievePlus.restrict (nerveMap (orbitInclusion p)))).obj G) :=
  restrictionAlong (leg p f) G ≫ (eval_res_iso p a).inv.app G

/-- The projection from the right-extension value is obtained by restricting
along the actual orbit probe and evaluating the adjunction counit. -/
def orbitRightExtensionProjection
    {R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p))}
    (adj : mapHomotopyCategory (CoveringSievePlus.restrict (nerveMap (orbitInclusion p))) ⊣ mapHomotopyCategory R)
    (F : (presheaves (nerve (WielandObj p))).HomotopyCategory)
    {X : FiniteSite p} {a : WielandObj p} (f : (orbitInclusion p).obj a ⟶ X) :
    (mapHomotopyCategory (presheaves.evaluation (C := nerve (FiniteSite p)) (nerveEquiv.symm X))).obj
      ((mapHomotopyCategory R).obj F) ⟶
        (mapHomotopyCategory (presheaves.evaluation (C := nerve (WielandObj p)) (nerveEquiv.symm a))).obj F :=
  restrictionAlong (leg p f) ((mapHomotopyCategory R).obj F) ≫
    (eval_res_iso p a).inv.app ((mapHomotopyCategory R).obj F) ≫ (evalOrbit p a).map (adj.counit.app F)

/-- Composing the actual unit with a probe projection recovers the original
restriction. This is valid for every orbit probe, including the chosen chart. -/
theorem orbitRightExtensionUnit_projection
    {R : presheaves (nerve (WielandObj p)) ⟶ presheaves (nerve (FiniteSite p))}
    (adj : mapHomotopyCategory (CoveringSievePlus.restrict (nerveMap (orbitInclusion p))) ⊣ mapHomotopyCategory R)
    (G : (presheaves (nerve (FiniteSite p))).HomotopyCategory)
    {X : FiniteSite p} {a : WielandObj p} (f : (orbitInclusion p).obj a ⟶ X) :
    (mapHomotopyCategory (presheaves.evaluation (C := nerve (FiniteSite p)) (nerveEquiv.symm X))).map (adj.unit.app G) ≫
      orbitRightExtensionProjection p (R := R) adj
        ((mapHomotopyCategory (CoveringSievePlus.restrict (nerveMap (orbitInclusion p)))).obj G) f =
      orbitProbeRestriction p G f := by
  change (evalFinite p X).map (adj.unit.app G) ≫
      orbitRightExtensionProjection p (R := R) adj ((mapHomotopyCategory (res p)).obj G) f =
      restrictionAlong (leg p f) G ≫ (eval_res_iso p a).inv.app G
  rw [orbitRightExtensionProjection, ← Category.assoc, ← Category.assoc]
  erw [← restrictionAlong_natural (leg p f) (adj.unit.app G), Category.assoc]
  simp only [Category.assoc]
  have h := (eval_res_iso p a).inv.naturality_assoc (adj.unit.app G)
    ((evalOrbit p a).map (adj.counit.app ((mapHomotopyCategory (res p)).obj G)))
  erw [h]
  have h' := congrArg (fun k ↦ (evalOrbit p a).map k) (adj.left_triangle_components G)
  simp only [Functor.map_comp] at h'
  erw [h']
  erw [(evalOrbit p a).map_id, Category.comp_id]
  rfl


/-- The component of the chosen simplicial unit, evaluated at the finite
action, followed by a probe projection is the original restriction. -/
theorem orbitRightExtensionUnit_eval_comp_projection
    (G : (finiteInfinitySheaves p) _⦋0⦌)
    {X : FiniteSite p} {a : WielandObj p} (f : (orbitInclusion p).obj a ⟶ X) :
    HomotopyCategory.homMk (((orbitRightExtensionUnit p).component G.val).map
      (presheaves.evaluation (C := nerve (FiniteSite p)) (nerveEquiv.symm X))) ≫
      orbitRightExtensionProjection p (R := orbitRightExtension p) (orbitRightExtensionHoAdjunction p)
        ((mapHomotopyCategory (CoveringSievePlus.restrict (nerveMap (orbitInclusion p)))).obj
          (HomotopyCategory.mk G.val)) f =
      orbitProbeRestriction p (HomotopyCategory.mk G.val) f := by
  rw [← mapHomotopyCategory_map_homMk, ← orbitRightExtensionHoAdjunction_unit]
  exact orbitRightExtensionUnit_projection p (R := orbitRightExtension p)
    (orbitRightExtensionHoAdjunction p) (HomotopyCategory.mk G.val) f

end

end HigherToposTheory.WielandProfiniteSite.SieveComponents
