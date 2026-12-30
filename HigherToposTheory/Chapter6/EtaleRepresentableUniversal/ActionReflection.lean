module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionPath
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionCylinder
import all HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionEquiv
import HigherToposTheory.Chapter6.LargeSheafificationCovering
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.ArrowSquares

section
/-! HTT 6.3.5.26, p. 630. Reflection in the representable test. -/

open CategoryTheory CartesianMonoidalCategory MonoidalClosed MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.SiteSheaves (uliftEdge)
open scoped Simplicial

universe u v
namespace HigherToposTheory.EtaleRepresentableUniversal
set_option backward.isDefEq.respectTransparency false

private theorem reverseEdge {A C : SSet.{v}} (ψ : A ⟶ C.op) (φ : A.op ⟶ C)
    (h : SSet.opFunctor.map ψ = φ ≫ (SSet.opFunctorCompOpFunctorIso.app C).inv)
    (d : Δ[1] ⟶ A) :
    (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
      ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map d ≫ φ) = d ≫ ψ := by
  have hi : (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
      SSet.opFunctorCompOpFunctorIso.inv.app Δ[1] := by
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply SSet.opObjEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.opIso_inv_app_hom_apply,
      SSet.opFunctor_map, Equiv.apply_symm_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply,
      Fin.rev_rev]
    rfl
  have hk : φ = SSet.opFunctor.map ψ ≫ (SSet.opFunctorCompOpFunctorIso.app C).hom := by
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hk, ← Functor.map_comp_assoc, Functor.map_comp, Functor.map_comp, ← Category.assoc, hi]
  rfl

variable {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
  {X t : Z _⦋0⦌} (f : Z.Edge X t)
local notation "D" => (SSet.yonedaEquiv.symm (SSet.Edge.edge (uliftEdge f)))
local notation "Sh" => (largeSheaves Z : SSet)

private theorem sliceEdgeEq :
    D ≫ sliceRepresentableSheafFunctor hZ =
      lTopRepresentableEdge (X := etaleSliceObj hZ t) (Y := etaleSliceObj hZ X)
        (isInverseImageFunctor_etaleSliceMap hZ f) ≫ lTopSheafRestriction hZ := by
  unfold sliceRepresentableSheafFunctor lTopRepresentableEdge
  rw [lTopEdge_etaleSliceMap, yonedaEquiv_symm_etaleSliceEdge, opLiftedEdgeMap,
    liftEdge26, Category.assoc, ← Category.assoc D]
  rw [Category.assoc _ _ (etaleSliceFunctor hZ), Category.assoc _ lTopYoneda]
  rw [← Category.assoc (stdSimplex.opIso ⦋1⦌).inv, reverseEdge _ _ (opFunctor_map_etaleSliceOpFunctor_eq hZ)]

private theorem preEval {I J B : SSet.{v}} (i : J ⟶ I) (t : J _⦋0⦌) :
    (pre i).app B ≫ evalAtVertex t B = evalAtVertex (i.app (op ⦋0⦌) t) B := by
  rw [comp_evalAtVertex, ← Category.id_comp ((pre i).app B), uncurry_pre_app,
    uncurry_id_eq_ev, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
    ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

private theorem smallEdge {a b c d : spaces.{u + 1} _⦋0⦌} (e : Edge a b) (g : Edge c d)
    (he : e.edge = g.edge) (h : ∀ y, HasEssentiallySmallFiberAt (spacesHom e).hom y) :
    ∀ y, HasEssentiallySmallFiberAt (spacesHom g).hom y := by
  obtain rfl : a = c := by rw [← e.src_eq, he, g.src_eq]
  obtain rfl : b = d := by rw [← e.tgt_eq, he, g.tgt_eq]
  obtain rfl := Edge.ext he
  exact h

private theorem sliceSmall {a b : Sh _⦋0⦌} (e : Edge a b)
    (he : SSet.yonedaEquiv.symm e.edge = D ≫ sliceRepresentableSheafFunctor hZ)
    (W : Z _⦋0⦌) :
    ∀ y, HasEssentiallySmallFiberAt (presheaves.kanValueMap (e.map (largeSheaves Z).ι) W).hom y := by
  obtain ⟨π, hπ, het⟩ := isEtaleLeftGeometricMorphism_etaleSliceMap hZ f
  have hs := hasEssentiallySmallFiberAt_lTopRepresentableEdge_of_isEtale
    (X := etaleSliceObj hZ t) (Y := etaleSliceObj hZ X) π het (etaleSliceObj hZ W)
  refine smallEdge _ (presheaves.valueEdge (e.map (largeSheaves Z).ι) W) ?_ hs
  have hrep : lTopRepresentableEdge (X := etaleSliceObj hZ t) (Y := etaleSliceObj hZ X)
      (.of_geometricMorphism π) = lTopRepresentableEdge (X := etaleSliceObj hZ t)
        (Y := etaleSliceObj hZ X) (isInverseImageFunctor_etaleSliceMap hZ f) := by
    unfold lTopRepresentableEdge
    simp only [hπ]
  rw [Edge.mk'_edge, hrep, lTopVertex_etaleSliceObj]
  change _ = ((evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}).app _
    ((largeSheaves Z).ι.app _ e.edge))
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    he, sliceEdgeEq, Category.assoc, Category.assoc, lTopSheafRestriction_ι_assoc,
    Category.assoc, preEval]
  rfl

variable [Z.Quasicategory]
local notation "Arr" => (Functor.obj (ihom Δ[1]) Sh)
local notation "jSrc" => (SSet.functionSpaceVertexEquiv _ _ (D ≫ smallToLargeSheaves Z))
local notation "rTgt" => (SSet.functionSpaceVertexEquiv _ _ (D ≫ sliceRepresentableSheafFunctor hZ))

private theorem comparisonIso {a b c : Arr _⦋0⦌} (pb : Edge b c)
    (hp : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm pb.edge)))
    (φ : Edge a b) (e : Edge a c)
    (ha : SSet.yonedaEquiv.symm (e.map (arrowEndpoint Sh 0)).edge = D ≫ smallToLargeSheaves Z)
    (hα : SSet.yonedaEquiv.symm (pb.map (arrowEndpoint Sh 1)).edge =
      D ≫ sliceRepresentableSheafFunctor hZ)
    (hπ : ∀ W : Z _⦋0⦌, Function.Bijective (mapπ₀ (spacesHom
      (((φ.map (arrowEndpoint Sh 0)).map (largeSheaves Z).ι).map
        (evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}))).hom)) :
    IsIso (homMk (φ.map (arrowEndpoint Sh 0))) := by
  obtain ⟨_, hL⟩ := exists_leftAdjoint_largeSheaves_ι Z
  have hs := isPullbackSquare_comp_largeSheaves_ι hL ((isPullbackSquare_swap _).2 hp)
  have he : (e.map (arrowEndpoint Sh 0)).edge = ((uliftEdge f).map (smallToLargeSheaves Z)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [ha, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have hx := (e.map (arrowEndpoint Sh 0)).src_eq.symm.trans ((congrArg ((Sh).δ 1) he).trans
    ((uliftEdge f).map (smallToLargeSheaves Z)).src_eq)
  have hk := (e.map (arrowEndpoint Sh 0)).tgt_eq.symm.trans ((congrArg ((Sh).δ 0) he).trans
    ((uliftEdge f).map (smallToLargeSheaves Z)).tgt_eq)
  have hK : HasEssentiallySmallValues (((arrowEndpoint Sh 0).app (op ⦋0⦌) c).1) := by
    rw [hk]
    exact hasEssentiallySmallValues_printedYonedaEmbedding
      (InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos hZ) (ULift.up t)
  have hB := hasEssentiallySmallValues_of_isPullbackSquare hs
    ((isSquareWithSides_uncurry_edge pb).swapSelfProduct.comp (largeSheaves Z).ι)
    (sliceSmall hZ f _ hα) hK
  refine isIso_homMk_of_bijective_mapπ₀_representable hZ X _ _ ?_ (fun W ↦ hB
    (printedYonedaEvaluationVertex W)) _ hπ
  rw [hx]
  rfl

/-- A strict factorization of the given edge through a Cartesian lift
over its own base edge. The comparison lies over a degenerate edge. -/
private theorem factorStrict {E B : SSet.{v}} (p : E ⟶ B)
    (hp : IsCartesianFibration p) {x y : E _⦋0⦌} (e : Edge x y) :
    ∃ (b : E _⦋0⦌) (pb : Edge b y) (φ : Edge x b) (T : Edge.CompStruct φ pb e),
      IsCartesianEdge p (SSet.yonedaEquiv.symm pb.edge) ∧
      p.app (op ⦋2⦌) T.simplex = (Edge.CompStruct.idComp (e.map p)).simplex := by
  obtain ⟨g, hg, hg', hc⟩ := hp.2 (SSet.yonedaEquiv.symm e.edge ≫ p)
    (SSet.yonedaEquiv.symm y) (by rw [← Category.assoc, e.δ_zero_yonedaEquiv_symm])
  let b := E.δ 1 (SSet.yonedaEquiv g)
  let pb : Edge b y := Edge.mk (SSet.yonedaEquiv g) rfl
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hg, Equiv.apply_symm_apply])
  have hpb : SSet.yonedaEquiv.symm pb.edge = g := Equiv.symm_apply_apply _ _
  let t := Edge.CompStruct.idComp (e.map p)
  obtain ⟨σ, h₀, h₁, hσ⟩ := hc.exists_triangle (SSet.yonedaEquiv.symm e.edge)
    (by rw [e.δ_zero_yonedaEquiv_symm, hg]) (SSet.yonedaEquiv.symm t.simplex)
    (by rw [t.δ_zero_yonedaEquiv_symm, hg', SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [t.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]; rfl)
  rw [← hpb] at h₀ hc
  let φ : Edge x b := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, show SSet.stdSimplex.δ.{v} (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) from
      CosimplicialObject.δ_comp_δ SSet.stdSimplex (i := 1) (j := 1) le_rfl,
      Category.assoc, h₁, e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, show SSet.stdSimplex.δ.{v} (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) from
      CosimplicialObject.δ_comp_δ SSet.stdSimplex (i := 0) (j := 1) (by decide),
      Category.assoc, h₀, pb.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  refine ⟨b, pb, φ, Edge.CompStruct.mk (SSet.yonedaEquiv σ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]), hc, ?_⟩
  change p.app _ (SSet.yonedaEquiv σ) = t.simplex
  rw [← SSet.yonedaEquiv_comp, hσ, Equiv.apply_symm_apply]

/-- Test all actual comparison triangles in the arrow category of spaces.
The third side is the evaluated square and the base triangle is degenerate. -/
private def ComponentTest {C : SSet.{v}} {a c : ((ihom Δ[1]).obj C) _⦋0⦌}
    (e : Edge a c) (P : ∀ {x y : C _⦋0⦌}, Edge x y → Prop) : Prop :=
  ∀ {b : ((ihom Δ[1]).obj C) _⦋0⦌} (pb : Edge b c) (φ : Edge a b) (T : Edge.CompStruct φ pb e),
    IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm pb.edge)) →
    (arrowEndpoint C 1).app (op ⦋2⦌) T.simplex =
      (Edge.CompStruct.idComp (e.map (arrowEndpoint C 1))).simplex →
    P (φ.map (arrowEndpoint C 0))

private theorem basePost {C B : SSet.{v}} (F : C ⟶ B)
    {a b c : ((ihom Δ[1]).obj C) _⦋0⦌} {pb : Edge b c} {φ : Edge a b} {e : Edge a c}
    (T : Edge.CompStruct φ pb e)
    (h : (arrowEndpoint C 1).app (op ⦋2⦌) T.simplex =
      (Edge.CompStruct.idComp (e.map (arrowEndpoint C 1))).simplex) :
    (arrowEndpoint B 1).app (op ⦋2⦌) (T.map ((ihom Δ[1]).map F)).simplex =
      (Edge.CompStruct.idComp ((e.map ((ihom Δ[1]).map F)).map (arrowEndpoint B 1))).simplex := by
  simp only [Edge.CompStruct.map_simplex, Edge.CompStruct.idComp_simplex, Edge.map_edge] at h ⊢
  have hh (i : SimplexCategoryᵒᵖ) (x : ((ihom Δ[1]).obj C).obj i) :
      (arrowEndpoint B 1).app i (((ihom Δ[1]).map F).app i x) =
      F.app i ((arrowEndpoint C 1).app i x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 1 F) i) x
  rw [hh, hh, h]
  exact (ConcreteCategory.congr_hom (F.naturality (SimplexCategory.σ (0 : Fin 2)).op) _)

private theorem degenerateBase {E B : SSet.{v}} [B.Quasicategory] (p : E ⟶ B)
    {a b c : E _⦋0⦌} {pb : Edge b c} {φ : Edge a b} {e : Edge a c}
    (T : Edge.CompStruct φ pb e)
    (h : p.app (op ⦋2⦌) T.simplex = (Edge.CompStruct.idComp (e.map p)).simplex) :
    p.app (op ⦋0⦌) a = p.app (op ⦋0⦌) b ∧ IsIso (homMk (φ.map p)) := by
  have he := (T.map p).d₂.symm.trans ((congrArg (B.δ 2) h).trans
    (Edge.CompStruct.idComp (e.map p)).d₂)
  refine ⟨((Edge.id _).tgt_eq.symm.trans ((congrArg (B.δ 0) he.symm).trans (φ.map p).tgt_eq)),
    isIso_homMk_of_edge_eq (Edge.id (p.app _ a)) _ he.symm ?_⟩
  simp
  infer_instance

private noncomputable abbrev evalSheaf (W : Z _⦋0⦌) : Sh ⟶ spaces.{u + 1} :=
  (largeSheaves Z).ι ≫ evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}

private theorem reflectEdge {a c : Arr _⦋0⦌} (e : Edge a c)
    (ha : SSet.yonedaEquiv.symm (e.map (arrowEndpoint Sh 0)).edge = D ≫ smallToLargeSheaves Z)
    (hr : SSet.yonedaEquiv.symm (e.map (arrowEndpoint Sh 1)).edge =
      D ≫ sliceRepresentableSheafFunctor hZ)
    (test : ∀ W : Z _⦋0⦌, ComponentTest (e.map ((ihom Δ[1]).map (evalSheaf W)))
      (fun g ↦ Function.Bijective (mapπ₀ (spacesHom g).hom))) :
    IsCartesianHom (arrowEndpoint Sh 1) (homMk e) := by
  let : FunctorToTypes.Small.{u + 1} (Δ[0] : SSet.{u + 2}) := fun d ↦ by
    let : Finite ((Δ[0] : SSet.{u + 2}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hp : IsCartesianFibration (arrowEndpoint Sh 1) :=
    ((isInfinityTopos_largeSheaves hZ).hasSmallUniversalColimits_anyUniverse Δ[0]).1
  have : InnerFibration (arrowEndpoint Sh 1) := hp.innerFibration
  have : (Arr).Quasicategory := functorSimplicialSet_quasicategory _ Sh
  obtain ⟨b, pb, φ, T, hc, h⟩ := factorStrict _ hp e
  have hpb := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hc
  have hcart := (isCartesianHom_homMk_iff (p := arrowEndpoint Sh 1) pb).2 hc
  rw [← HomotopyCategory.homMk_comp_homMk T, hcart.comp_iff]
  obtain ⟨-, hi⟩ := degenerateBase _ T h
  have hα := (T.map (arrowEndpoint Sh 1)).d₀.symm.trans ((congrArg ((Sh).δ 0) h).trans
    (Edge.CompStruct.idComp (e.map (arrowEndpoint Sh 1))).d₀)
  refine isCartesianHom_of_isIso (isIso_arrowHom _ (comparisonIso hZ f pb hpb φ e ha
    ((congrArg SSet.yonedaEquiv.symm hα).trans hr) ?_) hi)
  intro W
  let F := evalSheaf W
  let G := (ihom Δ[1]).map F
  obtain ⟨_, hL⟩ := exists_leftAdjoint_largeSheaves_ι Z
  have hpb' : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm (pb.map G).edge)) := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right]
    unfold F evalSheaf
    rw [← Category.assoc]
    exact isPullbackSquare_comp_evalAtVertex (isPullbackSquare_comp_largeSheaves_ι hL hpb) _
  have ht := test W (pb.map G) (φ.map G) (T.map G) hpb' (basePost F T h)
  refine bijective_mapπ₀_spacesHom_of_edge_eq _ _ ?_ ht
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 0 F) _) φ.edge

open scoped CategoryTheory.Prod

private theorem transposeReflect (e : Edge jSrc rTgt)
    (test : ∀ W : Z _⦋0⦌,
      let s := uncurry (SSet.yonedaEquiv.symm e.edge)
      let g := Edge.mk' (SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ s)))
      ComponentTest (g.map ((ihom Δ[1]).map (evalSheaf W)))
        (fun k ↦ Function.Bijective (mapπ₀ (spacesHom k).hom))) :
    IsCartesianHom (arrowEndpoint Sh 1) (homMk e) := by
  let s := uncurry (SSet.yonedaEquiv.symm e.edge)
  let g := Edge.mk' (SSet.yonedaEquiv (curry ((β_ _ _).hom ≫ s)))
  have hg : uncurry (SSet.yonedaEquiv.symm g.edge) = (β_ _ _).hom ≫ s := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, uncurry_curry]
  have : InnerFibration (arrowEndpoint Sh 1) := arrowTarget_innerFibration
  have : (Arr).Quasicategory := functorSimplicialSet_quasicategory _ Sh
  rw [isCartesianHom_homMk_iff, isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    ← isPullbackSquare_swap, ← hg, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare,
    ← isCartesianHom_homMk_iff]
  have hs := (isSquareWithSides_uncurry_edge e).swapSelfProduct
  have ht := isSquareWithSides_uncurry_edge g
  rw [hg] at ht
  refine reflectEdge hZ f g ?_ ?_ test
  · rw [ht.top, ← hs.top, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
    exact Equiv.symm_apply_apply (SSet.functionSpaceVertexEquiv _ _) _
  · rw [ht.bottom, ← hs.bottom, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
    exact Equiv.symm_apply_apply (SSet.functionSpaceVertexEquiv _ _) _

private theorem liftBij {x y : spaces.{u + 1} _⦋0⦌} (k : Edge x y)
    (h : Function.Bijective (mapπ₀ (spacesHom ((uliftEdge k).map spacesValueUniverseLift)).hom)) :
    Function.Bijective (mapπ₀ (spacesHom k).hom) := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  change Edge (spaces.ofKan A) (spaces.ofKan B) at k
  have he : (spacesEdgeOfHom (spacesHom k)).edge = k.edge :=
    congrArg Edge.edge (spacesEdgeOfHom_spacesHom k)
  have hn := kanLiftPi0Equiv_naturality (spacesHom k)
    ((uliftEdge k).map spacesValueUniverseLift) (by rw [he]; rfl)
  have hfun : mapπ₀ (spacesHom k).hom = (kanLiftPi0Equiv B).symm ∘
      mapπ₀ (spacesHom ((uliftEdge k).map spacesValueUniverseLift)).hom ∘ kanLiftPi0Equiv A := by
    funext z
    exact ((kanLiftPi0Equiv B).symm_apply_eq.mpr (hn z)).symm
  rw [hfun]
  exact (kanLiftPi0Equiv B).symm.bijective.comp (h.comp (kanLiftPi0Equiv A).bijective)

private noncomputable abbrev liftArr :
    U26.obj ((ihom I26).obj spaces.{u + 1}) ⟶ arrows26 :=
  IndAmbient.liftArrows _ ≫ (ihom J26).map spacesValueUniverseLift

private theorem liftEndpoint (i : Fin 2) :
    liftArr.{u} ≫ arrowEndpoint spaces.{u + 2} i =
      U26.map (arrowEndpoint spaces.{u + 1} i) ≫ spacesValueUniverseLift := by
  rw [liftArr, Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
    ← Category.assoc, IndAmbient.liftArrows_endpoint]

private theorem liftSquare {a b : ((ihom I26).obj spaces.{u + 1}) _⦋0⦌} (e : Edge a b) :
    uncurry (SSet.yonedaEquiv.symm ((uliftEdge e).map liftArr).edge) =
      product26 ≫ U26.map (uncurry (SSet.yonedaEquiv.symm e.edge)) ≫ spacesValueUniverseLift := by
  have he : SSet.yonedaEquiv.symm (uliftEdge e).edge =
      interval26 ≫ U26.map (SSet.yonedaEquiv.symm e.edge) :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (yonedaEquiv_uliftStdIso_inv_map e.edge).symm)
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he, liftArr, Category.assoc,
    ← Category.assoc (U26.map _) _ ((ihom J26).map spacesValueUniverseLift),
    ← Category.assoc _ _ ((ihom J26).map spacesValueUniverseLift),
    uncurry_natural_right, ← Category.assoc product26]
  exact congrArg (· ≫ spacesValueUniverseLift)
    (ulift_uncurry_liftArrows.{u + 2, u + 3} (SSet.yonedaEquiv.symm e.edge))

private theorem comparisonTest {a c : arrows26 _⦋0⦌} (e : Edge a c)
    (s : J26 ⊗ J26 ⟶ spaces.{u + 2})
    (he : uncurry (SSet.yonedaEquiv.symm e.edge) = (β_ _ _).hom ≫ s)
    (test : ∀ d : Comparison26 s, d.bijective) :
    ComponentTest e (fun k ↦ Function.Bijective (mapπ₀ (spacesHom k).hom)) := by
  have hh : e.edge = (squareHorizEdge s).edge := by
    have h := congrArg curry (he.trans (uncurry_squareHorizEdge s).symm)
    rw [curry_uncurry, curry_uncurry] at h
    exact SSet.yonedaEquiv.symm.injective h
  have ha := e.src_eq.symm.trans ((congrArg (arrows26.δ 1) hh).trans (squareHorizEdge s).src_eq)
  have hc := e.tgt_eq.symm.trans ((congrArg (arrows26.δ 0) hh).trans (squareHorizEdge s).tgt_eq)
  subst a c
  obtain rfl := Edge.ext hh
  intro b pb φ T hp ht
  let d : Comparison26 s := ⟨b, pb, hp, φ, SSet.yonedaEquiv.symm T.simplex,
    T.δ_two_yonedaEquiv_symm, T.δ_zero_yonedaEquiv_symm, T.δ_one_yonedaEquiv_symm, by
      rw [SSet.yonedaEquiv_symm_comp, ht, Edge.CompStruct.idComp_simplex,
        ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      rfl⟩
  have h := test d
  change Function.Bijective (spacesπ₀.map (homMk (φ.map (arrowEndpoint spaces.{u + 2} 0)))) at h
  have hf : (spacesπ₀.map (homMk (φ.map (arrowEndpoint spaces.{u + 2} 0)))) =
      ↾(mapπ₀ (spacesHom (φ.map (arrowEndpoint spaces.{u + 2} 0))).hom) := by
    ext z
    exact spacesπ₀_map_homMk _ z
  rw [hf] at h
  exact h

private theorem liftApp {A B : SSet.{v}} {C E : SSet.{v + 1}}
    (p : A ⟶ B) (q : C ⟶ E) (F : (SSet.uliftFunctor.{v + 1, v}).obj A ⟶ C)
    (G : (SSet.uliftFunctor.{v + 1, v}).obj B ⟶ E)
    (h : F ≫ q = SSet.uliftFunctor.map p ≫ G) (n : ℕ) (x : A _⦋n⦌) :
    q.app (op ⦋n⦌) (F.app _ (ULift.up x)) = G.app _ (ULift.up (p.app _ x)) :=
  congrArg (fun k : (SSet.uliftFunctor.{v + 1, v}).obj A ⟶ E ↦
    k.app (op ⦋n⦌) (ULift.up x)) h

private theorem liftDegeneracy {B : SSet.{v}} {E : SSet.{v + 1}}
    (G : (SSet.uliftFunctor.{v + 1, v}).obj B ⟶ E) (x : B _⦋1⦌) :
    G.app (op ⦋2⦌) (ULift.up (B.σ 0 x)) = E.σ 0 (G.app _ (ULift.up x)) := by
  let z : ((SSet.uliftFunctor.{v + 1, v}).obj B) _⦋1⦌ := ULift.up x
  exact ConcreteCategory.congr_hom (G.naturality (SimplexCategory.σ (0 : Fin 2)).op) z

private theorem descendTest {a c : ((ihom I26).obj spaces.{u + 1}) _⦋0⦌} (e : Edge a c)
    (s : J26 ⊗ J26 ⟶ spaces.{u + 2})
    (he : uncurry (SSet.yonedaEquiv.symm ((uliftEdge e).map liftArr).edge) = (β_ _ _).hom ≫ s)
    (test : ∀ d : Comparison26 s, d.bijective) :
    ComponentTest e (fun k ↦ Function.Bijective (mapπ₀ (spacesHom k).hom)) := by
  intro b pb φ T hp ht
  let t : Edge.CompStruct (uliftEdge φ) (uliftEdge pb) (uliftEdge e) :=
    Edge.CompStruct.mk (ULift.up T.simplex)
      (congrArg ULift.up T.d₂) (congrArg ULift.up T.d₀) (congrArg ULift.up T.d₁)
  have hpb : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm ((uliftEdge pb).map liftArr).edge)) := by
    rw [liftSquare, ← Category.assoc]
    exact UniversalToposSheafMorphisms.PreservesSmallLimits.isPullbackSquare.{u + 1}
      (f := spacesValueUniverseLift.{u + 1}) (fun _ _ q hq ↦ preservesSmallLimits_spacesValueUniverseLift q hq)
      ((ulift_isPullbackSquare_iff.{u + 2, u + 3} _).2 hp)
  have hn (n : ℕ) (i : Fin 2) (x : ((ihom I26).obj spaces.{u + 1}) _⦋n⦌) :
      (arrowEndpoint spaces.{u + 2} i).app (op ⦋n⦌) (liftArr.app _ (ULift.up x)) =
        spacesValueUniverseLift.app _ (ULift.up ((arrowEndpoint spaces.{u + 1} i).app _ x)) :=
    liftApp (arrowEndpoint _ i) (arrowEndpoint _ i) liftArr spacesValueUniverseLift
      (liftEndpoint i) n x
  have hbase : (arrowEndpoint spaces.{u + 2} 1).app (op ⦋2⦌) (t.map liftArr).simplex =
      (Edge.CompStruct.idComp (((uliftEdge e).map liftArr).map (arrowEndpoint spaces.{u + 2} 1))).simplex := by
    change (arrowEndpoint spaces.{u + 2} 1).app _ (liftArr.app _ (ULift.up T.simplex)) =
      (spaces.{u + 2}).σ 0 ((arrowEndpoint spaces.{u + 2} 1).app _ (liftArr.app _ (ULift.up e.edge)))
    rw [hn, hn, ht]
    exact liftDegeneracy spacesValueUniverseLift (e.map (arrowEndpoint spaces.{u + 1} 1)).edge
  have h := comparisonTest _ s he test _ _ (t.map liftArr) hpb hbase
  exact liftBij (φ.map (arrowEndpoint _ 0)) (bijective_mapπ₀_spacesHom_of_edge_eq
    (((uliftEdge φ).map liftArr).map (arrowEndpoint _ 0)) _ (hn 1 0 φ.edge) h)

/-- The square of the actual representative, evaluated at W and lifted to
the universe of the two-variable action. The first coordinate is f. -/
private noncomputable def evaluatedTaut26 (e : Edge jSrc rTgt) (W : Z _⦋0⦌) :
    J26 ⊗ J26 ⟶ spaces.{u + 2} :=
  product26 ≫ U26.map (uncurry (SSet.yonedaEquiv.symm e.edge) ≫ evalSheaf W) ≫
    spacesValueUniverseLift

/-- A family of component tests for one actual representative suffices.
Finality is used upstream to establish these tests. -/
private theorem actionReflect26 (e : Edge jSrc rTgt)
    (he : homMk e = natTransWhiskerLeft D rfl rfl (tautSliceNatTrans hZ))
    (test : ∀ W : Z _⦋0⦌, ∀ c : Comparison26 (evaluatedTaut26 hZ f e W), c.bijective) :
    IsCartesianHom (arrowEndpoint Sh 1)
      (natTransWhiskerLeft D rfl rfl (tautSliceNatTrans hZ)) := by
  rw [← he]
  apply transposeReflect hZ f e
  intro W s g
  refine descendTest _ _ ?_ (test W)
  rw [liftSquare, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
    Edge.mk'_edge, Equiv.symm_apply_apply, uncurry_curry, Category.assoc, Functor.map_comp]
  have hswap : product26.{u} ≫ U26.map (β_ I26 I26).hom =
      (β_ J26 J26).hom ≫ product26 := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [← Category.assoc, ← Category.assoc, hswap, Category.assoc, Category.assoc]
  rfl

/-- Apply the test on a moving edge to a final object. The test provider can
use finality and receives an actual edge representing the whiskered class. -/
private theorem terminalTautCartesian26 (ht : IsFinal Z t)
    (test : IsFinal Z t → ∀ e : Edge jSrc rTgt,
      homMk e = natTransWhiskerLeft D rfl rfl (tautSliceNatTrans hZ) →
      ∀ (W : Z _⦋0⦌) (c : Comparison26 (evaluatedTaut26 hZ f e W)),
        Function.Bijective (spacesπ₀.map
          ((mapHomotopyCategory (arrowEndpoint spaces.{u + 2} 0)).map (homMk c.φ)))) :
    IsCartesianHom (arrowEndpoint (largeSheaves Z : SSet) 1)
      (natTransWhiskerLeft (SSet.yonedaEquiv.symm (uliftEdge f).edge) rfl rfl
        (tautSliceNatTrans hZ)) := by
  have : (Arr).Quasicategory := functorSimplicialSet_quasicategory _ Sh
  obtain ⟨e, he⟩ := exists_homMk_eq (a := jSrc) (b := rTgt)
    (natTransWhiskerLeft D rfl rfl (tautSliceNatTrans hZ))
  exact actionReflect26 hZ f e he (test ht e he)

end HigherToposTheory.EtaleRepresentableUniversal

end
