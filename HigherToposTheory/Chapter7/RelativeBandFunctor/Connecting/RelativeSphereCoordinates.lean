module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereCoordinates
import all HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter6.SpacesArrowShapeModel
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.SimplicialHomotopyGroup
noncomputable section
variable {E B : SSet.{u}} {p : E ⟶ B} {e : E _⦋0⦌} {b : B _⦋0⦌} {n : ℕ}
open MonoidalClosed HigherToposTheory.RelativeHomotopySequence
variable {W R : SSet.{u}} [R.KanComplex] {r : R _⦋0⦌}
  {i₁ i₂ : Equator (n+1) ⟶ W} {j : W ⟶ R} {c : Equator (n+1) ⟶ R}

theorem classOfVertex {X : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌}
    (v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌) :
    (equivPointedSpheres X n x).symm (π₀.mk v) =
      sphereClass (pointedSphereMap v) (pointedSphereMap_app v) := by
  rw [sphereClass,sphereVertex_pointedSphereMap]

theorem pinchClasses {X A : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (L : ∀ k : Equator (n+1) ⟶ R, k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r →
      (A ⟶ (pointedSpheres X (n+1) x : SSet.{u})))
    (hL : ∀ a : A _⦋0⦌, ∃ G : R ⟶ X, ∀ k hk,
      pointedSphereMap ((L k hk).app (op ⦋0⦌) a) = k ≫ G)
    (z : π₀ A) :
    let v := fun k hk => (equivPointedSpheres X (n+1) x).symm (mapπ₀ (L k hk) z)
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  obtain ⟨a,rfl⟩ := z.mk_surjective
  obtain ⟨G,hG⟩ := hL a
  have hx := pointedSphereMap_app ((L c h.comul_app).app (op ⦋0⦌) a)
  rw [hG,NatTrans.comp_app,types_comp_apply,h.comul_app] at hx
  have hV (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r) :
      (equivPointedSpheres X (n+1) x).symm (mapπ₀ (L k hk) (π₀.mk a)) =
      sphereClass (k ≫ G) ((congrArg (G.app _) hk).trans hx) := by
    rw [mapπ₀_mk,classOfVertex]
    congr 1
    exact hG k hk
  dsimp only
  rw [hV,hV,hV]
  simpa only [Category.assoc] using h.sphereClass_comp G hx

abbrev relShape (p : E ⟶ B) {K : SSet.{u}} (k : K _⦋0⦌) :=
  strictArrowOver p (stdSimplex.isTerminalObj₀.from K) (SSet.const k)

def relRes (p : E ⟶ B) (r : R _⦋0⦌) (k : Equator n ⟶ R)
    (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    relShape p r ⟶ strictEquatorOver p n :=
  strictArrowOverMap p k (𝟙 (Δ[0] : SSet.{u}))
    (i' := stdSimplex.isTerminalObj₀.from (Equator n)) (i := stdSimplex.isTerminalObj₀.from R)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (a₀' := SSet.const (boundaryLastVertex n)) (a₀ := SSet.const r) (by rw [SSet.const_comp,hk])

abbrev readRel (p : E ⟶ B) (e : E _⦋0⦌) {K : SSet.{u}} (k : K _⦋0⦌) :
    kanFiber (relShape p k) (SSet.const e) ⟶ (ihom K).obj E :=
  pullback.fst (relShape p k).hom (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) ≫ pullback.fst _ _

omit [R.KanComplex] in
theorem readRel_res (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    kanFiberMap (relRes p r k hk) (SSet.const e) ≫ readRel p e (boundaryLastVertex n) =
      readRel p e r ≫ (MonoidalClosed.pre k).app E := by
  simp only [readRel, kanFiberMap, Over.pullback_map_left, relRes, strictArrowOverMap, Over.homMk_left]
  erw [pullback.lift_fst_assoc, Category.assoc, strictArrowShapeMap_fst, Category.assoc]

omit [R.KanComplex] in
theorem readFiber (he : p.app _ e = b) (r : R _⦋0⦌) :
    ∃ d : kanFiber (relShape p r) (SSet.const e) ⟶ (ihom R).obj (fiber p b : SSet.{u}),
      d ≫ (ihom R).map (fiber p b).ι = readRel p e r := by
  let v : kanFiber (relShape p r) (SSet.const e) ⟶ relativeCotensor p R := pullback.fst (relShape p r).hom (SSet.const e : Vtx E)
  let l := pullback.snd (relShape p r).hom (SSet.const e : Vtx E)
  have hv : v ≫ relativeEvaluation p (SSet.const r) = l ≫ named e := by
    rw [← cancel_mono (pointCotensorNatIso.app E).hom, Category.assoc, Category.assoc l, named, nameEval]
    exact pullback.condition
  let sq := (isPullback_fiber p b).map (ihom R)
  have w : (v ≫ pullback.fst _ _) ≫ (ihom R).map p =
      (l ≫ nameMap (stdSimplex.isTerminalObj₀.from R)) ≫
        (ihom R).map (SSet.const b : Vtx B) := by
    rw [Category.assoc,pullback.condition,← Category.assoc,relBase v l hv he,
      Category.assoc,Category.assoc,namePost,named,namePre]
  let d := sq.lift _ _ w
  have hd : d ≫ (ihom R).map (fiber p b).ι = v ≫ pullback.fst _ _ :=
    sq.lift_fst _ _ w
  exact ⟨d, hd⟩

theorem pinchCoordinate {X A : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (L : ∀ k : Equator (n+1) ⟶ R, k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r →
      (A ⟶ (pointedSpheres X (n+1) x : SSet.{u})))
    (d : A ⟶ (ihom R).obj X)
    (hd : ∀ k hk, L k hk ≫ (pointedSpheres X (n+1) x).ι = d ≫ (MonoidalClosed.pre k).app X)
    (z : π₀ A) :
    let v := fun k hk => (equivPointedSpheres X (n+1) x).symm (mapπ₀ (L k hk) z)
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  apply pinchClasses h L _ z
  intro a
  refine ⟨(functionSpaceVertexEquiv R X).symm (d.app _ a), ?_⟩
  intro k hk
  apply (functionSpaceVertexEquiv _ _).injective
  rw [pointedSphereMap,Equiv.apply_symm_apply,← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  exact congrArg (fun f => f.app (op ⦋0⦌) a) (hd k hk)

theorem pinchRel [Fibration p] (he : p.app _ e = b)
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (t : kanFiber (strictEquatorOver p (n+1)) (SSet.const e) ⟶
       (pointedSpheres (fiber p b : SSet.{u}) (n+1) (fiberPt he) : SSet.{u}))
    (ht : t ≫ (pointedSpheres _ (n+1) (fiberPt he)).ι ≫ (ihom (Equator (n+1))).map (fiber p b).ι =
      readRel p e (boundaryLastVertex (n+1)))
    (z : π₀ (kanFiber (relShape p r) (SSet.const e))) :
    let v := fun k hk => (equivPointedSpheres _ (n+1) (fiberPt he)).symm
      (mapπ₀ (kanFiberMap (relRes p r k hk) (SSet.const e) ≫ t) z)
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  obtain ⟨d,hd⟩ := readFiber he r
  refine pinchCoordinate h (fun k hk => kanFiberMap (relRes p r k hk) (SSet.const e) ≫ t) d ?_ z
  intro k hk
  rw [← cancel_mono ((ihom (Equator (n+1))).map (fiber p b).ι),Category.assoc,Category.assoc,
    ht,readRel_res,Category.assoc d,← (MonoidalClosed.pre k).naturality,← Category.assoc,hd]

abbrev pullShape (p : E ⟶ B) {K : SSet.{u}} (k : K _⦋0⦌) :=
  strictArrowOver p (SSet.const k : Vtx K) (𝟙 (Δ[0] : SSet.{u}))

def pullRes (p : E ⟶ B) (r : R _⦋0⦌) (k : Equator n ⟶ R)
    (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    pullShape p r ⟶ pullShape p (boundaryLastVertex n) :=
  strictArrowOverMap p (𝟙 (Δ[0] : SSet.{u})) k
    (i' := SSet.const (boundaryLastVertex n)) (i := SSet.const r)
    (by rw [Category.id_comp,SSet.const_comp,hk])
    (a₀' := 𝟙 _) (a₀ := 𝟙 _) (Category.id_comp _)

abbrev readPull (p : E ⟶ B) (e : E _⦋0⦌) {K : SSet.{u}} (k : K _⦋0⦌) :
    kanFiber (pullShape p k) (SSet.const e) ⟶ (ihom K).obj B :=
  pullback.fst (pullShape p k).hom (SSet.const e : Vtx E) ≫ pullback.snd _ _

omit [R.KanComplex] in
theorem readPull_res (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    kanFiberMap (pullRes p r k hk) (SSet.const e) ≫ readPull p e (boundaryLastVertex n) =
      readPull p e r ≫ (MonoidalClosed.pre k).app B := by
  simp only [readPull, kanFiberMap, Over.pullback_map_left, pullRes, strictArrowOverMap, Over.homMk_left]
  erw [pullback.lift_fst_assoc, Category.assoc, strictArrowShapeMap_snd, Category.assoc]

theorem pullCoord (p : E ⟶ B) (e : E _⦋0⦌) (n : ℕ) :
    kanFiberMap (pullStrictIso p (n+1)).hom (SSet.const e) ≫ strictCoord p n e =
      readPull p e (boundaryLastVertex (n+1)) := by
  dsimp only [kanFiberMap,Over.pullback_map_left,strictCoord,pullStrictIso,Over.isoMk_hom_left,
    relativeCotensorTerminalIso,readPull]
  erw [pullback.lift_fst_assoc,Category.assoc,pullback.lift_fst_assoc,Category.assoc,
    pullback.lift_fst,Category.comp_id]

theorem pinchPull [KanComplex B]
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (f : (pointedSpheres B (n+1) b : SSet.{u}) ≅ kanFiber
        (strictPulledBackEquatorOver p (stdSimplex.isTerminalObj₀.from B) (n+1)) (SSet.const e))
    (hf : f.hom ≫ strictCoord p n e = (pointedSpheres B (n+1) b).ι)
    (z : π₀ (kanFiber (pullShape p r) (SSet.const e))) :
    let v := fun k hk => (equivPointedSpheres B (n+1) b).symm
      (mapπ₀ (kanFiberMap (pullRes p r k hk) (SSet.const e) ≫
        kanFiberMap (pullStrictIso p (n+1)).hom (SSet.const e) ≫ f.inv) z)
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  refine pinchCoordinate h (fun k hk => kanFiberMap (pullRes p r k hk) (SSet.const e) ≫
        kanFiberMap (pullStrictIso p (n+1)).hom (SSet.const e) ≫ f.inv) (readPull p e r) ?_ z
  intro k hk
  rw [Category.assoc,Category.assoc,← hf,Iso.inv_hom_id_assoc,pullCoord,readPull_res]

theorem relativeLaw [Fibration p] (he : p.app _ e = b)
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (a : Vtx E) (ha : a = SSet.const e)
    (t : kanFiber (strictEquatorOver p (n+1)) a ⟶
       (pointedSpheres (fiber p b : SSet.{u}) (n+1) (fiberPt he) : SSet.{u}))
    (ht : t ≫ (pointedSpheres _ (n+1) (fiberPt he)).ι ≫ (ihom (Equator (n+1))).map (fiber p b).ι =
      pullback.fst (strictEquatorOver p (n+1)).hom a ≫ pullback.fst _ _)
    (z : π₀ (kanFiber (relShape p r) a)) :
    let v := fun k hk => (equivPointedSpheres _ (n+1) (fiberPt he)).symm
      (mapπ₀ t (mapπ₀ (kanFiberMap (relRes p r k hk) a) z))
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  subst a
  simpa only [SSet.mapπ₀_comp_apply] using pinchRel he h t ht z

theorem pulledLaw [KanComplex B] (h : IsSphereComultiplication i₁ i₂ j r c)
    (a : Vtx E) (ha : a = SSet.const e)
    (f : (pointedSpheres B (n+1) b : SSet.{u}) ≅ kanFiber
        (strictPulledBackEquatorOver p (stdSimplex.isTerminalObj₀.from B) (n+1)) a)
    (hf : f.hom ≫ pullback.fst (srcStrict p n).hom a ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (pointedSpheres B (n+1) b).ι)
    (z : π₀ (kanFiber (pullShape p r) a)) :
    let v := fun k hk => (equivPointedSpheres B (n+1) b).symm
      (mapπ₀ f.inv (mapπ₀ (kanFiberMap (pullStrictIso p (n+1)).hom a)
        (mapπ₀ (kanFiberMap (pullRes p r k hk) a) z)))
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  subst a
  simpa only [SSet.mapπ₀_comp_apply] using pinchPull h f hf z
end
end HigherToposTheory.SimplicialHomotopyGroup
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] kanComplex_liftedY fibration_liftedSpacesHom_inst
local instance : ModelCategory SSet.{u+1} := kanQuillenModelCategory
variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]
    (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) (S : RelativeHomotopySeq (spacesEdgeOfHom p))
    {R : SSet.{u+1}} (r : R _⦋0⦌) (n : ℕ)

theorem relFib :
    Fibration (strictArrowOver (liftedSpacesHom p) (stdSimplex.isTerminalObj₀.from R)
      (SSet.const r)).hom := by
  change Fibration (relativeEvaluation (liftedSpacesHom p) (SSet.const r) ≫
    pointCotensorNatIso.hom.app (liftedY X))
  let := fibration_relativeEvaluation (liftedSpacesHom p) (SSet.const r)
  infer_instance

abbrev relV (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R))) :=
  Q.eval ((arrowShapeZero (stdSimplex.isTerminalObj₀.from R)).app (op ⦋0⦌) r)
    (arrowShapeProj_zero_app _ _)

theorem withEdge {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    {f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b} {P : Edge a b → Prop}
    (h : ∀ m : Edge a b, homMk m = f → P m) : ∃ m : Edge a b, homMk m = f ∧ P m := by
  obtain ⟨m,hm⟩ := exists_edge_homMk_eq f
  exact ⟨m,hm,h m hm⟩

include E in
theorem relCone (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r)
    (b : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
    letI := relFib p r
    let w : k ≫ stdSimplex.isTerminalObj₀.from R =
      stdSimplex.isTerminalObj₀.from (Equator n) ≫ 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    ∃ m : Edge (relV p r Q) (S.cones.fibArrowVertex n),
      homMk m = Q.res (S.cones.fibArrow n) (arrowShapeMap k (𝟙 _) w) (arrowShapeMap_proj _ _ _)
        ((arrowShapeZero (stdSimplex.isTerminalObj₀.from R)).app (op ⦋0⦌) r)
        (arrowShapeProj_zero_app _ _) (fibArrowBase n) (fibArrowBase_proj n)
        (by change (arrowShapeZero (stdSimplex.isTerminalObj₀.from (Equator n)) ≫ arrowShapeMap k (𝟙 _) w).app (op ⦋0⦌) (boundaryLastVertex n) = _
            rw [arrowShapeZero_map,NatTrans.comp_app,types_comp_apply,hk]) ∧
      ∀ z : π₀ (pointSliceFiber (relV p r Q) b), ∃ v : π₀ (pointSliceFiber (S.cones.fibJoinVertex n) b),
        fiberπ₀Map (fibJoinToArrowEdge p S n) b v = fiberπ₀Map m b z ∧
        relStrictEquiv p E S n b (fiberπ₀Map (S.relTrunc n).truncEdge b v) =
          mapπ₀ (kanFiberMap (strictArrowOverMap (liftedSpacesHom p) k (𝟙 _) w
            (a₀' := SSet.const (boundaryLastVertex n)) (a₀ := SSet.const r) (by rw [SSet.const_comp,hk]))
            (b ≫ baseSectionsToLiftedXMap p E))
            (coneFiberπ₀Equiv p E _ r Q b z) := by
  intro w
  let := relFib p r
  let := fibration_strictArrowOver_fibArrow (liftedSpacesHom p) n
  refine withEdge ?_
  intro m hm z
  obtain ⟨v,hv⟩ := (fiberπ₀Map_bijective_of_isIso (fibJoinToArrowEdge p S n)
    (by rw [homMk_fibJoinToArrowEdge]; infer_instance) b).2 (fiberπ₀Map m b z)
  refine ⟨v,hv,?_⟩
  rw [relStrictEquiv_trunc,hv]
  have h := coneFiberπ₀Equiv_res p E k (𝟙 _) w r (boundaryLastVertex n) hk Q
    (S.cones.fibArrow n) m hm b z
  rw [h,← kanFiberMap_comp_apply,fibArrowStrictIso,Iso.refl_hom,Category.comp_id]

abbrev pt := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
abbrev incl (r : R _⦋0⦌) := (SSet.const r : (Δ[0] : SSet.{u+1}) ⟶ R)

omit [Fibration p.hom] in
theorem pullFib :
    Fibration (strictArrowOver (liftedSpacesHom p) (incl r) (SSet.const pt)).hom := by
  let Y' := liftedY Y
  let X' := liftedY X
  let P := liftedSpacesHom p
  let : Mono (incl r) := SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let : Fibration ((MonoidalClosed.pre (incl r)).app Y') := fibration_pre_of_mono _
  let : Fibration (pullback.fst ((ihom (Δ[0] : SSet.{u+1})).map P) ((MonoidalClosed.pre (incl r)).app Y')) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback ((ihom _).map P) ((MonoidalClosed.pre (incl r)).app Y')).flip
      (mem_fibrations _))
  unfold pt
  rw [const_zero_eq_id_point]
  dsimp only [strictArrowOver, Over.mk_hom, strictArrowEval]
  rw [MonoidalClosed.pre_id, NatTrans.id_app,Category.id_comp]
  infer_instance

abbrev pullV (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r))) :=
  Q.eval ((arrowShapeZero (incl r)).app (op ⦋0⦌) pt) (arrowShapeProj_zero_app _ _)

theorem pullCone (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r)
    (b : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
    letI := pullFib p r
    let w : 𝟙 _ ≫ incl r = incl (boundaryLastVertex n) ≫ k := by
      unfold incl; rw [Category.id_comp,SSet.const_comp,hk]
    ∃ m : Edge (pullV p r Q) (S.cones.pullVertex n),
      homMk m = Q.res (S.cones.pull n) (arrowShapeMap (𝟙 _) k w) (arrowShapeMap_proj _ _ _)
        ((arrowShapeZero (incl r)).app (op ⦋0⦌) pt)
        (arrowShapeProj_zero_app _ _) (pullBase n) (pullBase_proj n)
        (by change (arrowShapeZero (incl (boundaryLastVertex n)) ≫ arrowShapeMap (𝟙 _) k w).app (op ⦋0⦌) pt = _
            rw [arrowShapeZero_map,Category.id_comp]) ∧
      ∀ z : π₀ (pointSliceFiber (pullV p r Q) b),
        pullStrictEquiv p E S n b (fiberπ₀Map (S.pullTrunc n).truncEdge b (fiberπ₀Map m b z)) =
          mapπ₀ (kanFiberMap ((strictArrowOverPointIso (liftedSpacesHom p) (incl r) const_zero_eq_id_point).hom ≫
            strictArrowOverMap (liftedSpacesHom p) (𝟙 _) k w
              (a₀' := 𝟙 _) (a₀ := 𝟙 _) (Category.id_comp _) ≫ (pullStrictIso (liftedSpacesHom p) n).hom)
            (b ≫ baseSectionsToLiftedXMap p E))
            (coneFiberπ₀Equiv p E _ pt Q b z) := by
  intro w
  let := pullFib p r
  let := fibration_strictArrowOver_pullConst p n
  refine withEdge ?_
  intro m hm z
  rw [pullStrictEquiv_trunc]
  have h := coneFiberπ₀Equiv_res p E (𝟙 _) k w pt pt rfl Q (S.cones.pull n) m hm b z
  rw [h,← kanFiberMap_comp_apply,pullStrictIsoConst,Iso.trans_hom]
  have hpoint := strictArrowOverMap_pointIso (liftedSpacesHom p) (𝟙 _) k w
    const_zero_eq_id_point const_zero_eq_id_point (Category.comp_id _) (Category.id_comp _)
  rw [← hpoint,Category.assoc,Iso.hom_inv_id_assoc,Category.assoc]

open SimplicialHomotopyGroup
variable {W : SSet.{u+1}} [R.KanComplex] {d : ℕ}
  {i₁ i₂ : Equator (d+1) ⟶ W} {j : W ⟶ R} {c : Equator (d+1) ⟶ R}
  (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X))

theorem relTriple (h : IsSphereComultiplication i₁ i₂ j r c)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    {x : (liftedY X) _⦋0⦌} {y : (liftedY Y) _⦋0⦌} (he : (liftedSpacesHom p).app _ x = y)
    (ha : s ≫ baseSectionsToLiftedXMap p E = SSet.const x)
    (t : kanFiber (strictEquatorOver (liftedSpacesHom p) (d+1)) (s ≫ baseSectionsToLiftedXMap p E) ⟶
      (pointedSpheres (SimplicialHomotopyGroup.fiber (liftedSpacesHom p) y : SSet.{u+1}) (d+1) (fiberPt he) : SSet.{u+1}))
    (ht : t ≫ (pointedSpheres _ (d+1) (fiberPt he)).ι ≫ (ihom (Equator (d+1))).map
        (SimplicialHomotopyGroup.fiber (liftedSpacesHom p) y).ι =
      pullback.fst (strictEquatorOver (liftedSpacesHom p) (d+1)).hom
        (s ≫ baseSectionsToLiftedXMap p E) ≫ pullback.fst _ _)
    (z : π₀ (pointSliceFiber (relV p r Q) s)) :
    let v := fun k hk => (equivPointedSpheres _ (d+1) (fiberPt he)).symm
      (mapπ₀ t (relStrictEquiv p E S (d+1) s (fiberπ₀Map (S.relTrunc (d+1)).truncEdge s
        (((relCone p E S r (d+1) Q k hk s).choose_spec.2 z).choose))))
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  let := relFib p r
  intro v
  have hm := relativeLaw he h _ ha t ht (coneFiberπ₀Equiv p E _ r Q s z)
  dsimp only [v]
  rw [((relCone p E S r (d+1) Q c h.comul_app s).choose_spec.2 z).choose_spec.2,
      ((relCone p E S r (d+1) Q _ h.inl_app s).choose_spec.2 z).choose_spec.2,
      ((relCone p E S r (d+1) Q _ h.inr_app s).choose_spec.2 z).choose_spec.2]
  exact hm

theorem pullTriple (h : IsSphereComultiplication i₁ i₂ j r c)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    {x : (liftedY X) _⦋0⦌} {y : (liftedY Y) _⦋0⦌}
    (ha : s ≫ baseSectionsToLiftedXMap p E = SSet.const x)
    (f : (pointedSpheres (liftedY Y) (d+1) y : SSet.{u+1}) ≅ kanFiber
        (strictPulledBackEquatorOver (liftedSpacesHom p) (terminalBase (liftedY Y)) (d+1))
        (s ≫ baseSectionsToLiftedXMap p E))
    (hf : f.hom ≫ pullback.fst (srcStrict (liftedSpacesHom p) d).hom (s ≫ baseSectionsToLiftedXMap p E) ≫
      pullback.fst _ _ ≫ pullback.fst _ _ = (pointedSpheres (liftedY Y) (d+1) y).ι)
    (z : π₀ (pointSliceFiber (pullV p r Q) s)) :
    let v := fun k hk => (equivPointedSpheres (liftedY Y) (d+1) y).symm
      (mapπ₀ f.inv (pullStrictEquiv p E S (d+1) s (fiberπ₀Map (S.pullTrunc (d+1)).truncEdge s
        (fiberπ₀Map (pullCone p E S r (d+1) Q k hk s).choose s z))))
    v c h.comul_app = v (i₁ ≫ j) h.inl_app * v (i₂ ≫ j) h.inr_app := by
  let := pullFib p r
  intro v
  let z' := mapπ₀ (kanFiberMap ((strictArrowOverPointIso (liftedSpacesHom p) (incl r)
    const_zero_eq_id_point).hom) (s ≫ baseSectionsToLiftedXMap p E))
    (coneFiberπ₀Equiv p E _ pt Q s z)
  have hm := pulledLaw h _ ha f hf z'
  dsimp only [v]
  rw [(pullCone p E S r (d+1) Q c h.comul_app s).choose_spec.2 z,
      (pullCone p E S r (d+1) Q _ h.inl_app s).choose_spec.2 z,
      (pullCone p E S r (d+1) Q _ h.inr_app s).choose_spec.2 z]
  simp only [kanFiberMap_comp_apply]
  exact hm

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] kanComplex_liftedY fibration_liftedSpacesHom_inst
local instance : ModelCategory SSet.{u+1} := kanQuillenModelCategory
variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]
    (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) (S : RelativeHomotopySeq (spacesEdgeOfHom p))
open SimplicialHomotopyGroup
variable (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X))

def srcVal {R : SSet.{u+1}} (r : R _⦋0⦌) {n : ℕ}
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (z : π₀ (pointSliceFiber (pullV p r Q) s))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :=
  fiberπ₀Map (S.pullTrunc n).truncEdge s (fiberπ₀Map (pullCone p E S r n Q k hk s).choose s z)

def tgtVal {R : SSet.{u+1}} (r : R _⦋0⦌) {n : ℕ}
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (z : π₀ (pointSliceFiber (relV p r Q) s))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :=
  fiberπ₀Map (S.relTrunc n).truncEdge s (((relCone p E S r n Q k hk s).choose_spec.2 z).choose)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem thirdComponents {m : ℕ} {W R W' R' : SSet.{u+1}} [R.KanComplex] [R'.KanComplex]
    {r : R _⦋0⦌} {r' : R' _⦋0⦌}
    {i₁ i₂ : Equator (m+2) ⟶ W} {j : W ⟶ R} {c : Equator (m+2) ⟶ R}
    {i₁' i₂' : Equator (m+1) ⟶ W'} {j' : W' ⟶ R'} {c' : Equator (m+1) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (h' : IsSphereComultiplication i₁' i₂' j' r' c')
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (Q' : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R')))
    (z : π₀ (pointSliceFiber (pullV p r Q) s))
    (z' : π₀ (pointSliceFiber (relV p r' Q') s)) :
    let A := srcVal p E S s r (n := m+2) Q z
    let B := tgtVal p E S s r' (n := m+1) Q' z'
    let D := fiberπ₀Map (S.δMap (m+1)).edge s
    B (i₁' ≫ j') h'.inl_app = D (A (i₁ ≫ j) h.inl_app) →
    B (i₂' ≫ j') h'.inr_app = D (A (i₂ ≫ j) h.inr_app) →
    B c' h'.comul_app = D (A c h.comul_app) := by
  intro A B D h₁ h₂
  obtain ⟨x,y,he,f,t,ha,hf,ht,hδ⟩ := coordinatesAt (p := liftedSpacesHom p)
    (s ≫ baseSectionsToLiftedXMap p E) m
  let I := fun v => (equivPointedSpheres (liftedY Y) (m+2) y).symm
    (mapπ₀ f.inv (pullStrictEquiv p E S (m+2) s v))
  let O := (relStrictEquiv p E S (m+1) s).trans
    ((componentsIso t.hom).trans (equivPointedSpheres _ (m+1) (fiberPt he)).symm)
  have eqD : ∀ v, O (D v) = boundaryMap he (I v) := by
    intro v
    exact (congrArg (fun w => (equivPointedSpheres _ (m+1) (fiberPt he)).symm
      (mapπ₀ t.hom w)) (relStrictEquiv_δMap p E S (m+1) s v)).trans (hδ _)
  have hA : I (A c h.comul_app) = I (A _ h.inl_app) * I (A _ h.inr_app) :=
    pullTriple p E S r s h Q ha f hf z
  have hB : O (B c' h'.comul_app) = O (B _ h'.inl_app) * O (B _ h'.inr_app) :=
    relTriple p E S r' s h' Q' he ha t.hom ht z'
  apply O.injective
  rw [hB,h₁,h₂,eqD,eqD,eqD,hA,boundaryMap_mul]

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] kanComplex_liftedY fibration_liftedSpacesHom_inst
local instance : ModelCategory SSet.{u+1} := kanQuillenModelCategory
variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]
    (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) (S : RelativeHomotopySeq (spacesEdgeOfHom p))
open SimplicialHomotopyGroup
variable (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X))

def srcRaw {R : SSet.{u+1}} (r : R _⦋0⦌) {n : ℕ}
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (z : π₀ (pointSliceFiber (pullV p r Q) s))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :=
  fiberπ₀Map (pullCone p E S r n Q k hk s).choose s z

def tgtRaw {R : SSet.{u+1}} (r : R _⦋0⦌) {n : ℕ}
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (z : π₀ (pointSliceFiber (relV p r Q) s))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :=
  ((relCone p E S r n Q k hk s).choose_spec.2 z).choose

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem rawThird {m : ℕ} {W R W' R' : SSet.{u+1}} [R.KanComplex] [R'.KanComplex]
    {r : R _⦋0⦌} {r' : R' _⦋0⦌}
    {i₁ i₂ : Equator (m+2) ⟶ W} {j : W ⟶ R} {c : Equator (m+2) ⟶ R}
    {i₁' i₂' : Equator (m+1) ⟶ W'} {j' : W' ⟶ R'} {c' : Equator (m+1) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (h' : IsSphereComultiplication i₁' i₂' j' r' c')
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (Q' : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R')))
    (z : π₀ (pointSliceFiber (pullV p r Q) s))
    (z' : π₀ (pointSliceFiber (relV p r' Q') s))
    (mRaw : Edge (S.cones.pullVertex (m+2)) (S.cones.fibJoinVertex (m+1)))
    (hmRaw : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
        (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})).Quasicategory := quasicategory_simplicialOvercategory _
      homMk mRaw = S.cones.rawδ (m+1)) :
    let A := srcRaw p E S s r (n := m+2) Q z
    let B := tgtRaw p E S s r' (n := m+1) Q' z'
    let D := fiberπ₀Map mRaw s
    B (i₁' ≫ j') h'.inl_app = D (A (i₁ ≫ j) h.inl_app) →
    B (i₂' ≫ j') h'.inr_app = D (A (i₂ ≫ j) h.inr_app) →
    B c' h'.comul_app = D (A c h.comul_app) := by
  intro A B D h₁ h₂
  apply (fiberπ₀Map_bijective_of_isLocalizationMorphism_zero
    (S.relTrunc (m+1)).truncEdge (S.relTrunc (m+1)).isLoc s).1
  have comm := fun u => relStrictEquiv_δMap_swap p S (m+1) s u mRaw hmRaw
  have h₁' := (congrArg (fiberπ₀Map (S.relTrunc (m+1)).truncEdge s) h₁).trans (comm _).symm
  have h₂' := (congrArg (fiberπ₀Map (S.relTrunc (m+1)).truncEdge s) h₂).trans (comm _).symm
  exact (thirdComponents p E S s h h' Q Q' z z' h₁' h₂').trans (comm _)

end
end HigherToposTheory.RelativeHomotopySequence
end
