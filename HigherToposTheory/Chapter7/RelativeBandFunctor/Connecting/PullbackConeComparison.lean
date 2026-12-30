module

import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.RelativeHomotopyTruncation
import all HigherToposTheory.Chapter6.PointedCotensorMaps
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopySliceProduct
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianSquare
import HigherToposTheory.Foundations.NaturalMonoidStructures
import all HigherToposTheory.Chapter6.RelativeHomotopyActionCartesian
import all HigherToposTheory.Chapter6.ConstantConeMappingSets

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation
theorem changeSquare {A B D : SSet.{u+1}} (M : A ⟶ D) (N : B ⟶ D)
    {a a' : A _⦋0⦌} {b b' : B _⦋0⦌}
    (i : Edge (M.app (op ⦋0⦌) a) (N.app (op ⦋0⦌) b))
    (j : Edge (M.app (op ⦋0⦌) a') (N.app (op ⦋0⦌) b'))
    (p : Edge a a') (q : Edge b b')
    (l : HomotopyCategory.mk a ⟶ HomotopyCategory.mk a')
    (r : HomotopyCategory.mk b ⟶ HomotopyCategory.mk b')
    (hp : homMk p = l) (hq : homMk q = r)
    (h : homMk (p.map M) ≫ homMk j = homMk i ≫ homMk (q.map N)) :
    (mapHomotopyCategory M).map l ≫ homMk j = homMk i ≫ (mapHomotopyCategory N).map r := by
  subst l r
  erw [mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk]
  exact h
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem liftProduct {X : SSet.{u+1}} [X.Quasicategory] {a b : X _⦋0⦌}
    {e : Edge a b} {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice X b) _⦋0⦌}
    (P₁ : EvaluatedProduct w₁ (overcategoryVertex e))
    (P : EvaluatedProduct w₂ (overcategoryVertex e)) :
  let P₁_cone := evaluatedProductToSliceProdCone P₁
  let P_cone := evaluatedProductToSliceProdCone P
  let eP₁ : HomotopyCategory.mk (overcategoryVertex P₁.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P₁_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P₁).symm)
  let eP : HomotopyCategory.mk (overcategoryVertex P.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P).symm)
  ∀ (m : Edge w₁ w₂),
      ∃ m' : Edge (overcategoryVertex P₁.evaluation) (overcategoryVertex P.evaluation),
        homMk m' = eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk m) ≫ eP.inv ∧
        homMk (m'.map (simplicialOvercategoryProjection
            (pointClass (overcategoryVertex e)))) ≫
          eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex P.evaluation)) ≫
          homMk (evaluatedProductFst P) =
          eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex P₁.evaluation)) ≫
          homMk (evaluatedProductFst P₁) ≫ homMk m := by
  intro P₁_cone P_cone eP₁ eP m
  let πe := mapHomotopyCategory (simplicialOvercategoryProjection
    (pointClass (overcategoryVertex e)))
  obtain ⟨m'_raw, hm'_raw⟩ := exists_edge_of_homotopyCategory_hom
    (eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk m) ≫ eP.inv)
  let m' : Edge (overcategoryVertex P₁.evaluation) (overcategoryVertex P.evaluation) := m'_raw
  have hm' : homMk m' = eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk m) ≫ eP.inv := hm'_raw
  refine ⟨m', hm', ?_⟩
  erw [← mapHomotopyCategory_map_homMk]
  erw [hm', ← evaluatedProductFst_transport P,
    ← Category.assoc (eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex P₁.evaluation))),
    ← evaluatedProductFst_transport P₁]
  have hs := congrArg (· ≫ homMk P_cone.ev₂)
    (projection_map_eq_sliceSourceHom (sliceProdMap P₁_cone P_cone (homMk m)))
  erw [Category.assoc, Category.assoc, sliceProdMap_spec,
    ← Category.assoc _ (homMk P₁_cone.ev₂)] at hs
  have transport : ∀ {A B U D : (boundarySlice e).HomotopyCategory}
      {V W : (RelativeHomotopyBoundary.pointSlice X b).HomotopyCategory}
      (i : A ⟶ B) (k : B ⟶ U) (j : D ≅ U) (p : πe.obj U ⟶ W) (q : πe.obj B ⟶ V) (r : V ⟶ W),
      πe.map k ≫ p = q ≫ r →
      πe.map (i ≫ k ≫ j.inv) ≫ πe.map j.hom ≫ p = (πe.map i ≫ q) ≫ r := by
    intro A B C D V W i k j p q r hk
    rw [← πe.map_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, πe.map_comp, Category.assoc, hk, Category.assoc]
  exact transport eP₁.hom (sliceProdMap P₁_cone P_cone (homMk m)) eP _ _ (homMk m) hs
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem cartesianNatural
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    {Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion}
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice C z)
      (overcategoryVertex g)) _⦋0⦌}
    (P₁ : EvaluatedProduct w₁ (overcategoryVertex (triangleEdgeInSlice σ)))
    (P : EvaluatedProduct w₂ (overcategoryVertex (triangleEdgeInSlice σ)))
    (l : HomotopyCategory.mk w₁ ⟶ HomotopyCategory.mk w₂)
    (T₁ : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app (op ⦋0⦌) w₁)
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P₁.evaluation))
      (evaluatedProductCartesianSquare P₁ ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (simplicialOvercategoryProjection (pointClass z))))
    (T₂ : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app (op ⦋0⦌) w₂)
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
      (evaluatedProductCartesianSquare P ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (simplicialOvercategoryProjection (pointClass z)))) :
  let P₁_cone := evaluatedProductToSliceProdCone P₁
  let P_cone := evaluatedProductToSliceProdCone P
  let eP₁ : HomotopyCategory.mk (overcategoryVertex P₁.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P₁_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P₁).symm)
  let eP : HomotopyCategory.mk (overcategoryVertex P.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P).symm)
  (mapHomotopyCategory (triangleBoundaryProjection σ)).map
    (eP₁.hom ≫ sliceProdMap P₁_cone P_cone l ≫ eP.inv) ≫ homMk T₂.edge =
    homMk T₁.edge ≫ (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)).map l := by
  intro P₁_cone P_cone eP₁ eP
  obtain ⟨m,hm⟩ := exists_edge_of_homotopyCategory_hom l
  subst l
  obtain ⟨m',hm',hp⟩ := liftProduct P₁ P m
  exact changeSquare (triangleBoundaryProjection σ) (sphereSliceProjection g ≫ typedSlicePullback f F)
    T₁.edge T₂.edge m' m _ _ hm' rfl
    (originalCartesianSourceClass_natural hC σ hHc P₁ P m m' hp T₁ T₂)
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary HigherToposTheory.RelativeHomotopyActionReconciliation
open scoped Simplicial CategoryTheory.Prod
namespace HigherToposTheory.RelativeHomotopySequence
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
variable {X R : SSet.{u+1}} [X.Quasicategory] {x y : X _⦋0⦌} {e : Edge x y}
    {a b : (RelativeHomotopyBoundary.pointSlice X y) _⦋0⦌}

def prodIso (P : SliceProdCone e a) (Q : SliceProdCone e b) (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    HomotopyCategory.mk (overcategoryVertex P.ev₁) ≅ HomotopyCategory.mk (overcategoryVertex Q.ev₁) where
  hom := sliceProdMap P Q i.hom
  inv := sliceProdMap Q P i.inv
  hom_inv_id := by rw [sliceProdMap_comp,i.hom_inv_id,sliceProdMap_id]
  inv_hom_id := by rw [sliceProdMap_comp,i.inv_hom_id,sliceProdMap_id]

omit [X.Quasicategory] in
theorem transportedVertex (h : a = b) (Q : SliceProdCone e a) :
    overcategoryVertex (h ▸ Q : SliceProdCone e b).ev₁ = overcategoryVertex Q.ev₁ := by
  subst b
  rfl

theorem transportedProduct (h : a = b) (Q : SliceProdCone e a) :
    prodIso (h ▸ Q : SliceProdCone e b) Q (eqToIso (congrArg HomotopyCategory.mk h.symm)) =
      eqToIso (congrArg HomotopyCategory.mk (transportedVertex h Q)) := by
  subst b
  apply Iso.ext
  change sliceProdMap Q Q (𝟙 _) = 𝟙 _
  exact sliceProdMap_id Q

abbrev pc (r : R _⦋0⦌) := (SSet.const r : (Δ[0] : SSet.{u+1}) ⟶ R)
abbrev pv (r : R _⦋0⦌) := (arrowShapeZero (pc r)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
variable {n : ℕ} (τ : SphereTruncation y (n+1)) (P : BoundarySourceProduct e τ)
  {s : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ X}
  (hs : simplicialJoinInr _ _ ≫ s = SSet.const y) (hl : IsLimitDiagram s)
  (r : R _⦋0⦌) (L : SliceProdCone e (cotensorEvaluation s hs r))
  (J : EdgeLimitCone e (arrowShapeProj (pc r))) (B : ArrowConeBundle e)

def pullLeg (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r) :
    HomotopyCategory.mk (J.eval (pv r) (arrowShapeProj_zero_app _ _)) ⟶
      HomotopyCategory.mk (B.pullVertex (n+1)) :=
  J.res (B.pull (n+1)) (arrowShapeMap (𝟙 _) k (i := pc r) (i' := pc (boundaryLastVertex (n+1)))
    (by unfold pc; rw [Category.id_comp,SSet.const_comp,hk])) (arrowShapeMap_proj _ _ _)
    (pv r) (arrowShapeProj_zero_app _ _) (pullBase (n+1)) (pullBase_proj _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (arrowShapeZero_map _ _ _) (op ⦋0⦌)) _)

def cLeg (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r) :=
  cotensorMap hs τ.cone_restrict τ.isLimit k hk ≫ eqToHom (congrArg HomotopyCategory.mk
    (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm)

theorem productSquare {A D : Type*} [Category A] [Category D] (M : A ⥤ D)
    {u v w : A} {s t : D} (i : s ≅ M.obj u) (j : t ≅ M.obj v)
    (z : v ≅ w) (k : s ⟶ t) (l : u ⟶ v) (m : u ⟶ w)
    (h : k ≫ j.hom = i.hom ≫ M.map l) (hm : l ≫ z.hom = m) :
    k ≫ (j ≪≫ M.mapIso z).hom = i.hom ≫ M.map m := by
  rw [Iso.trans_hom,Functor.mapIso_hom,← Category.assoc,h,Category.assoc,← M.map_comp,hm]

theorem simpleMap {A D : SSet.{u+1}} (F : A ⟶ D) {v w : A _⦋0⦌}
    (m : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) :
    homMapEq F rfl rfl m = (mapHomotopyCategory F).map m := by
  unfold homMapEq
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]

theorem rawProductSquare {A D : SSet.{u+1}} (F : A ⟶ D)
    {u v w : A _⦋0⦌} {s t : D.HomotopyCategory}
    (i : s ≅ (mapHomotopyCategory F).obj (HomotopyCategory.mk u))
    (j : t ≅ (mapHomotopyCategory F).obj (HomotopyCategory.mk v))
    (z : HomotopyCategory.mk v ≅ HomotopyCategory.mk w)
    (k : s ⟶ t) (l : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v)
    (m : HomotopyCategory.mk u ⟶ HomotopyCategory.mk w)
    (h : k ≫ j.hom = i.hom ≫ homMapEq F rfl rfl l) (hm : l ≫ z.hom = m) :
    k ≫ (j ≪≫ (mapHomotopyCategory F).mapIso z).hom = i.hom ≫ (mapHomotopyCategory F).map m := by
  apply productSquare _ i j z k l m _ hm
  exact h.trans (congrArg (i.hom ≫ ·) (simpleMap F l))

-- Transport the evaluated cone and check both legs of the resulting product square.
set_option maxHeartbeats 320000 in
include hl in
theorem exactPull :
    let M := mapHomotopyCategory (iterSliceToSource e)
    let P' := evaluatedProductToSliceProdCone P
    let h := overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ
    let U : SliceProdCone e (cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex (n+1))) :=
      h ▸ P'
    let i : HomotopyCategory.mk (J.eval (pv r) (arrowShapeProj_zero_app _ _)) ≅ M.obj (HomotopyCategory.mk (overcategoryVertex L.ev₁)) := pullShapeIsoSliceProd e r hs hl L J
    let j : HomotopyCategory.mk (B.pullVertex (n+1)) ≅ M.obj (HomotopyCategory.mk (overcategoryVertex U.ev₁)) := pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit U (B.pull (n+1))
    ∀ (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r),
      pullLeg r J B k hk ≫ (j ≪≫ M.mapIso (eqToIso (congrArg HomotopyCategory.mk
        (transportedVertex h P')))).hom =
      i.hom ≫ M.map (sliceProdMap L P' (cLeg τ hs r k hk)) := by
  intro M P' h U i j k hk
  rw [← transportedProduct h P']
  have w := pullShapeIsoSliceProd_natural e (k₀ := r) (k₀' := boundaryLastVertex (n+1))
    k hk hs hl τ.cone_restrict τ.isLimit L U J (B.pull (n+1))
  exact rawProductSquare (iterSliceToSource e) (u := overcategoryVertex L.ev₁)
    (v := overcategoryVertex U.ev₁) (w := overcategoryVertex P'.ev₁) i j
    (prodIso U P' (eqToIso (congrArg HomotopyCategory.mk h.symm))) (pullLeg r J B k hk)
    (sliceProdMap L U (cotensorMap hs τ.cone_restrict τ.isLimit k hk)) (sliceProdMap L P' (cLeg τ hs r k hk)) w
    (sliceProdMap_comp L U P' _ (eqToHom (congrArg HomotopyCategory.mk h.symm)))
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopySequence
noncomputable section
open HigherToposTheory.RelativeHomotopyBoundary
variable {K R : SSet.{u}}

def toJoin (K : SSet.{u}) :=
  (fibArrowIsoFatJoin K).hom ≫ fatJoinComparison K (Δ[0] : SSet.{u})

def joinProj (K : SSet.{u}) :=
  simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from K ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (simplicialJoinStdIso 0 0).hom

theorem toJoin_natural (k : K ⟶ R) :
    arrowShapeMap k (𝟙 (Δ[0] : SSet.{u})) (i := stdSimplex.isTerminalObj₀.from R)
      (i' := stdSimplex.isTerminalObj₀.from K) (stdSimplex.isTerminalObj₀.hom_ext _ _) ≫ toJoin R =
    toJoin K ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) := by
  rw [toJoin,toJoin,Category.assoc,← fatJoinComparison_naturality,← Category.assoc,← Category.assoc]
  congr 1
  apply pushout.hom_ext
  · rw [arrowShapeInl_map_assoc,arrowShapeInl_fibArrowIsoFatJoin,← Category.assoc (arrowShapeInl _),
      arrowShapeInl_fibArrowIsoFatJoin,Category.assoc,fatJoin.cylinder_map,
      ← Category.assoc,← Category.assoc,← comp_whiskerRight,← comp_whiskerRight,lift_map,
      Category.id_comp,Category.comp_id,comp_lift,Category.comp_id]
    rw [stdSimplex.isTerminalObj₀.hom_ext (k ≫ stdSimplex.isTerminalObj₀.from R)
      (stdSimplex.isTerminalObj₀.from K)]
  · rw [arrowShapeInr_map_assoc,arrowShapeInr_fibArrowIsoFatJoin,← Category.assoc,
      arrowShapeInr_fibArrowIsoFatJoin,fatJoin.inr_map]
theorem toJoin_proj (K : SSet.{u}) :
    toJoin K ≫ joinProj K =
      arrowShapeProj (stdSimplex.isTerminalObj₀.from K) := by
  have hFat : fatJoinComparison K (Δ[0] : SSet.{u}) ≫ joinProj K =
      fatJoinProjection K (Δ[0] : SSet.{u}) := by
    have h1 : (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hProj := fatJoinComparison_comp_projection K (Δ[0] : SSet.{u})
    rw [h1] at hProj
    exact hProj
  rw [toJoin, Category.assoc, hFat]
  apply pushout.hom_ext
  · rw [← Category.assoc, arrowShapeInl_fibArrowIsoFatJoin, Category.assoc, arrowShapeInl_proj,
      fatJoinCylinder_projection, whiskerRight_snd]
  · rw [← Category.assoc, arrowShapeInr_fibArrowIsoFatJoin, arrowShapeInr_proj,
      fatJoinInr_projection]

theorem toJoin_zero (K : SSet.{u}) :
    arrowShapeZero (stdSimplex.isTerminalObj₀.from K) ≫ toJoin K =
      simplicialJoinInl K (Δ[0] : SSet.{u}) := by
  rw [arrowShapeZero, toJoin, Category.assoc, ← Category.assoc (arrowShapeInl _),
    arrowShapeInl_fibArrowIsoFatJoin, Category.assoc, SSet.ι₀_comp_assoc,
    ι₀_fatJoinCylinder_assoc, lift_fst_assoc, fatJoinInl_comparison, Category.id_comp]

theorem joinProj_map (k : K ⟶ R) :
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ joinProj R = joinProj K := by
  rw [joinProj,joinProj,← Category.assoc,← Functor.map_comp]
  congr 2

abbrev av (r : R _⦋0⦌) := (arrowShapeZero (stdSimplex.isTerminalObj₀.from R)).app (op ⦋0⦌) r
abbrev jv (r : R _⦋0⦌) := (simplicialJoinInl R (Δ[0] : SSet.{u})).app (op ⦋0⦌) r

theorem toJoin_pt (r : R _⦋0⦌) : (toJoin R).app (op ⦋0⦌) (av r) = jv r :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toJoin_zero R) (op ⦋0⦌)) r

theorem joinProj_pt (r : R _⦋0⦌) :
    (joinProj R).app (op ⦋0⦌) (jv r) = stdSimplex.obj₀Equiv.symm 0 := by
  rw [← toJoin_pt]
  change (toJoin R ≫ joinProj R).app (op ⦋0⦌) (av r) = _
  rw [toJoin_proj]
  exact arrowShapeProj_zero_app _ _

theorem joinResSquare {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    (B : ArrowConeBundle f) (n : ℕ)
    (Q : EdgeLimitCone f (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (J : EdgeLimitCone f (joinProj R)) (r : R _⦋0⦌)
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let w : k ≫ stdSimplex.isTerminalObj₀.from R =
      stdSimplex.isTerminalObj₀.from (Equator n) ≫ 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    J.res Q (toJoin R) (toJoin_proj R) (jv r) (joinProj_pt r) (av r) (arrowShapeProj_zero_app _ _) (toJoin_pt r) ≫
      Q.res (B.fibArrow n) (arrowShapeMap k (𝟙 _) w) (arrowShapeMap_proj _ _ _)
        (av r) (arrowShapeProj_zero_app _ _) (fibArrowBase n) (fibArrowBase_proj n)
        (by change (arrowShapeZero _ ≫ arrowShapeMap k (𝟙 _) w).app (op ⦋0⦌) (boundaryLastVertex n) = _
            rw [arrowShapeZero_map,NatTrans.comp_app,types_comp_apply,hk]) =
    J.res (B.fibJoin n) (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _)) (joinProj_map k)
      (jv r) (joinProj_pt r) (fibJoinBase n) (fibJoinBase_proj n)
      (by change (simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app
            (op ⦋0⦌) (boundaryLastVertex n) = _
          rw [simplicialJoinInl_naturality,NatTrans.comp_app,types_comp_apply,hk]) ≫
        (B.fibJoinToArrowIso n).hom := by
  intro w
  dsimp only [ArrowConeBundle.fibJoinToArrowIso,asIso_hom,EdgeLimitCone.res]
  erw [edgeConeResMap_comp,edgeConeResMap_comp]
  exact edgeConeResMap_congr f _ _ _ _ _ (toJoin_natural k) _ _ _ _ _ _ _ _

  · exact fibArrowToJoin_proj n
  · exact fibArrowToJoin_base n

theorem joinResIso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    (Q : EdgeLimitCone f (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (J : EdgeLimitCone f (joinProj R)) (r : R _⦋0⦌) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsIso (J.res Q (toJoin R) (toJoin_proj R) (jv r) (joinProj_pt r)
      (av r) (arrowShapeProj_zero_app _ _) (toJoin_pt r)) := by
  have h : categoricalEquivalences (toJoin R) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_fatJoinComparison R (Δ[0] : SSet.{u}))
  exact ArrowConeBundle.isIso_res_of_categoricalEquivalences J Q _ _
    (categorical_restrict_of_equivalence _ h _) _ _ _ _ _

variable {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
theorem joinDiagram (R : SSet.{u}) : overcategoryJoinDiagram (SSet.const y)
    (SSet.const (overcategoryVertex f) : R ⟶ _) = edgeDiagram f (joinProj R) := by
  have hC : (SSet.const (overcategoryVertex f) : R ⟶ _) =
      stdSimplex.isTerminalObj₀.from R ≫ SSet.yonedaEquiv.symm (overcategoryVertex f) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hC, overcategoryJoinDiagram_comp]
  have hV : overcategoryJoinDiagram (SSet.const y) (SSet.yonedaEquiv.symm (overcategoryVertex f)) =
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge := by
    rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
  rw [hV, ← Category.assoc]
  rfl

abbrev sliceCones (R : SSet.{u}) := simplicialOvercategory (SSet.const (overcategoryVertex f) : R ⟶ _)
def Φ (R : SSet.{u}) : sliceCones f R ≅ simplicialOvercategory (edgeDiagram f (joinProj R)) :=
  iteratedOvercategoryJoinIso (SSet.const y) (SSet.const (overcategoryVertex f) : R ⟶ _) ≪≫
    eqToIso (congrArg simplicialOvercategory (joinDiagram f R))

theorem probe {T : SSet.{u}} (g : T ⟶ sliceCones f R) :
    (simplicialOvercategoryHomEquiv _ T (g ≫ (Φ f R).hom)).val =
      (simplicialJoinAssociator T R Δ[0]).inv ≫
        overcategoryJoinDiagram (SSet.const y) (overcategoryJoinDiagram _ g) := by
  have hEqVal : ∀ {p₁ p₂ : simplicialJoin R (Δ[0] : SSet.{u}) ⟶ C} (hp : p₁ = p₂)
      (w : T ⟶ simplicialOvercategory p₁),
      (simplicialOvercategoryHomEquiv p₂ T (w ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
        (simplicialOvercategoryHomEquiv p₁ T w).val := by
    rintro p₁ _ rfl w; simp
  dsimp only [Φ,Iso.trans_hom]
  rw [← Category.assoc,hEqVal (joinDiagram f R)]
  exact overcategoryJoinDiagram_iteratedOvercategoryJoinIso _ _ g

theorem natProbe {T : SSet.{u}} (k : K ⟶ R)
    (G : simplicialJoin T R ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :
    simplicialJoinBifunctor.map (𝟙 T ×ₘ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      (simplicialJoinAssociator T R Δ[0]).inv ≫ overcategoryJoinDiagram (SSet.const y) G =
    (simplicialJoinAssociator T K Δ[0]).inv ≫ overcategoryJoinDiagram (SSet.const y)
      (simplicialJoinBifunctor.map (𝟙 T ×ₘ k) ≫ G) := by
  erw [overcategoryJoinDiagram_comp (SSet.const y) (simplicialJoinBifunctor.map (𝟙 T ×ₘ k)) G,← Category.assoc _ _ (overcategoryJoinDiagram (SSet.const y) G),← Category.assoc (simplicialJoinAssociator T K Δ[0]).inv _ (overcategoryJoinDiagram (SSet.const y) G)]
  apply congrArg (fun a => a ≫ overcategoryJoinDiagram (SSet.const y) G)
  symm
  erw [Iso.inv_comp_eq, ← Category.assoc]
  exact (Iso.eq_comp_inv _).2 (simplicialJoinAssociator_naturality (𝟙 T) k (𝟙 (Δ[0] : SSet.{u})))

theorem evalProbe {T : SSet.{u}} (r : R _⦋0⦌)
    (G : simplicialJoin T R ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :
    simplicialJoinBifunctor.map (𝟙 T ×ₘ (SSet.const (jv r) : (Δ[0] : SSet.{u}) ⟶ _)) ≫
      (simplicialJoinAssociator T R Δ[0]).inv ≫ overcategoryJoinDiagram (SSet.const y) G =
    simplicialJoinBifunctor.map (𝟙 T ×ₘ (SSet.const r : (Δ[0] : SSet.{u}) ⟶ _)) ≫ G ≫
      simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) := by
  erw [← simplicialJoinInl_overcategoryJoinDiagram (SSet.const y) G, ← Category.assoc _ _ (overcategoryJoinDiagram (SSet.const y) G), ← Category.assoc _ (simplicialJoinInl (simplicialJoin T R) (Δ[0] : SSet.{u})) (overcategoryJoinDiagram (SSet.const y) G)]
  apply congrArg (fun a => a ≫ overcategoryJoinDiagram (SSet.const y) G)
  erw [Iso.comp_inv_eq,Category.assoc]
  refine Eq.trans ?_ (congrArg (simplicialJoinBifunctor.map (𝟙 T ×ₘ SSet.const r) ≫ ·)
    (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator T R (Δ[0] : SSet.{u})).symm)
  erw [← Functor.map_comp,prod_comp,Category.id_comp,SSet.const_comp]
  rfl

theorem sliceNaturality (k : K ⟶ R) :
    (Φ f R).hom ≫ simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _))
      (edgeDiagram_precomp f _ (joinProj_map k)) =
      constantSliceRestrict (overcategoryVertex f) k ≫ (Φ f K).hom := by
  have aux (T : SSet.{u}) (g : T ⟶ sliceCones f R) :
      (simplicialOvercategoryHomEquiv _ T ((g ≫ (Φ f R).hom) ≫
        simplicialOvercategoryRestrict (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _))
          (edgeDiagram_precomp f _ (joinProj_map k)))).val =
      (simplicialOvercategoryHomEquiv _ T ((g ≫ constantSliceRestrict (overcategoryVertex f) k) ≫
        (Φ f K).hom)).val := by
    rw [simplicialOvercategoryHomEquiv_restrict,probe,probe]
    have h : overcategoryJoinDiagram _ (g ≫ constantSliceRestrict (overcategoryVertex f) k) =
        simplicialJoinBifunctor.map (𝟙 T ×ₘ k) ≫ overcategoryJoinDiagram _ g := by
      unfold overcategoryJoinDiagram constantSliceRestrict
      rw [simplicialOvercategoryHomEquiv_restrict]
    rw [h]
    exact natProbe k (overcategoryJoinDiagram _ g)
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  simpa only [Category.id_comp] using aux _ (𝟙 _)

def evalJoin (r : R _⦋0⦌) := simplicialOvercategoryRestrict
    (SSet.const (jv r) : (Δ[0] : SSet.{u}) ⟶ _) (const_edgeDiagram_eq f (jv r) (joinProj_pt r))

def evalSlice := simplicialOvercategoryChange
    (SSet.const (overcategoryVertex f) : (Δ[0] : SSet.{u}) ⟶ _) (𝟙 Δ[0])
    (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
    (r := SSet.const x) (by rw [Category.id_comp,SSet.const_comp,simplicialOvercategoryProjection_overcategoryVertex])

theorem evalSquare (r : R _⦋0⦌) :
    (Φ f R).hom ≫ evalJoin f r =
      constantSliceRestrict (overcategoryVertex f) (SSet.const r : (Δ[0] : SSet.{u}) ⟶ R) ≫ evalSlice f := by
  have aux (T : SSet.{u}) (g : T ⟶ sliceCones f R) :
      (simplicialOvercategoryHomEquiv _ T ((g ≫ (Φ f R).hom) ≫ evalJoin f r)).val =
      (simplicialOvercategoryHomEquiv _ T ((g ≫ constantSliceRestrict (overcategoryVertex f)
        (SSet.const r : (Δ[0] : SSet.{u}) ⟶ R)) ≫ evalSlice f)).val := by
    dsimp only [evalJoin,evalSlice,constantSliceRestrict]
    rw [simplicialOvercategoryHomEquiv_restrict,probe,simplicialOvercategoryHomEquiv_change,← prod_id,
      CategoryTheory.Functor.map_id,Category.id_comp,simplicialOvercategoryHomEquiv_restrict,Category.assoc]
    exact evalProbe r (overcategoryJoinDiagram _ g)
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  simpa only [Category.id_comp] using aux _ (𝟙 _)

attribute [local instance] quasicategory_simplicialOvercategory
theorem changeTo {A B : SSet.{u}} (F : A ⟶ B) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (h : F.app (op ⦋0⦌) a = b) :
    simplicialOvercategoryChange (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) (𝟙 Δ[0]) F
      (r := SSet.const b) (by rw [Category.id_comp,SSet.const_comp,h]) = pointSliceMapTo F h := by
  subst b
  rw [pointSliceMapTo, eqToHom_refl,Category.comp_id]
  rfl

theorem evalProjection : evalSlice f = sphereSliceProjection f :=
  changeTo _ (pointProjection_vertex f)

theorem terminalSquare {A B D E : SSet.{u}}
     {F : A ⟶ B} {P : A ⟶ D} {G : B ⟶ E} {H : D ⟶ E}
    (w : F ≫ G = P ≫ H) {a b : A _⦋0⦌} (e : Edge a b)
    {a' b' : B _⦋0⦌} (ha : F.app (op ⦋0⦌) a = a') (hb : F.app (op ⦋0⦌) b = b')
    {i j : D _⦋0⦌} (hi : P.app (op ⦋0⦌) a = i) (hj : P.app (op ⦋0⦌) b = j)
    {i' : E _⦋0⦌} (hi' : G.app (op ⦋0⦌) a' = i')
    (l : H.app (op ⦋0⦌) i = i') (r : H.app (op ⦋0⦌) j = G.app (op ⦋0⦌) b')
    (t : IsTerminal (HomotopyCategory.mk b')) :
    (mapHomotopyCategory H).map
      (homMk ((e.map P).ofEq hi rfl) ≫ eqToHom (congrArg HomotopyCategory.mk hj)) ≫
       eqToHom (congrArg HomotopyCategory.mk r) =
    eqToHom (congrArg HomotopyCategory.mk l) ≫ eqToHom (congrArg HomotopyCategory.mk hi'.symm) ≫
      (mapHomotopyCategory G).map (t.from (HomotopyCategory.mk a')) := by
  subst a' b' i j i'
  erw [t.hom_ext (t.from _) (homMk (e.map F)),eqToHom_refl,eqToHom_refl,Category.comp_id,
    Category.id_comp,mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk]
  have aux {U V : A ⟶ E} (h : U = V)
      (l' : V.app (op ⦋0⦌) a = U.app (op ⦋0⦌) a)
      (r' : V.app (op ⦋0⦌) b = U.app (op ⦋0⦌) b) :
      homMk (e.map V) ≫ eqToHom (congrArg HomotopyCategory.mk r') =
      eqToHom (congrArg HomotopyCategory.mk l') ≫ homMk (e.map U) := by
    subst V
    rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp]
  exact aux w l r

variable [C.Quasicategory]
abbrev sl (y : C _⦋0⦌) := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
variable {s : simplicialJoin (Δ[0] : SSet.{u}) R ⟶ sl y}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ sl y}

omit [C.Quasicategory] in
theorem conePoint (J : EdgeLimitCone f (joinProj R))
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const (overcategoryVertex f))
    (hJ : overcategoryAmbientCone (SSet.const y) s = J.cone) :
    (Φ f R).hom.app (op ⦋0⦌) (coneSliceVertex s hs) = coneSliceVertex J.cone J.base_eq := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,probe]
  have hc : overcategoryJoinDiagram _ (SSet.yonedaEquiv.symm (coneSliceVertex s hs)) = s := by
    rw [overcategoryJoinDiagram,← simplicialOvercategoryVertexEquiv_apply_val,coneSliceVertex,
      Equiv.apply_symm_apply]
  rw [hc,coneSliceVertex,Equiv.apply_symm_apply]
  exact hJ

omit [C.Quasicategory] in
theorem matchPoint (J : EdgeLimitCone f (joinProj R))
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const (overcategoryVertex f))
    (hJ : overcategoryAmbientCone (SSet.const y) s = J.cone) (r : R _⦋0⦌) :
    (sphereSliceProjection f).app (op ⦋0⦌) (cotensorEvaluation s hs r) =
      J.eval (jv r) (joinProj_pt r) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (evalSquare f r) (op ⦋0⦌))
    (coneSliceVertex s hs)
  rw [NatTrans.comp_app,types_comp_apply,conePoint f J hs hJ,NatTrans.comp_app,types_comp_apply,
    restrict_eq_cotensorEvaluation,evalProjection] at h
  exact h.symm

omit [C.Quasicategory] in
theorem joinPoint {a : K _⦋0⦌} {r : R _⦋0⦌} (k : K ⟶ R) (hk : k.app (op ⦋0⦌) a = r) :
    (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌) (jv a) = jv r := by
  change (simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app
    (op ⦋0⦌) a = _
  rw [simplicialJoinInl_naturality,NatTrans.comp_app,types_comp_apply,hk]

theorem matchRes (J : EdgeLimitCone f (joinProj R)) (Q : EdgeLimitCone f (joinProj K))
    (hs : simplicialJoinInr _ _ ≫ s = SSet.const (overcategoryVertex f))
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex f)) (hl : IsLimitDiagram q)
    (hJ : overcategoryAmbientCone (SSet.const y) s = J.cone)
    (hQ : overcategoryAmbientCone (SSet.const y) q = Q.cone)
    {a : K _⦋0⦌} {r : R _⦋0⦌} (k : K ⟶ R) (hk : k.app (op ⦋0⦌) a = r) :
    (mapHomotopyCategory (sphereSliceProjection f)).map (cotensorMap hs hq hl k hk) ≫
      eqToHom (congrArg HomotopyCategory.mk (matchPoint f Q hq hQ a)) =
    eqToHom (congrArg HomotopyCategory.mk (matchPoint f J hs hJ r)) ≫
      J.res Q (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _)) (joinProj_map k)
        (jv r) (joinProj_pt r) (jv a) (joinProj_pt a) (joinPoint k hk) := by
  let v := (constantSliceRestrict (overcategoryVertex f) k).app (op ⦋0⦌) (coneSliceVertex s hs)
  let e := (exists_edge_of_isFinal (isFinal_coneSliceVertex hl hq) v).some
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (sliceNaturality f k) (op ⦋0⦌))
    (coneSliceVertex s hs)
  rw [NatTrans.comp_app,types_comp_apply,conePoint f J hs hJ,NatTrans.comp_app,types_comp_apply] at ha
  have w := evalSquare f a
  rw [evalProjection] at w
  rw [cotensorMap,finalClass_eq _ _ e]
  exact terminalSquare w e ha.symm (conePoint f Q hq hQ) (restrict_restrict_coneSliceVertex hs k hk)
    (restrict_eq_cotensorEvaluation hq a)
    (edgeConeEval_restrict f _ (joinProj_map k) J.cone J.base_eq _ (joinProj_pt a) _ (joinProj_pt r)
      (joinPoint k hk)) (matchPoint f J hs hJ r) (matchPoint f Q hq hQ a)
    (isTerminal_coneSliceVertex Q.base_eq Q.isLimit).some

end
end HigherToposTheory.RelativeHomotopySequence
end
