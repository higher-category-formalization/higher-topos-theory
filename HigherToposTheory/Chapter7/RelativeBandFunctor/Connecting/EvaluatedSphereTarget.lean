module

import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SpherePullbackTests
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.BoundaryTargetTransfer
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyTruncation
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedProductCone
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.TerminalBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter6.PointedCotensorMaps
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopySliceProduct
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter6.RelativeHomotopyActionNative
import all HigherToposTheory.Chapter6.OriginalHemisphere.TargetEvaluationCoherentInverse
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction

section
open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial CategoryTheory.Prod
universe u
namespace HigherToposTheory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
namespace RelativeHomotopySequence
variable {C R : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y)
  {s : simplicialJoin (Δ[0] : SSet.{u}) R ⟶ sl y}
  (hs : simplicialJoinInr _ _ ≫ s = SSet.const (overcategoryVertex f)) (hl : IsLimitDiagram s)

def ambient (hs : simplicialJoinInr _ _ ≫ s = SSet.const (overcategoryVertex f))
    (hl : IsLimitDiagram s) : EdgeLimitCone f (joinProj R) where
  cone := overcategoryAmbientCone (SSet.const y) s
  base_eq := by rw [simplicialJoinInr_overcategoryAmbientCone,hs,joinDiagram]
  isLimit := (isLimitDiagram_overcategory_iff _ _).mp hl

variable [C.Quasicategory] {n : ℕ} (τ : SphereTruncation (overcategoryVertex f) (n+1))

def sphereAmbient (τ : SphereTruncation (overcategoryVertex f) (n+1)) :=
  ambient f τ.cone_restrict τ.isLimit

omit [C.Quasicategory] in
theorem spherePoint (τ : SphereTruncation (overcategoryVertex f) (n+1)) :
    (sphereSliceProjection f).app (op ⦋0⦌) (overcategoryVertex τ.evaluation) =
      (sphereAmbient f τ).eval (jv (boundaryLastVertex (n+1))) (joinProj_pt _) :=
  (congrArg ((sphereSliceProjection f).app (op ⦋0⦌))
    (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)).trans
      (matchPoint f (sphereAmbient f τ) τ.cone_restrict rfl _)

theorem sphereRestriction {r : R _⦋0⦌} (k : Equator (n+1) ⟶ R)
    (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r) :
    (mapHomotopyCategory (sphereSliceProjection f)).map (sphereLeg τ hs k hk) ≫
      eqToHom (congrArg HomotopyCategory.mk (spherePoint f τ)) =
    eqToHom (congrArg HomotopyCategory.mk (matchPoint f (ambient f hs hl) hs rfl r)) ≫
      (ambient f hs hl).res (sphereAmbient f τ) (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _)) (joinProj_map k)
        (jv r) (joinProj_pt r) (jv (boundaryLastVertex (n+1))) (joinProj_pt _) (joinPoint k hk) := by
  erw [sphereLeg,Functor.map_comp,eqToHom_map,Category.assoc,eqToHom_trans]
  exact matchRes f (ambient f hs hl) (sphereAmbient f τ) hs τ.cone_restrict τ.isLimit rfl rfl k hk

end RelativeHomotopySequence
namespace RelativeHomotopySequence
open ArrowConeBundle
variable {C K R : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}

theorem resChange {π : R ⟶ (Δ[1] : SSet.{u})} {ρ : K ⟶ (Δ[1] : SSet.{u})}
    (J : EdgeLimitCone f π) (U V : EdgeLimitCone f ρ)
    (k : K ⟶ R) (w : k ≫ π = ρ)
    (r : R _⦋0⦌) (hr : π.app (op ⦋0⦌) r = stdSimplex.obj₀Equiv.symm 0)
    (a : K _⦋0⦌) (ha : ρ.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0)
    (hk : k.app (op ⦋0⦌) a = r) :
    J.res U k w r hr a ha hk ≫ (edgeLimitConeIso U V a ha).hom = J.res V k w r hr a ha hk := by
  dsimp only [edgeLimitConeIso,asIso_hom,EdgeLimitCone.res]
  erw [edgeConeResMap_comp]
  exact edgeConeResMap_congr f _ _ _ _ _ (Category.id_comp k) _ _ _ _ _ _ _ _
  · exact Category.id_comp _
  · rfl

variable (B : ArrowConeBundle f) (n : ℕ)
    (Q : EdgeLimitCone f (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (J : EdgeLimitCone f (joinProj R)) (r : R _⦋0⦌)

def relLeg (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    HomotopyCategory.mk (Q.eval (av r) (arrowShapeProj_zero_app _ _)) ⟶
      HomotopyCategory.mk (B.fibJoinVertex n) :=
  let w : k ≫ stdSimplex.isTerminalObj₀.from R =
      stdSimplex.isTerminalObj₀.from (Equator n) ≫ 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  Q.res (B.fibArrow n) (arrowShapeMap k (𝟙 _) w) (arrowShapeMap_proj _ _ _)
    (av r) (arrowShapeProj_zero_app _ _) (fibArrowBase n) (fibArrowBase_proj n)
    (by change (arrowShapeZero _ ≫ arrowShapeMap k (𝟙 _) w).app (op ⦋0⦌) (boundaryLastVertex n) = _
        rw [arrowShapeZero_map,NatTrans.comp_app,types_comp_apply,hk]) ≫ (B.fibJoinToArrowIso n).inv

def relInput :
    HomotopyCategory.mk (J.eval (jv r) (joinProj_pt r)) ≅
      HomotopyCategory.mk (Q.eval (av r) (arrowShapeProj_zero_app _ _)) :=
  letI := joinResIso Q J r
  asIso (J.res Q (toJoin R) (toJoin_proj R) (jv r) (joinProj_pt r)
    (av r) (arrowShapeProj_zero_app _ _) (toJoin_pt r))

theorem relChange (U : EdgeLimitCone f (joinProj (Equator n)))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    J.res U (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _)) (joinProj_map k)
      (jv r) (joinProj_pt r) (jv (boundaryLastVertex n)) (joinProj_pt _) (joinPoint k hk) ≫
      (edgeLimitConeIso U (B.fibJoin n) (fibJoinBase n) (fibJoinBase_proj n)).hom =
      (relInput Q J r).hom ≫ relLeg B n Q r k hk := by
  erw [resChange,relLeg,← Category.assoc]
  have h := joinResSquare B n Q J r k hk
  exact (Iso.eq_comp_inv _).2 h.symm

section
variable {D : SSet.{u}} {d : ℕ}
  (υ : SphereTruncation (overcategoryVertex f) (d+1))
  {t : simplicialJoin (Δ[0] : SSet.{u}) R ⟶ sl y}
  (ht : simplicialJoinInr _ _ ≫ t = SSet.const (overcategoryVertex f))
  (H : sl x ⟶ D) (P : sl (overcategoryVertex f) ⟶ D)

open RelativeHomotopyActionReconciliation.Degree
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem exactTarget (hl : IsLimitDiagram t)
    (F : sl (overcategoryVertex f) ⟶ sl x) (hF : F = sphereSliceProjection f)
    (hp : P = F ≫ H)
    (hv : F.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) =
      (sphereAmbient f υ).eval (fibJoinBase (d+1)) (fibJoinBase_proj _)) :
    let M := mapHomotopyCategory H
    let b := projectedIso F H hp (v := overcategoryVertex υ.evaluation) (eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
      edgeLimitConeIso (sphereAmbient f υ) (B.fibJoin (d+1)) (fibJoinBase (d+1)) (fibJoinBase_proj _))
    ∃ a : (mapHomotopyCategory P).obj (HomotopyCategory.mk (cotensorEvaluation t ht r)) ≅
      M.obj (HomotopyCategory.mk (Q.eval (av r) (arrowShapeProj_zero_app _ _))),
    ∀ (k : Equator (d+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (d+1)) = r),
      (mapHomotopyCategory P).map (sphereLeg υ ht k hk) ≫ b.hom =
        a.hom ≫ M.map (relLeg B (d+1) Q r k hk) := by
  subst P
  subst F
  intro M b
  let J := ambient f ht hl
  let i := eqToIso (congrArg HomotopyCategory.mk (matchPoint f J ht rfl r))
  refine ⟨M.mapIso (i ≪≫ relInput Q J r), ?_⟩
  intro k hk
  have w := sphereRestriction f ht hl υ k hk
  have v := relChange B (d+1) Q J r (sphereAmbient f υ) k hk
  have sq := congrArg (· ≫ (edgeLimitConeIso (sphereAmbient f υ) (B.fibJoin (d+1))
    (fibJoinBase (d+1)) (fibJoinBase_proj _)).hom) w
  erw [Category.assoc,Category.assoc,v,← Category.assoc _ (relInput Q J r).hom] at sq
  have hh := congrArg M.map sq
  erw [M.map_comp,M.map_comp _ (relLeg B (d+1) Q r k hk)] at hh
  erw [← HigherToposTheory.RelativeHomotopyBoundary.mapHomotopyCategory_comp_map (sphereSliceProjection f) H]
  exact hh

end
end RelativeHomotopySequence
end
end HigherToposTheory
end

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
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem markedCriterion {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) (m₀ : ℕ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) (m₀+2))
    (B : ArrowConeBundle (triangleEdgeInSlice σ))
    (k : targetOver (triangleEdgeInSlice σ) (m₀+2) ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences k.left)
    (hk : nativeTargetIncl (triangleEdgeInSlice σ) (m₀+2) ≫ k = evaluatedSphereToRepresentable (triangleEdgeInSlice σ) (m₀+2) υ)
    (J : EdgeLimitCone (triangleEdgeInSlice σ) (fibJoinProj (m₀+2)))
    (hJ : overcategoryAmbientCone (SSet.const (overcategoryVertex g)) υ.cone = J.cone)
    (τ : SphereTruncation (overcategoryVertex g) ((m₀+2)+1)) (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (W : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hX : IsInfinityTopos.{u,u+1} C)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory] :
    let n := m₀+2
    let U := typedSlicePullback f F
    let e := triangleEdgeInSlice σ
    let G := sphereSliceProjection h
    let hp := triangleProjection σ
    letI := W.comparison_isIso
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        let tIso := eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
          edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)
        let s := inv (homMk W.comparison) ≫ (projectedIso proj G hp sIso).hom
        let δ := (mapHomotopyCategory G).map (B.rawδ n)
        let q := (projectedIso proj G hp tIso).inv ≫ homMk (υ.unit.map (triangleBoundaryProjection σ))
        let v := U.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)
        let w := (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object
        let _GS : GrpObj (HomotopyCategory.mk ((U).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
          projectedGroup (isInfinityTopos_simplicialOvercategory hX z) τ
            (sphereSliceProjection g ≫ U)
            (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF)
        let _GT := projectedGroup (isInfinityTopos_simplicialOvercategory
          (isInfinityTopos_simplicialOvercategory hX z) (overcategoryVertex g)) υ
          (triangleBoundaryProjection σ) (targetProducts hX σ)
        ∀ (A : GrpObj (HomotopyCategory.mk v)) (T : GrpObj (HomotopyCategory.mk w)),
          letI := A
          letI := T
          IsMonHom (homMk (originalSphereUnit τ U)) →
          IsMonHom (homMk (υ.unit.map (triangleBoundaryProjection σ))) →
          HasTriangleLegs υ (triangleBoundaryProjection σ) ∧
          ∀ {V R : SSet.{u+1}} [R.KanComplex] {p : R _⦋0⦌}
            {i₁ i₂ : Equator (n+1) ⟶ V} {j : V ⟶ R} {c : Equator (n+1) ⟶ R}
            (d : IsSphereComultiplication i₁ i₂ j p c)
            {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ RelativeHomotopyBoundary.pointSlice C z}
            (ha : simplicialJoinInr _ _ ≫ a = SSet.const (overcategoryVertex g)) (_ : IsLimitDiagram a),
            let L := fun k hk => (mapHomotopyCategory (sphereSliceProjection g ≫ U)).map (sphereLeg τ ha k hk)
            let l := L (i₁ ≫ j) d.inl_app
            let r := L (i₂ ≫ j) d.inr_app
            let m := L c d.comul_app
            (IsMonHom (homMk W.boundary ≫ I.hom) ↔
              lift ((l ≫ s) ≫ δ ≫ q) ((r ≫ s) ≫ δ ≫ q) ≫ μ[HomotopyCategory.mk w] =
                (m ≫ s) ≫ δ ≫ q) := by
  obtain ⟨hv,H⟩ := triangleTest σ (m₀+2) υ B k he hk J hJ τ P (typedSlicePullback f F) W
    (isInfinityTopos_simplicialOvercategory hX x)
  refine ⟨hv, ?_⟩
  intro tIso s δ q v w GS GT A T hA hT
  have legs : HasTriangleLegs (G₀ := A) τ (sphereSliceProjection g ≫ typedSlicePullback f F) := projectedLegs (G₀ := A) (isInfinityTopos_simplicialOvercategory hX z) τ _
    (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF) hA
  have tlegs : HasTriangleLegs (G₀ := T) υ (triangleBoundaryProjection σ) := projectedLegs (G₀ := T) (isInfinityTopos_simplicialOvercategory
    (isInfinityTopos_simplicialOvercategory hX z) (overcategoryVertex g)) υ _ (targetProducts hX σ) hT
  refine ⟨tlegs, ?_⟩
  intro V R _ p i₁ i₂ j c d a ha lim
  obtain ⟨hs,hm⟩ := legs d ha lim
  exact @H A T _ _ _ _ hs hm

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial CategoryTheory.Prod MonObj
universe u
namespace HigherToposTheory.RelativeHomotopySequence
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open RelativeHomotopyActionReconciliation.Degree ArrowConeBundle

theorem liftRestrictions {A D : Type*} [Category A] [Category D] [CartesianMonoidalCategory D]
    (M : A ⥤ D) [M.Full] [M.Faithful] {X Y Z : A} {U V : D}
    (a : U ≅ M.obj X) (b : V ≅ M.obj Y) (l r : U ⟶ V) (u v : X ⟶ Y)
    (hl : l ≫ b.hom = a.hom ≫ M.map u) (hr : r ≫ b.hom = a.hom ≫ M.map v)
    (hs : ∃ s, s ≫ lift l r = 𝟙 _) (p q : Z ⟶ Y) :
    ∃ z : Z ⟶ X, z ≫ u = p ∧ z ≫ v = q := by
  obtain ⟨s,hs⟩ := hs
  have h₁ : s ≫ l = fst V V := by
    simpa only [Category.assoc,lift_fst,Category.id_comp] using congrArg (· ≫ fst V V) hs
  have h₂ : s ≫ r = snd V V := by
    simpa only [Category.assoc,lift_snd,Category.id_comp] using congrArg (· ≫ snd V V) hs
  let w := lift (M.map p ≫ b.inv) (M.map q ≫ b.inv)
  refine ⟨M.preimage (w ≫ s ≫ a.hom), M.map_injective ?_, M.map_injective ?_⟩
  · rw [M.map_comp, M.map_preimage, Category.assoc, Category.assoc, ← hl, ← Category.assoc s, h₁,
      ← Category.assoc, lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [M.map_comp, M.map_preimage, Category.assoc, Category.assoc, ← hr, ← Category.assoc s, h₂,
      ← Category.assoc, lift_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem pairTarget {C D R V : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory] [R.KanComplex]
    {x y : C _⦋0⦌} {f : Edge x y} {d : ℕ}
    (B : ArrowConeBundle f) (Q : EdgeLimitCone f (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (r : R _⦋0⦌) (υ : SphereTruncation (overcategoryVertex f) (d+1))
    {t : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ sl y}
    (ht : simplicialJoinInr _ _ ≫ t = SSet.const (overcategoryVertex f)) (hl : IsLimitDiagram t)
    (H : sl x ⟶ D) (P : sl (overcategoryVertex f) ⟶ D)
    [T : GrpObj (HomotopyCategory.mk (P.app (op ⦋0⦌) υ.object))]
    (legs : HasTriangleLegs υ P)
    (F : sl (overcategoryVertex f) ⟶ sl x) (hF : F = sphereSliceProjection f)
    (hp : P = F ≫ H)
    (hv : F.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) =
      (sphereAmbient f υ).eval (fibJoinBase (d+1)) (fibJoinBase_proj _))
    {i₁ i₂ : Equator (d+1) ⟶ V} {j : V ⟶ R} {c : Equator (d+1) ⟶ R}
    (e : IsSphereComultiplication i₁ i₂ j r c)
    [(mapHomotopyCategory H).IsEquivalence] {Z : (sl x).HomotopyCategory}
    (p q : Z ⟶ HomotopyCategory.mk (B.fibJoinVertex (d+1))) :
    ∃ z : Z ⟶ HomotopyCategory.mk (Q.eval (av r) (arrowShapeProj_zero_app _ _)),
      z ≫ relLeg B (d+1) Q r (i₁ ≫ j) e.inl_app = p ∧
      z ≫ relLeg B (d+1) Q r (i₂ ≫ j) e.inr_app = q := by
  obtain ⟨a,ha⟩ := exactTarget B Q r υ ht H P hl F hF hp hv
  exact liftRestrictions (mapHomotopyCategory H) a _ _ _ _ _
    (ha _ e.inl_app) (ha _ e.inr_app) (legs e ht hl).1 p q

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial CategoryTheory.Prod MonObj
universe u
namespace HigherToposTheory.RelativeHomotopySequence
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open RelativeHomotopyActionReconciliation.Degree ArrowConeBundle

theorem transportLaw {D : Type*} [Category D] [CartesianMonoidalCategory D]
    {A B C E T : D} [GrpObj T] (a : A ≅ B) (b : C ≅ E) (t : C ⟶ T)
    {l r m : A ⟶ C} {u v w : B ⟶ E}
    (hl : l ≫ b.hom = a.hom ≫ u) (hr : r ≫ b.hom = a.hom ≫ v)
    (hm : m ≫ b.hom = a.hom ≫ w)
    (h : lift (l ≫ t) (r ≫ t) ≫ μ[T] = m ≫ t) :
    lift (u ≫ b.inv ≫ t) (v ≫ b.inv ≫ t) ≫ μ[T] = w ≫ b.inv ≫ t := by
  apply (cancel_epi a.hom).1
  rw [← Category.assoc, comp_lift, ← Category.assoc a.hom u, ← Category.assoc a.hom v,
    ← Category.assoc a.hom w, ← hl, ← hr, ← hm]
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem targetLaw {C D R V : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory] [R.KanComplex]
    {x y : C _⦋0⦌} {f : Edge x y} {d : ℕ}
    (B : ArrowConeBundle f) (Q : EdgeLimitCone f (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (r : R _⦋0⦌) (υ : SphereTruncation (overcategoryVertex f) (d+1))
    {t : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ sl y}
    (ht : simplicialJoinInr _ _ ≫ t = SSet.const (overcategoryVertex f)) (hl : IsLimitDiagram t)
    (H : sl x ⟶ D) (P : sl (overcategoryVertex f) ⟶ D)
    [T : GrpObj (HomotopyCategory.mk (P.app (op ⦋0⦌) υ.object))]
    (legs : HasTriangleLegs υ P)
    (F : sl (overcategoryVertex f) ⟶ sl x) (hF : F = sphereSliceProjection f)
    (hp : P = F ≫ H)
    (hv : F.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) =
      (sphereAmbient f υ).eval (fibJoinBase (d+1)) (fibJoinBase_proj _))
    {i₁ i₂ : Equator (d+1) ⟶ V} {j : V ⟶ R} {c : Equator (d+1) ⟶ R}
    (e : IsSphereComultiplication i₁ i₂ j r c) :
    let b := projectedIso F H hp (v := overcategoryVertex υ.evaluation)
      (eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
      edgeLimitConeIso (sphereAmbient f υ) (B.fibJoin (d+1)) (fibJoinBase (d+1)) (fibJoinBase_proj _))
    let q := b.inv ≫ HomotopyCategory.homMk (υ.unit.map P)
    let L := fun k hk => (mapHomotopyCategory H).map (relLeg B (d+1) Q r k hk) ≫ q
    lift (L (i₁ ≫ j) e.inl_app) (L (i₂ ≫ j) e.inr_app) ≫
      μ[HomotopyCategory.mk (P.app (op ⦋0⦌) υ.object)] = L c e.comul_app := by
  obtain ⟨a,ha⟩ := exactTarget B Q r υ ht H P hl F hF hp hv
  intro b q L
  exact transportLaw a b (HomotopyCategory.homMk (υ.unit.map P))
    (ha _ e.inl_app) (ha _ e.inr_app) (ha _ e.comul_app) (legs e ht hl).2

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial CategoryTheory.Prod MonObj
universe u
namespace HigherToposTheory.RelativeHomotopySequence
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open RelativeHomotopyActionReconciliation.Degree ArrowConeBundle
theorem pairValue {A D : Type*} [Category A] [Category D] [CartesianMonoidalCategory D]
    (M : A ⥤ D) {X Y Z : A} {T : D} [GrpObj T] (q : M.obj Y ⟶ T)
    (l r m : X ⟶ Y) (z : Z ⟶ X) (a b : Z ⟶ Y)
    (ha : z ≫ l = a) (hb : z ≫ r = b)
    (hm : lift (M.map l ≫ q) (M.map r ≫ q) ≫ μ[T] = M.map m ≫ q) :
    lift (M.map a ≫ q) (M.map b ≫ q) ≫ μ[T] = M.map (z ≫ m) ≫ q := by
  rw [← ha, ← hb,M.map_comp,M.map_comp,M.map_comp,Category.assoc,Category.assoc,
    Category.assoc,← comp_lift,Category.assoc,hm]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem relativeProduct {C D R V : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory] [R.KanComplex]
    {x y : C _⦋0⦌} {f : Edge x y} {d : ℕ}
    (B : ArrowConeBundle f) (Q : EdgeLimitCone f (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (r : R _⦋0⦌) (υ : SphereTruncation (overcategoryVertex f) (d+1))
    {t : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ sl y}
    (ht : simplicialJoinInr _ _ ≫ t = SSet.const (overcategoryVertex f)) (hl : IsLimitDiagram t)
    (H : sl x ⟶ D) (P : sl (overcategoryVertex f) ⟶ D)
    [T : GrpObj (HomotopyCategory.mk (P.app (op ⦋0⦌) υ.object))]
    (legs : HasTriangleLegs υ P)
    (F : sl (overcategoryVertex f) ⟶ sl x) (hF : F = sphereSliceProjection f)
    (hp : P = F ≫ H)
    (hv : F.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) =
      (sphereAmbient f υ).eval (fibJoinBase (d+1)) (fibJoinBase_proj _))
    {i₁ i₂ : Equator (d+1) ⟶ V} {j : V ⟶ R} {c : Equator (d+1) ⟶ R}
    (e : IsSphereComultiplication i₁ i₂ j r c)
    [(mapHomotopyCategory H).IsEquivalence] {Z : (sl x).HomotopyCategory}
    (a b : Z ⟶ HomotopyCategory.mk (B.fibJoinVertex (d+1))) :
    let i := projectedIso F H hp (v := overcategoryVertex υ.evaluation)
      (eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
      edgeLimitConeIso (sphereAmbient f υ) (B.fibJoin (d+1)) (fibJoinBase (d+1)) (fibJoinBase_proj _))
    let q := i.inv ≫ HomotopyCategory.homMk (υ.unit.map P)
    let M := mapHomotopyCategory H
    ∃ z : Z ⟶ HomotopyCategory.mk (Q.eval (av r) (arrowShapeProj_zero_app _ _)),
      z ≫ relLeg B (d+1) Q r (i₁ ≫ j) e.inl_app = a ∧
      z ≫ relLeg B (d+1) Q r (i₂ ≫ j) e.inr_app = b ∧
      lift (M.map a ≫ q) (M.map b ≫ q) ≫ μ[HomotopyCategory.mk (P.app (op ⦋0⦌) υ.object)] =
        M.map (z ≫ relLeg B (d+1) Q r c e.comul_app) ≫ q := by
  obtain ⟨z,h₁,h₂⟩ := pairTarget B Q r υ ht hl H P legs F hF hp hv e a b
  intro i q M
  exact ⟨z,h₁,h₂,pairValue M q _ _ _ z a b h₁ h₂ (targetLaw B Q r υ ht hl H P legs F hF hp hv e)⟩

end
end HigherToposTheory.RelativeHomotopySequence
end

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

def RelativeLaw {C D : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory]
    {x y : C _⦋0⦌} {f : Edge x y} (B : ArrowConeBundle f) (d : ℕ)
    (H : RelativeHomotopySequence.sl x ⟶ D) {w : D _⦋0⦌} [GrpObj (HomotopyCategory.mk w)]
    (q : (mapHomotopyCategory H).obj (HomotopyCategory.mk (B.fibJoinVertex (d+1))) ⟶
      HomotopyCategory.mk w) : Prop :=
  ∀ {V R : SSet.{u+1}} [R.KanComplex] {p : R _⦋0⦌}
    {i₁ i₂ : Equator (d+1) ⟶ V} {j : V ⟶ R} {c : Equator (d+1) ⟶ R}
    (e : IsSphereComultiplication i₁ i₂ j p c)
    {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ RelativeHomotopySequence.sl y}
    (_ : simplicialJoinInr _ _ ≫ a = SSet.const (overcategoryVertex f)) (_ : IsLimitDiagram a)
    (Q : EdgeLimitCone f (arrowShapeProj (stdSimplex.isTerminalObj₀.from R))),
    let L := fun k hk => (mapHomotopyCategory H).map (relLeg B (d+1) Q p k hk) ≫ q
    lift (L (i₁ ≫ j) e.inl_app) (L (i₂ ≫ j) e.inr_app) ≫ μ[HomotopyCategory.mk w] =
      L c e.comul_app

namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem pairedCriterion {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) (m₀ : ℕ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) (m₀+2))
    (B : ArrowConeBundle (triangleEdgeInSlice σ))
    (k : targetOver (triangleEdgeInSlice σ) (m₀+2) ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences k.left)
    (hk : nativeTargetIncl (triangleEdgeInSlice σ) (m₀+2) ≫ k = evaluatedSphereToRepresentable (triangleEdgeInSlice σ) (m₀+2) υ)
    (τ : SphereTruncation (overcategoryVertex g) ((m₀+2)+1)) (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (W : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hX : IsInfinityTopos.{u,u+1} C)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory] :
    let n := m₀+2
    let U := typedSlicePullback f F
    let e := triangleEdgeInSlice σ
    let J : EdgeLimitCone e (fibJoinProj n) := sphereAmbient e υ
    let G := sphereSliceProjection h
    let hp := triangleProjection σ
    letI := W.comparison_isIso
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        let tIso := eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
          edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)
        let s := inv (homMk W.comparison) ≫ (projectedIso proj G hp sIso).hom
        let δ := (mapHomotopyCategory G).map (B.rawδ n)
        let q := (projectedIso proj G hp tIso).inv ≫ homMk (υ.unit.map (triangleBoundaryProjection σ))
        let v := U.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)
        let w := (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object
        let _GS : GrpObj (HomotopyCategory.mk ((U).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
          projectedGroup (isInfinityTopos_simplicialOvercategory hX z) τ
            (sphereSliceProjection g ≫ U)
            (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF)
        let _GT := projectedGroup (isInfinityTopos_simplicialOvercategory
          (isInfinityTopos_simplicialOvercategory hX z) (overcategoryVertex g)) υ
          (triangleBoundaryProjection σ) (targetProducts hX σ)
        ∀ (A : GrpObj (HomotopyCategory.mk v)) (T : GrpObj (HomotopyCategory.mk w)),
          letI := A
          letI := T
          IsMonHom (homMk (originalSphereUnit τ U)) →
          IsMonHom (homMk (υ.unit.map (triangleBoundaryProjection σ))) →
          RelativeLaw B (m₀+1) G (w := w) q ∧
          ∀ {V R : SSet.{u+1}} [R.KanComplex] {p : R _⦋0⦌}
            {i₁ i₂ : Equator (n+1) ⟶ V} {j : V ⟶ R} {c : Equator (n+1) ⟶ R}
            (d : IsSphereComultiplication i₁ i₂ j p c)
            {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ RelativeHomotopyBoundary.pointSlice C z}
            (ha : simplicialJoinInr _ _ ≫ a = SSet.const (overcategoryVertex g)) (_ : IsLimitDiagram a),
            let L := fun k hk => (mapHomotopyCategory (sphereSliceProjection g ≫ U)).map (sphereLeg τ ha k hk)
            let l := L (i₁ ≫ j) d.inl_app
            let r := L (i₂ ≫ j) d.inr_app
            let m := L c d.comul_app
            (IsMonHom (homMk W.boundary ≫ I.hom) ↔
              lift ((l ≫ s) ≫ δ ≫ q) ((r ≫ s) ≫ δ ≫ q) ≫ μ[HomotopyCategory.mk w] =
                (m ≫ s) ≫ δ ≫ q) := by
  obtain ⟨hv,H⟩ := markedCriterion σ m₀ υ B k he hk (sphereAmbient (triangleEdgeInSlice σ) υ) rfl τ P F hF W hX
  refine ⟨hv, ?_⟩
  intro tIso s δ q v w GS GT A T hA hT
  obtain ⟨legs,source⟩ := H A T hA hT
  refine ⟨?_,source⟩
  unfold RelativeLaw
  intro V R _ p i₁ i₂ j c d a ha hl Q
  exact targetLaw B Q p υ ha hl (sphereSliceProjection h) (triangleBoundaryProjection σ)
    legs (RelativeHomotopyDeltaComparison.boundarySliceToSource (triangleEdgeInSlice σ))
    (nativeBaseIso_source (triangleEdgeInSlice σ)) (triangleProjection σ) hv d

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end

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

namespace RelativeHomotopySequence
open ArrowConeBundle
theorem mapPullBoundary {C D R : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    {x y : C _⦋0⦌} {e : Edge x y} (B : ArrowConeBundle e)
    (F : C ⟶ D) (hF : ∀ {K : SSet.{u+1}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u+1}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F))
    (r : R _⦋0⦌) (Q : EdgeLimitCone e (arrowShapeProj (pc r)))
    (hQ : IsLimitDiagram (Q.cone ≫ F)) {n : ℕ}
    (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r) :
    let M := mapHomotopyCategory (pointSliceMap F x)
    let _ := finite_fibJoinShape.{u+1} n
    M.map (pullLeg r Q B k hk ≫ B.rawδ n) ≫
        eqToHom (congrArg HomotopyCategory.mk ((B.fibJoin n).eval_map F
          (hF _ (B.fibJoin n).isLimit) (fibJoinBase n) (fibJoinBase_proj _))) =
      eqToHom (congrArg HomotopyCategory.mk (Q.eval_map F hQ (pv r) (arrowShapeProj_zero_app _ _))) ≫
        pullLeg r (Q.map F hQ) (B.map F hF) k hk ≫ (B.map F hF).rawδ n := by
  intro M _
  have h := (B.map_raw_eq F hF n).2.2
  erw [M.map_comp,Category.assoc,h,← Category.assoc,← Category.assoc _ (pullLeg r (Q.map F hQ) (B.map F hF) k hk)]
  refine congrArg (· ≫ (B.map F hF).rawδ n) ?_
  let _ := finite_pullShape.{u+1} (n+1)
  unfold pullLeg
  exact map_edgeConeResMap F e Q.cone Q.base_eq (B.pull (n+1)).cone (B.pull (n+1)).base_eq
    (B.pull (n+1)).isLimit (hF _ (B.pull (n+1)).isLimit) _ _ _ _ _ _ _

end RelativeHomotopySequence
end
end HigherToposTheory
end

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

namespace RelativeHomotopySequence
open ArrowConeBundle
theorem invRes {A D : Type*} [Category A] [Category D] (M : A ⥤ D)
    {u v w : A} {x y z : D} (i : w ≅ v) (j : z ≅ y)
    (a : M.obj u ⟶ x) (b : M.obj v ⟶ y) (c : M.obj w ⟶ z)
    (l : u ⟶ v) (r : x ⟶ y)
    (hl : M.map l ≫ b = a ≫ r) (hi : M.map i.hom ≫ b = c ≫ j.hom) :
    M.map (l ≫ i.inv) ≫ c = a ≫ r ≫ j.inv := by
  apply (cancel_mono j.hom).1
  rw [Category.assoc,← hi,← M.map_comp_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,hl]

theorem mapRelLeg {C D R : SSet.{u+1}} [C.Quasicategory] [D.Quasicategory]
    {x y : C _⦋0⦌} {e : Edge x y} (B : ArrowConeBundle e)
    (F : C ⟶ D) (hF : ∀ {K : SSet.{u+1}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u+1}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F))
    (r : R _⦋0⦌) (Q : EdgeLimitCone e (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (hQ : IsLimitDiagram (Q.cone ≫ F)) {n : ℕ}
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    let M := mapHomotopyCategory (pointSliceMap F x)
    let _ := finite_fibJoinShape.{u+1} n
    M.map (relLeg B n Q r k hk) ≫
        eqToHom (congrArg HomotopyCategory.mk ((B.fibJoin n).eval_map F
          (hF _ (B.fibJoin n).isLimit) (fibJoinBase n) (fibJoinBase_proj _))) =
      eqToHom (congrArg HomotopyCategory.mk (Q.eval_map F hQ (av r) (arrowShapeProj_zero_app _ _))) ≫
        relLeg (B.map F hF) n (Q.map F hQ) r k hk := by
  intro M _
  let _ := finite_fibArrowShape.{u+1} n
  let _ := finite_fibJoinShape.{u+1} n
  unfold relLeg
  refine invRes M (B.fibJoinToArrowIso n) ((B.map F hF).fibJoinToArrowIso n) _
    (eqToHom (congrArg HomotopyCategory.mk ((B.fibArrow n).eval_map F
      (hF _ (B.fibArrow n).isLimit) (fibArrowBase n) (fibArrowBase_proj _)))) _ _ _ ?_ ?_
  · exact map_edgeConeResMap F e Q.cone Q.base_eq (B.fibArrow n).cone (B.fibArrow n).base_eq
      (B.fibArrow n).isLimit (hF _ (B.fibArrow n).isLimit) _ _ _ _ _ _ _
  · exact map_edgeConeResMap F e (B.fibJoin n).cone (B.fibJoin n).base_eq
      (B.fibArrow n).cone (B.fibArrow n).base_eq (B.fibArrow n).isLimit (hF _ (B.fibArrow n).isLimit)
      (fibArrowToJoin n) (fibArrowToJoin_proj n) (fibJoinBase n) (fibJoinBase_proj n)
      (fibArrowBase n) (fibArrowBase_proj n) (fibArrowToJoin_base n)

end RelativeHomotopySequence
end
end HigherToposTheory
end
