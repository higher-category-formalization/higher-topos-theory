module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.BoundaryTargetTransfer
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyActionCartesian
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianSquare
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SpherePullbackTests
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedProductCone
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.TerminalBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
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
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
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
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter6.RelativeHomotopyActionNative
import all HigherToposTheory.Chapter6.OriginalHemisphere.TargetEvaluationCoherentInverse
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedSphereTarget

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

def IsCartesianSourceComparison {C : SSet.{u}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) {i : ℕ}
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (H : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)) : Prop :=
  ∃ T : OriginalCartesianSourceClass f F H
      ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation))
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
      (originalProductCartesianSquare σ P),
    HomotopyCategory.homMk B.comparison = HomotopyCategory.homMk T.edge
namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
theorem familyFixed {X D R : SSet.{u+1}} [X.Quasicategory] {x y : X _⦋0⦌} {e : Edge x y}
    (n : ℕ) (B : ArrowConeBundle e) (τ : SphereTruncation y (n+1)) (P : BoundarySourceProduct e τ)
    (r : R _⦋0⦌) {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ X}
    (ha : simplicialJoinInr _ _ ≫ a = SSet.const y) (hl : IsLimitDiagram a)
    (J : EdgeLimitCone e (arrowShapeProj (pc r)))
    (P₁ : EvaluatedProduct (cotensorEvaluation a ha r) (overcategoryVertex e))
    (G : RelativeHomotopyBoundary.pointSlice X x ⟶ D) (T : boundarySlice e ⟶ D)
    (hp : T = RelativeHomotopyDeltaComparison.boundarySliceToSource e ≫ G)
    (H : RelativeHomotopyBoundary.pointSlice X y ⟶ D)
    (U : (mapHomotopyCategory T).obj (HomotopyCategory.mk (overcategoryVertex P₁.evaluation)) ≅
      (mapHomotopyCategory H).obj (HomotopyCategory.mk (cotensorEvaluation a ha r)))
    (V : (mapHomotopyCategory T).obj (HomotopyCategory.mk (overcategoryVertex P.evaluation)) ≅
      (mapHomotopyCategory H).obj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)))
    (hn : ∀ (l : HomotopyCategory.mk (cotensorEvaluation a ha r) ⟶
        HomotopyCategory.mk (overcategoryVertex τ.evaluation)),
      (mapHomotopyCategory T).map
        (eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P₁).symm) ≫
          sliceProdMap (evaluatedProductToSliceProdCone P₁) (evaluatedProductToSliceProdCone P) l ≫
          eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P))) ≫
        V.hom = U.hom ≫ (mapHomotopyCategory H).map l) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
    let s := V.inv ≫ (projectedIso proj G hp sIso).hom
    let M := mapHomotopyCategory H
    let N := mapHomotopyCategory G
    ∃ I : N.obj (HomotopyCategory.mk (J.eval (pv r) (arrowShapeProj_zero_app _ _))) ≅
        M.obj (HomotopyCategory.mk (cotensorEvaluation a ha r)),
      ∀ (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r),
        N.map (pullLeg r J B k hk) = I.hom ≫ M.map (sphereLeg τ ha k hk) ≫ s := by
  intro proj P_cone sIso s M N
  let L := evaluatedProductToSliceProdCone P₁
  let i := pullShapeIsoSliceProd e r ha hl L J
  let j := pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))
  let e₁ := eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P₁).symm)
  obtain ⟨I,hi⟩ := projectFixed proj G T hp
    (a := HomotopyCategory.mk (overcategoryVertex P₁.evaluation))
    (v := HomotopyCategory.mk (overcategoryVertex L.ev₁))
    (b := overcategoryVertex P.evaluation)
    (u := overcategoryVertex P_cone.ev₁)
    (w := overcategoryVertex (evaluatedProductToSliceProdCone P).ev₁)
    (x := HomotopyCategory.mk (J.eval (pv r) (arrowShapeProj_zero_app _ _)))
    (y := HomotopyCategory.mk (B.pullVertex (n+1)))
    (s := M.obj (HomotopyCategory.mk (cotensorEvaluation a ha r)))
    (t := M.obj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)))
    i j e₁
    (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P).symm
    (transportedVertex (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
      (evaluatedProductToSliceProdCone P))
    ((congrArg (proj.app (op ⦋0⦌))
      (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
      (boundarySliceToSource_eq_iterSliceToSource_app e _))
    U V
  refine ⟨I, ?_⟩
  intro k hk
  exact hi (pullLeg r J B k hk) (sliceProdMap L (evaluatedProductToSliceProdCone P)
    (sphereLeg τ ha k hk)) (M.map (sphereLeg τ ha k hk)) (exactPull τ P ha hl r L J B k hk) (hn _)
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

namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
theorem edgeFamily {X D R Y : SSet.{u+1}} [X.Quasicategory] {x y : X _⦋0⦌} {e : Edge x y}
    (n : ℕ) (B : ArrowConeBundle e) (τ : SphereTruncation y (n+1)) (P : BoundarySourceProduct e τ)
    (r : R _⦋0⦌) {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ X}
    (ha : simplicialJoinInr _ _ ≫ a = SSet.const y) (hl : IsLimitDiagram a)
    (J : EdgeLimitCone e (arrowShapeProj (pc r)))
    (P₁ : EvaluatedProduct (cotensorEvaluation a ha r) (overcategoryVertex e))
    (G : RelativeHomotopyBoundary.pointSlice X x ⟶ D) (T : boundarySlice e ⟶ D)
    (hp : T = RelativeHomotopyDeltaComparison.boundarySliceToSource e ≫ G)
    (H₁ : RelativeHomotopyBoundary.pointSlice X y ⟶ Y) (H₂ : Y ⟶ D)
    (u : Edge (T.app (op ⦋0⦌) (overcategoryVertex P₁.evaluation))
      (H₂.app (op ⦋0⦌) (H₁.app (op ⦋0⦌) (cotensorEvaluation a ha r))))
    (v v' : Edge (T.app (op ⦋0⦌) (overcategoryVertex P.evaluation))
      (H₂.app (op ⦋0⦌) (H₁.app (op ⦋0⦌) (overcategoryVertex τ.evaluation))))
    (hu : IsIso (homMk u)) (hv : IsIso (homMk v)) (he : homMk v = homMk v')
    (hn : ∀ (l : HomotopyCategory.mk (cotensorEvaluation a ha r) ⟶
        HomotopyCategory.mk (overcategoryVertex τ.evaluation)),
  let P₁_cone := evaluatedProductToSliceProdCone P₁
  let P_cone := evaluatedProductToSliceProdCone P
  let eP₁ : HomotopyCategory.mk (overcategoryVertex P₁.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P₁_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P₁).symm)
  let eP : HomotopyCategory.mk (overcategoryVertex P.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P).symm)
  (mapHomotopyCategory T).map
    (eP₁.hom ≫ sliceProdMap P₁_cone P_cone l ≫ eP.inv) ≫ homMk v' =
    homMk u ≫ (mapHomotopyCategory (H₁ ≫ H₂)).map l) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
    let s := inv (homMk v) ≫ (projectedIso proj G hp sIso).hom
    let M := mapHomotopyCategory (H₁ ≫ H₂)
    let N := mapHomotopyCategory G
    ∃ I : N.obj (HomotopyCategory.mk (J.eval (pv r) (arrowShapeProj_zero_app _ _))) ≅
        M.obj (HomotopyCategory.mk (cotensorEvaluation a ha r)),
      ∀ (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r),
        N.map (pullLeg r J B k hk) = I.hom ≫ M.map (sphereLeg τ ha k hk) ≫ s := by
  refine familyFixed n B τ P r ha hl J P₁ G T hp (H₁ ≫ H₂) (asIso (homMk u)) (asIso (homMk v)) ?_
  intro l
  have w := hn l
  erw [← he] at w
  exact w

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

namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
theorem sourceFixed
    {C : SSet.{u + 1}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    {Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion}
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hX : IsInfinityTopos.{u,u+1} C) (n : ℕ)
    (B : ArrowConeBundle (triangleEdgeInSlice σ))
    (τ : SphereTruncation (overcategoryVertex g) (n+1)) (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) n}
    (W : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hW : IsCartesianSourceComparison σ τ P F Hc W)
    {R : SSet.{u+1}} (r : R _⦋0⦌)
    {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ RelativeHomotopyBoundary.pointSlice C z}
    (ha : simplicialJoinInr _ _ ≫ a = SSet.const (overcategoryVertex g)) (hl : IsLimitDiagram a)
    (J : EdgeLimitCone (triangleEdgeInSlice σ) (arrowShapeProj (pc r))) :
    let U := typedSlicePullback f F
    let e := triangleEdgeInSlice σ
    let G := sphereSliceProjection h
    let hp := triangleProjection σ
    letI := W.comparison_isIso
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
    let s := inv (homMk W.comparison) ≫ (projectedIso proj G hp sIso).hom
    let M := mapHomotopyCategory (sphereSliceProjection g ≫ U)
    let N := mapHomotopyCategory G
    ∃ I : N.obj (HomotopyCategory.mk (J.eval (pv r) (arrowShapeProj_zero_app _ _))) ≅
        M.obj (HomotopyCategory.mk (cotensorEvaluation a ha r)),
      ∀ (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r),
        N.map (pullLeg r J B k hk) = I.hom ≫ M.map (sphereLeg τ ha k hk) ≫ s := by
  intro U e G hp proj P_cone sIso s M N
  let _ := W.comparison_isIso
  obtain ⟨T₂,hT₂⟩ := hW
  have hPres : IsIndPresentableQuasicategory.{u, u + 1} C :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} C).1
      hX.isPresentableQuasicategory_anyUniverse
  have hPresZg := isPresentable_pointSlice (isPresentable_pointSlice hPres z) (overcategoryVertex g)
  obtain ⟨P₁⟩ := exists_evaluatedProduct hPresZg (cotensorEvaluation a ha r) (overcategoryVertex e)
  obtain ⟨T₁⟩ := exists_originalProductCartesianSourceClass_of_vertex
    hX.connectivityAmbient.isCartesianFibration σ P₁ F Hc hHc
  let _ := T₁.isIso
  exact edgeFamily n B τ P r ha hl J P₁ G (triangleBoundaryProjection σ) hp
    (sphereSliceProjection g) U T₁.edge W.comparison T₂.edge T₁.isIso W.comparison_isIso hT₂
    (fun l => cartesianNatural hX.connectivityAmbient.isCartesianFibration σ hHc P₁ P l T₁ T₂)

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

namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
theorem changeSource {D : Type*} [Category D] [CartesianMonoidalCategory D]
    {A B X Y Z T : D} [GrpObj T] (I : A ≅ B)
    (l r m : B ⟶ X) (s : X ⟶ Y) (δ : Y ⟶ Z) (q : Z ⟶ T)
    {l' r' m' : A ⟶ Y}
    (hl : l' = I.hom ≫ l ≫ s) (hr : r' = I.hom ≫ r ≫ s) (hm : m' = I.hom ≫ m ≫ s) :
    (lift ((l ≫ s) ≫ δ ≫ q) ((r ≫ s) ≫ δ ≫ q) ≫ μ[T] = (m ≫ s) ≫ δ ≫ q) ↔
      (lift (l' ≫ δ ≫ q) (r' ≫ δ ≫ q) ≫ μ[T] = m' ≫ δ ≫ q) := by
  rw [← cancel_epi I.hom, ← Category.assoc I.hom (lift _ _), comp_lift, hl, hr, hm]
  simp only [Category.assoc]
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem rawCriterion {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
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
    {Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion}
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hW : IsCartesianSourceComparison σ τ P F Hc W)
    (hX : IsInfinityTopos.{u,u+1} C)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory] :
    let n := m₀+2
    let U := typedSlicePullback f F
    let e := triangleEdgeInSlice σ
    let J : EdgeLimitCone e (fibJoinProj n) := sphereAmbient e υ
    let G := sphereSliceProjection h
    let hp := triangleProjection σ
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        let tIso := eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
          edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)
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
            (_ : simplicialJoinInr _ _ ≫ a = SSet.const (overcategoryVertex g)) (_ : IsLimitDiagram a)
            (Q : EdgeLimitCone e (arrowShapeProj (pc p))),
            let L := fun k hk => (mapHomotopyCategory G).map (pullLeg p Q B (n := n) k hk) ≫ δ ≫ q
            (IsMonHom (homMk W.boundary ≫ I.hom) ↔
              lift (L (i₁ ≫ j) d.inl_app) (L (i₂ ≫ j) d.inr_app) ≫ μ[HomotopyCategory.mk w] =
                L c d.comul_app) := by
  obtain ⟨hv,H⟩ := pairedCriterion σ m₀ υ B k he hk τ P F hF W hX
  refine ⟨hv, ?_⟩
  intro tIso δ q v w GS GT A T hA hT
  obtain ⟨legs,source⟩ := H A T hA hT
  refine ⟨legs, ?_⟩
  intro V R _ p i₁ i₂ j c d a ha hl Q
  obtain ⟨I,hi⟩ := sourceFixed σ hHc hX (m₀+2) B τ P W hW p ha hl Q
  exact (source d ha hl).trans (changeSource I _ _ _ _ δ q
    (hi _ d.inl_app) (hi _ d.inr_app) (hi _ d.comul_app))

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

namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem thirdRestriction {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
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
    {Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion}
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hW : IsCartesianSourceComparison σ τ P F Hc W)
    (hX : IsInfinityTopos.{u,u+1} C)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory] :
    let n := m₀+2
    let U := typedSlicePullback f F
    let e := triangleEdgeInSlice σ
    let J : EdgeLimitCone e (fibJoinProj n) := sphereAmbient e υ
    let G := sphereSliceProjection h
    let hp := triangleProjection σ
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        let tIso := eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
          edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)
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
          ∀ {V R : SSet.{u+1}} [R.KanComplex] {p : R _⦋0⦌}
            {i₁ i₂ : Equator (n+1) ⟶ V} {j : V ⟶ R} {c : Equator (n+1) ⟶ R}
            (d : IsSphereComultiplication i₁ i₂ j p c)
            {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ RelativeHomotopyBoundary.pointSlice C z}
            (_ : simplicialJoinInr _ _ ≫ a = SSet.const (overcategoryVertex g)) (_ : IsLimitDiagram a)
            (Q : EdgeLimitCone e (arrowShapeProj (pc p)))
            {V' R' : SSet.{u+1}} [R'.KanComplex] {p' : R' _⦋0⦌}
            {u₁ u₂ : Equator n ⟶ V'} {j' : V' ⟶ R'} {c' : Equator n ⟶ R'}
            (d' : IsSphereComultiplication u₁ u₂ j' p' c')
            {a' : simplicialJoin (Δ[0] : SSet.{u+1}) R' ⟶ RelativeHomotopyBoundary.pointSlice
              (RelativeHomotopyBoundary.pointSlice C z) (overcategoryVertex g)}
            (_ : simplicialJoinInr _ _ ≫ a' = SSet.const (overcategoryVertex e)) (_ : IsLimitDiagram a')
            (Q' : EdgeLimitCone e (arrowShapeProj (stdSimplex.isTerminalObj₀.from R'))),
            let L := fun k hk => pullLeg p Q B (n := n) k hk ≫ B.rawδ n
            let M := mapHomotopyCategory G
            ∃ z₀ : HomotopyCategory.mk (Q.eval (pv p) (arrowShapeProj_zero_app _ _)) ⟶
                HomotopyCategory.mk (Q'.eval (RelativeHomotopySequence.av p') (arrowShapeProj_zero_app _ _)),
              z₀ ≫ relLeg B n Q' p' (u₁ ≫ j') d'.inl_app = L (i₁ ≫ j) d.inl_app ∧
              z₀ ≫ relLeg B n Q' p' (u₂ ≫ j') d'.inr_app = L (i₂ ≫ j) d.inr_app ∧
              (IsMonHom (homMk W.boundary ≫ I.hom) ↔
                M.map (z₀ ≫ relLeg B n Q' p' c' d'.comul_app) ≫ q = M.map (L c d.comul_app) ≫ q) := by
  obtain ⟨hv,H⟩ := rawCriterion σ m₀ υ B k he hk τ P F hF W hHc hW hX
  refine ⟨hv, ?_⟩
  intro tIso q v w GS GT A T hA hT V R _ p i₁ i₂ j c d a ha hl Q
    V' R' _ p' u₁ u₂ j' c' d' a' ha' hl' Q' L M
  have legs : HasTriangleLegs (G₀ := T) υ (triangleBoundaryProjection σ) :=
    projectedLegs (G₀ := T) (isInfinityTopos_simplicialOvercategory
      (isInfinityTopos_simplicialOvercategory hX z) (overcategoryVertex g)) υ _ (targetProducts hX σ) hT
  have hG := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences
    (sphereSliceProjection h)).2 (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ sphereSliceProjection_trivialKanFibrations h))
  let : (mapHomotopyCategory (sphereSliceProjection h)).IsEquivalence := hG.isEquivalence_mapHomotopyCategory
  obtain ⟨z₀,h₁,h₂,h₃⟩ := relativeProduct B Q' p' υ ha' hl' (sphereSliceProjection h)
    (triangleBoundaryProjection σ) legs (boundarySliceToSource (triangleEdgeInSlice σ))
    (nativeBaseIso_source (triangleEdgeInSlice σ)) (triangleProjection σ) hv d'
    (L (i₁ ≫ j) d.inl_app) (L (i₂ ≫ j) d.inr_app)
  refine ⟨z₀,h₁,h₂,?_⟩
  have hraw := (H A T hA hT).2 d ha hl Q
  rw [← h₃]
  simpa only [L,Functor.map_comp,Category.assoc] using hraw

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end
