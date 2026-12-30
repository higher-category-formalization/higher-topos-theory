module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.DetectSphereCone
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereTestCover
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.TriangleFamily
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedSphereTarget
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SpherePullbackTests
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.BoundaryTargetTransfer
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
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PinchMaps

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
theorem correctedMultiplication {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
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
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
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
        (_ : IsSphereComultiplication i₁ i₂ j p c)
        {a : simplicialJoin (Δ[0] : SSet.{u+1}) R ⟶ RelativeHomotopyBoundary.pointSlice C z}
        (_ : simplicialJoinInr _ _ ≫ a = SSet.const (overcategoryVertex g)) (_ : IsLimitDiagram a)
        (_ : EdgeLimitCone e (arrowShapeProj (pc p)))
        {V' R' : SSet.{u+1}} [R'.KanComplex] {p' : R' _⦋0⦌}
        {u₁ u₂ : Equator n ⟶ V'} {j' : V' ⟶ R'} {c' : Equator n ⟶ R'}
        (_ : IsSphereComultiplication u₁ u₂ j' p' c')
        {a' : simplicialJoin (Δ[0] : SSet.{u+1}) R' ⟶ RelativeHomotopyBoundary.pointSlice
          (RelativeHomotopyBoundary.pointSlice C z) (overcategoryVertex g)}
        (_ : simplicialJoinInr _ _ ≫ a' = SSet.const (overcategoryVertex e)) (_ : IsLimitDiagram a')
        (_ : EdgeLimitCone e (arrowShapeProj (stdSimplex.isTerminalObj₀.from R'))),
        IsMonHom (homMk W.boundary ≫ I.hom) := by
  obtain ⟨_,H⟩ := thirdRestriction σ m₀ υ B k he hk τ P F hF W hHc hW hX
  intro n U e I v w GS GT A T hA hT V R _ p i₁ i₂ j c d a ha hl Q
    V' R' _ p' u₁ u₂ j' c' d' a' ha' hl' Q'
  obtain ⟨z₀,h₁,h₂,h₃⟩ := H A T hA hT d ha hl Q d' ha' hl' Q'
  have hEq := rawThirdLaw_of_topos (isInfinityTopos_simplicialOvercategory hX z)
    (triangleEdgeInSlice σ) B (m := m₀+1) d d' Q Q' z₀ h₁ h₂
  apply h₃.mpr
  congr 1
  exact congrArg (mapHomotopyCategory (sphereSliceProjection h)).map hEq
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
theorem boundaryWithGroups {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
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
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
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
    ∃ (A : GrpObj (HomotopyCategory.mk v)) (T : GrpObj (HomotopyCategory.mk w)),
      letI := A
      letI := T
      IsMonHom (homMk (originalSphereUnit τ U)) ∧
      IsMonHom (homMk (υ.unit.map (triangleBoundaryProjection σ))) ∧
      IsMonHom (homMk W.boundary ≫ I.hom) := by
  intro n U e I v w GS GT
  obtain ⟨A,T,hA,hT,-⟩ := actualTest hX F hF W
  refine ⟨A,T,hA,hT,?_⟩
  have hD := isInfinityTopos_simplicialOvercategory hX z
  have hD' := isInfinityTopos_simplicialOvercategory hD (overcategoryVertex g)
  obtain ⟨V,R,hR,p,i₁,i₂,j,c,d⟩ := hasPinch.{u} (m₀+2)
  obtain ⟨V',R',hR',p',u₁,u₂,j',c',d'⟩ := hasPinch.{u} (m₀+1)
  let := d.finite
  let := d'.finite
  obtain ⟨a,ha,hl⟩ := wedgeLimit hD d.anodyne (overcategoryVertex g)
  obtain ⟨a',ha',hl'⟩ := wedgeLimit hD' d'.anodyne (overcategoryVertex e)
  obtain ⟨Q⟩ := (pinchArrows hD e d).1
  obtain ⟨Q'⟩ := (pinchArrows hD e d').2
  exact correctedMultiplication σ m₀ υ B k he hk τ P F hF W hHc hW hX A T hA hT d ha hl Q d' ha' hl' Q'
end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end
