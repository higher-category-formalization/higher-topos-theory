module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.BoundaryMultiplication
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PinchMaps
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

theorem pinnedCoefficient {C : SSet.{u + 1}} [C.Quasicategory] (hX : IsInfinityTopos.{u,u+1} C)
    {x y : C _⦋0⦌} (f : Edge x y) (hx : IsFinal C x) (m₀ : ℕ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory] :
    let n := m₀+2
    ∃ (g : Edge y x) (σ : Edge.CompStruct f g (Edge.id x))
      (τ : SphereTruncation (overcategoryVertex g) (n+1))
      (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) n)
      (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
      (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
      (W : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
      (B : ArrowConeBundle (triangleEdgeInSlice σ))
      (k : targetOver (triangleEdgeInSlice σ) n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (he : categoricalEquivalences k.left),
      IsCartesianSourceComparison σ τ P F (Exists.choose hF) W ∧
      nativeTargetIncl (triangleEdgeInSlice σ) n ≫ k = evaluatedSphereToRepresentable (triangleEdgeInSlice σ) n υ ∧
    let U := typedSlicePullback f F
    let e := triangleEdgeInSlice σ
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
    let v := U.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)
    let w := (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object
    let _GS : GrpObj (HomotopyCategory.mk ((U).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
      projectedGroup (isInfinityTopos_simplicialOvercategory hX x) τ
        (sphereSliceProjection g ≫ U)
        (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF)
    let _GT := projectedGroup (isInfinityTopos_simplicialOvercategory
      (isInfinityTopos_simplicialOvercategory hX x) (overcategoryVertex g)) υ
      (triangleBoundaryProjection σ) (targetProducts hX σ)
    ∃ (A : GrpObj (HomotopyCategory.mk v)) (T : GrpObj (HomotopyCategory.mk w)),
      letI := A
      letI := T
      IsMonHom (homMk (originalSphereUnit τ U)) ∧
      IsMonHom (homMk (υ.unit.map (triangleBoundaryProjection σ))) ∧
      IsIso (homMk W.boundary ≫ I.hom) ∧
      IsMonHom (homMk W.boundary ≫ I.hom) := by
  intro n
  have hPres : IsIndPresentableQuasicategory.{u, u + 1} C :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} C).1
      hX.isPresentableQuasicategory_anyUniverse
  obtain ⟨g⟩ := exists_edge_to_isFinal hx y
  obtain ⟨T⟩ := (SimplicialMap.isHFinal_of_isFinal hx).isTerminal_homotopyCategory
  obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (T.hom_ext (homMk f ≫ homMk g) (homMk (Edge.id x)))
  obtain ⟨τ⟩ := exists_relativeSphereTruncation hPres g (n + 1)
  have hs := isPresentable_pointSlice hPres x
  obtain ⟨P⟩ := exists_evaluatedProduct (isPresentable_pointSlice hs (overcategoryVertex g))
    (overcategoryVertex τ.evaluation) (overcategoryVertex (triangleEdgeInSlice σ))
  obtain ⟨υ⟩ := exists_relativeSphereTruncation hs (triangleEdgeInSlice σ) n
  obtain ⟨F, hF⟩ := exists_slicePullbackFunctor hX.connectivityAmbient.isCartesianFibration
    (SSet.yonedaEquiv.symm f.edge)

  let H := Exists.choose hF
  have hH := Exists.choose_spec hF
  obtain ⟨W,hW⟩ := exists_originalTriangleBoundary_isCartesianSourceComparison hX σ n τ P υ F H hH
  have hD := isInfinityTopos_simplicialOvercategory hX x
  obtain ⟨B⟩ := ArrowConeBundle.nonempty_of_finiteLimits hD.connectivityAmbient.exists_isLimitDiagram (triangleEdgeInSlice σ)
  obtain ⟨k,hk,he⟩ := exists_nativeTargetComparison_preservingEvaluation (triangleEdgeInSlice σ) n υ
  obtain ⟨A,T,hA,hT,hM⟩ := boundaryWithGroups σ m₀ υ B k he hk τ P F hF W hH hW hX
  refine ⟨g,σ,τ,P,υ,F,hF,W,B,k,he,hW,hk,A,T,hA,hT,?_,hM⟩
  let _ : IsIso (homMk W.discEdge) := (isIso_homMk_iff_nonempty_invStruct _).2 (W.splitInverse hPres)
  have hIso := (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice C x)).ι).map_isIso (homMk W.discEdge)
  rw [mapHomotopyCategory_map_homMk, Edge.ext W.discEdge_map] at hIso
  infer_instance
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
private theorem isMonHom_inv_of_isIso {C : Type*} [Category* C] [MonoidalCategory C]
    {a b : C} [MonObj a] [MonObj b] (f : a ⟶ b) [IsIso f] [hf : IsMonHom f] :
    IsMonHom (inv f) where
  one_hom := by
    apply (cancel_mono f).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hf.one_hom]
  mul_hom := by
    apply (cancel_mono f).1
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, hf.mul_hom,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, IsIso.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]

open HigherToposTheory.AbelianSheafCohomology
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
open HigherToposTheory.AbelianSheafCohomology
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
theorem bothUnits {C : SSet.{u+1}} [C.Quasicategory] (hX : IsInfinityTopos.{u,u+1} C)
    {x y : C _⦋0⦌} (hx : IsFinal C x) {f : Edge x y} {g : Edge y x}
    (σ : Edge.CompStruct f g (Edge.id x)) (m₀ : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (m₀+3))
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) (m₀+2))
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory] :
    let U := typedSlicePullback f F
    let v := U.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)
    let w := (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object
    let _GS₀ : GrpObj (HomotopyCategory.mk ((U).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
      projectedGroup (isInfinityTopos_simplicialOvercategory hX x) τ
        (sphereSliceProjection g ≫ U)
        (preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF)
    let _GT₀ := projectedGroup (isInfinityTopos_simplicialOvercategory
      (isInfinityTopos_simplicialOvercategory hX x) (overcategoryVertex g)) υ
      (triangleBoundaryProjection σ) (targetProducts hX σ)
    ∀ (A : GrpObj (HomotopyCategory.mk v)) (T : GrpObj (HomotopyCategory.mk w)),
      letI := A
      letI := T
      IsMonHom (homMk (originalSphereUnit τ U)) →
      IsMonHom (homMk (υ.unit.map (triangleBoundaryProjection σ))) →

      let s := sourceSphere hx g τ
      let t := triangleTargetSphere σ υ
      let _GS := projectedGroup hX s U (preservesFiniteProducts_mapHomotopyCategory_typedSlicePullback hX f F hF)
      let _GT := projectedGroup (isInfinityTopos_simplicialOvercategory hX y) t (sphereSliceProjection f)
        (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
      letI : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object)) := A
      IsMonHom (homMk (s.unit.map U)) ∧
      IsMonHom (homMk (t.unit.map (sphereSliceProjection f)) ≫ eqToHom (congrArg HomotopyCategory.mk
        (show (sphereSliceProjection f).app (op ⦋0⦌) t.object = w from
          congrArg (fun p => p.app (op ⦋0⦌) υ.object) (triangleBoundaryProjection_eq_sphereProjection σ).symm)))  := by
  intro U v w gs gt A T hA hT s t gs' gt'
  constructor
  · exact sourceUnit hX hx g τ F hF (f := f) (A := A) hA
  · exact targetUnit hX σ υ (T := T) hT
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
open HigherToposTheory.AbelianSheafCohomology
set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
def endpointLaws {C : SSet.{u+1}} [C.Quasicategory] (hX : IsInfinityTopos.{u,u+1} C)
    {x y : C _⦋0⦌} (hx : IsFinal C x) {f : Edge x y} {g : Edge y x}
    (σ : Edge.CompStruct f g (Edge.id x)) (m₀ : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (m₀+3))
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) (m₀+2))
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory]
    (A : GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))))
    (T : GrpObj (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object))) : Prop :=
      let U := typedSlicePullback f F
      let w := (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object
      letI := T
      let s := sourceSphere hx g τ
      let t := triangleTargetSphere σ υ
      let _GS := projectedGroup hX s U (preservesFiniteProducts_mapHomotopyCategory_typedSlicePullback hX f F hF)
      let _GT := projectedGroup (isInfinityTopos_simplicialOvercategory hX y) t (sphereSliceProjection f)
        (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
      letI : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object)) := A
      IsMonHom (homMk (s.unit.map U)) ∧
      IsMonHom (homMk (t.unit.map (sphereSliceProjection f)) ≫ eqToHom (congrArg HomotopyCategory.mk
        (show (sphereSliceProjection f).app (op ⦋0⦌) t.object = w from
          congrArg (fun p => p.app (op ⦋0⦌) υ.object) (triangleBoundaryProjection_eq_sphereProjection σ).symm)))

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end
