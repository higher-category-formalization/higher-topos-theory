module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassificationWithBand
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.BandComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.ConnectingCoefficient
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.ConnectingBand
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.CoefficientRealization
import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SpherePullbackTests
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.AbelianSheafCohomology
import HigherToposTheory.Foundations.NaturalMonoidStructures
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.RelativeHomotopyOriginalBoundary
import HigherToposTheory.Chapter6.RelativeHomotopyTruncation
import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
import HigherToposTheory.Chapter6.SlicePullbackSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.BoundaryMultiplication
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PinchMaps
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.DetectSphereCone
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereTestCover
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.TriangleFamily
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedSphereTarget
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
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
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
def pinnedClassificationData {C : SSet.{u + 1}} [C.Quasicategory] (hX : IsInfinityTopos.{u,u+1} C)
    [CartesianMonoidalCategory (discreteObjectsCategory C)]
    [BraidedCategory (discreteObjectsCategory C)]
    [CartesianMonoidalCategory C.HomotopyCategory]
    {z : C _⦋0⦌} (hz : IsFinal C z) (m₀ : ℕ) (A₀ : CommGrp (discreteObjectsCategory C))
    (Q : RelativeBandFunctor.EMBand hX hz m₀ A₀ → Prop) : Prop :=
    letI : PreservesFiniteProducts (discreteObjectsInclusion C) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion C).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let p := (abelianEMObject hX (m₀+3) A₀).val
    let x := (arrowEndpoint C 0).app (op ⦋0⦌) p
    let y := (arrowEndpoint C 1).app (op ⦋0⦌) p
    let f : Edge x y := ArrowHomotopyComparison.evaluatedEdge p
    have := (isInfinityTopos_simplicialOvercategory hX x).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory :=
      .ofHasFiniteProducts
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
    let hx : IsFinal C x :=
      (isEilenbergMacLaneObject_iff.1 (isEilenbergMacLaneObject_abelianEMObject hX (m₀+3) A₀)).1
    ∃ (A : GrpObj (HomotopyCategory.mk v)) (T : GrpObj (HomotopyCategory.mk w)),
      letI := A
      letI := T

      ∃ (h : endpointLaws hX hx σ m₀ τ υ F hF A T)
        (J : HomotopyCategory.mk v ≅ HomotopyCategory.mk w)
        (hI : IsMonHom J.inv),
        J.hom = homMk W.boundary ≫ I.hom ∧ IsMonHom J.hom ∧
        let he' := (arrowVertexEdge_edge_eq p).trans (ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p).symm
        let hg := emGerbe hX m₀ p (isEilenbergMacLaneObject_abelianEMObject hX (m₀+3) A₀)
        pairedBand hX hx σ m₀ τ υ F hF A T A₀ he' W.originalSphereUnit_isLocalization h J hI hz hg
          Q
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
open HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pinnedClassificationAux {C : SSet.{u + 1}} [hC : C.Quasicategory]
    (hX : IsInfinityTopos.{u,u+1} C)
    [hDiscCart : CartesianMonoidalCategory (discreteObjectsCategory C)]
    [hDiscBraid : BraidedCategory (discreteObjectsCategory C)]
    [hCCart : CartesianMonoidalCategory C.HomotopyCategory]
    [hDiscMon : (discreteObjectsInclusion C).Monoidal]
    {z : C _⦋0⦌} (hz : IsFinal C z) (m₀ : ℕ) (A₀ : CommGrp (discreteObjectsCategory C))
    {x y : C _⦋0⦌} (f : Edge x y) (hx : IsFinal C x)
    [hSliceCart : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory]
    (he' : (arrowVertexEdge (abelianEMObject hX (m₀+3) A₀).val).edge = f.edge)
    (hg : IsGerbe (m₀+2) (overcategoryVertex f))
    (Q₀ : BandedRelativeGerbe hX hz m₀ A₀ y (overcategoryVertex f) → Prop)
    (hq : ∀ b, Q₀ b) :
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
    ∃ (A : GrpObj (HomotopyCategory.mk v)) (T : GrpObj (HomotopyCategory.mk w)),
      letI := A
      letI := T
      ∃ (h : endpointLaws hX hx σ m₀ τ υ F hF A T)
        (J : HomotopyCategory.mk v ≅ HomotopyCategory.mk w)
        (hI : IsMonHom J.inv),
        J.hom = homMk W.boundary ≫ I.hom ∧ IsMonHom J.hom ∧
        pairedBand hX hx σ m₀ τ υ F hF A T A₀ he' W.originalSphereUnit_isLocalization h J hI hz hg Q₀ := by
  intro n
  obtain ⟨g, σ, τ, P, υ, F, hF, W, B, k, he, hcart, hk, A, T, hA, hT, hi, hm⟩ :=
    @pinnedCoefficient C hC hX x y f hx m₀ hSliceCart
  have HH : endpointLaws hX hx σ m₀ τ υ F hF A T :=
    @bothUnits C hC hX x y hx f g σ m₀ τ υ F hF hSliceCart A T hA hT
  let d := homMk W.boundary ≫ (projectTransfer (triangleEdgeInSlice σ) n υ B k he (triangleBoundaryProjection σ) (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose.hom
  let J := @asIso _ _ _ _ d hi
  have hI : letI := A; letI := T; IsMonHom J.inv :=
    @isMonHom_inv_of_isIso _ _ hSliceCart.toMonoidalCategory _ _ A.toMonObj T.toMonObj d hi hm
  refine ⟨g, σ, τ, P, υ, F, hF, W, B, k, he, hcart, hk, A, T, HH, J, hI, rfl, hm, ?_⟩
  exact @pairExactBand C hC hX x y hx f g σ m₀ τ υ F hF hSliceCart A T
    hCCart hDiscCart hDiscBraid hDiscMon A₀ he' W.originalSphereUnit_isLocalization
    HH J hI z hz hg Q₀ hq

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem pinnedClassification {C : SSet.{u + 1}} [hC : C.Quasicategory]
    (hX : IsInfinityTopos.{u,u+1} C)
    [hDiscCart : CartesianMonoidalCategory (discreteObjectsCategory C)]
    [hDiscBraid : BraidedCategory (discreteObjectsCategory C)]
    [hCCart : CartesianMonoidalCategory C.HomotopyCategory]
    {z : C _⦋0⦌} (hz : IsFinal C z) (m₀ : ℕ) (A₀ : CommGrp (discreteObjectsCategory C)) :
    pinnedClassificationData hX hz m₀ A₀ (RelativeBandFunctor.markedResult hX hz m₀ A₀) := by
  unfold pinnedClassificationData
  intro p x y f hp n
  let hSliceCart : CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory :=
    @CartesianMonoidalCategory.ofHasFiniteProducts _ _ hp
  let _ : PreservesFiniteProducts (discreteObjectsInclusion C) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let hDiscMon : (discreteObjectsInclusion C).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  exact @pinnedClassificationAux C hC hX hDiscCart hDiscBraid hCCart hDiscMon z hz m₀ A₀ x y f
    (isEilenbergMacLaneObject_iff.1 (isEilenbergMacLaneObject_abelianEMObject hX (m₀+3) A₀)).1
    hSliceCart
    ((arrowVertexEdge_edge_eq p).trans (ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p).symm)
    (emGerbe hX m₀ p (isEilenbergMacLaneObject_abelianEMObject hX (m₀+3) A₀))
    (RelativeBandFunctor.markedResult hX hz m₀ A₀)
    (RelativeBandFunctor.directMarkedResult hX hz m₀ A₀)
end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end
