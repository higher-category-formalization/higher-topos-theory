module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.ConnectingBand
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.ConnectingCoefficient
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.CoefficientRealization
import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SpherePullbackTests
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.ConnectingSquare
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
set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
def pairedBand {C : SSet.{u+1}} [C.Quasicategory] (hX : IsInfinityTopos.{u,u+1} C)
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
    (T : GrpObj (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)))
    [CartesianMonoidalCategory C.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory C)]
    [BraidedCategory (discreteObjectsCategory C)]
    [(discreteObjectsInclusion C).Monoidal]
    (A₀ : CommGrp (discreteObjectsCategory C))
    (he : (arrowVertexEdge (abelianEMObject hX (m₀+3) A₀).val).edge = f.edge)
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f F)).edge))
    (h : endpointLaws hX hx σ m₀ τ υ F hF A T)
    (J : HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object))
    (_hJ : letI := A
          letI := T
          IsMonHom J.inv)
    {z : C _⦋0⦌} (hz : IsFinal C z) (_hg : IsGerbe (m₀+2) (overcategoryVertex f))
    (Q₀ : BandedRelativeGerbe hX hz m₀ A₀ y (overcategoryVertex f) → Prop) : Prop :=
  let U := typedSlicePullback f F
  let s := sourceSphere hx g τ
  let t := triangleTargetSphere σ υ
  let P := (typedSquarePullback hX.connectivityAmbient.isCartesianFibration f F hF).choose
  have hP : P.functor = U := (typedSquarePullback hX.connectivityAmbient.isCartesianFibration f F hF).choose_spec.1
  let proj := simplicialOvercategoryProjection (pointClass x)
  have heq := categorical_of_trivial ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection x).mp hx)
  have _hcat : (mapHomotopyCategory proj).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences proj).2 heq).isEquivalence_mapHomotopyCategory
  let _mon : (mapHomotopyCategory proj).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have hU := preservesFiniteProducts_mapHomotopyCategory_typedSlicePullback hX f F hF
  have k : (sphereSliceProjection f).app (op ⦋0⦌) t.object =
      (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object :=
    congrArg (fun q => q.app (op ⦋0⦌) υ.object) (triangleBoundaryProjection_eq_sphereProjection σ).symm
  let Q := sphereSliceProjection f
  let π := mapHomotopyCategory proj
  let j := (sourceChart (f := f) hX P hx (m₀+1) A₀ he s U hP hU hL A h.1).choose_spec.choose
  let R := simplicialOvercategoryProjection (pointClass (overcategoryVertex f)) ≫
    simplicialOvercategoryProjection (pointClass y)
  let hR : Q ≫ proj = R := pointSliceMapTo_projection _ (pointProjection_vertex f)
  ∃ (B : BandedRelativeGerbe hX hz m₀ A₀ y (overcategoryVertex f)), Q₀ B ∧
    ∃ (e : Edge (R.app (op ⦋0⦌) t.object) (HomotopyCategory.objEquiv A₀.X).val),
    B.q = t.cone ∧ B.t_g = t.object ∧ B.τ.edge = t.unit.edge ∧ B.pA.edge = e.edge ∧
    let expected := eqToHom (congrArg (fun q : RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice C y) (overcategoryVertex f) ⟶ C =>
      (mapHomotopyCategory q).obj (HomotopyCategory.mk t.object)) hR.symm) ≫
      π.map (eqToHom (congrArg HomotopyCategory.mk k)) ≫
        π.map J.inv ≫ j.inv ≫ eqToHom (congrArg (discreteObjectsInclusion C).obj
          (HomotopyCategory.objEquiv.symm_apply_apply A₀.X).symm)
    homMk e = expected ∧
    ∀ a : HomotopyCategory.mk (HomotopyCategory.objEquiv A₀.X).val ⟶
        HomotopyCategory.mk (HomotopyCategory.objEquiv A₀.X).val,
      homMk e ≫ a = expected ↔ a = 𝟙 _
end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
open AbelianSheafCohomology
variable {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]

variable [CartesianMonoidalCategory X.HomotopyCategory] [(discreteObjectsInclusion X).Monoidal]
variable {x y : X _⦋0⦌} {f : Edge x y}
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [(mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).Monoidal]
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (hx : IsFinal X x) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (he : (arrowVertexEdge (abelianEMObject hX (m+3) A).val).edge = f.edge)
    (s : SphereTruncation y (m+3))
    (U : RelativeHomotopyBoundary.pointSlice X y ⟶ RelativeHomotopyBoundary.pointSlice X x)
    (hP : P.functor = U)
    (hU : PreservesFiniteProducts (mapHomotopyCategory U))
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm (s.unit.map U).edge))
    (T : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object)))
    (ht : letI := projectedGroup hX s U hU
          letI := T
          IsMonHom (homMk (s.unit.map U)))

open GerbeObstructionConstruction
open LowDegreeNonabelianCohomologyDim (IsGerbe)
open RelativeHomotopyActionReconciliation
include hX P hx m A he s U hP hU hL T ht in
set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
theorem pairedConnecting {w : (RelativeHomotopyBoundary.pointSlice X x) _⦋0⦌}
    [G : GrpObj (HomotopyCategory.mk w)]
    (J : HomotopyCategory.mk (U.app (op ⦋0⦌) s.object) ≅ HomotopyCategory.mk w)
    (hJ : letI := T
          IsMonHom J.inv)
    (t : SphereTruncation (overcategoryVertex f) (m+2))
    (k : (sphereSliceProjection f).app (op ⦋0⦌) t.object = w)
    {z : X _⦋0⦌} (hz : IsFinal X z) (hg : IsGerbe (m+2) (overcategoryVertex f))
    (Q₀ : BandedRelativeGerbe hX hz m A y (overcategoryVertex f) → Prop) (hq : ∀ b, Q₀ b) :
    let Q := sphereSliceProjection f
    let π := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))
    letI := projectedGroup (isInfinityTopos_simplicialOvercategory hX y) t Q
      (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
    IsMonHom (homMk (t.unit.map Q) ≫ eqToHom (congrArg HomotopyCategory.mk k)) →
    let j := (sourceChart hX P hx (m+1) A he s U hP hU hL T ht).choose_spec.choose
    let R := simplicialOvercategoryProjection (pointClass (overcategoryVertex f)) ≫
      simplicialOvercategoryProjection (pointClass y)
    let hR : Q ≫ simplicialOvercategoryProjection (pointClass x) = R :=
      pointSliceMapTo_projection _ (pointProjection_vertex f)
    ∃ (B : BandedRelativeGerbe hX hz m A y (overcategoryVertex f)), Q₀ B ∧
      ∃ (e : Edge (R.app (op ⦋0⦌) t.object) (HomotopyCategory.objEquiv A.X).val),
      B.q = t.cone ∧ B.t_g = t.object ∧ B.τ.edge = t.unit.edge ∧ B.pA.edge = e.edge ∧
      let expected := eqToHom (congrArg (fun q : RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X y) (overcategoryVertex f) ⟶ X =>
        (mapHomotopyCategory q).obj (HomotopyCategory.mk t.object)) hR.symm) ≫
        π.map (eqToHom (congrArg HomotopyCategory.mk k)) ≫
          π.map J.inv ≫ j.inv ≫ eqToHom (congrArg (discreteObjectsInclusion X).obj
            (HomotopyCategory.objEquiv.symm_apply_apply A.X).symm)
      homMk e = expected ∧
      ∀ a : HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val ⟶
          HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val,
        homMk e ≫ a = expected ↔ a = 𝟙 _ := by
  intro Q π hu j R hR
  have hband := bandFromConnecting (f := f) (w := w) hX P hx m A he s U hP hU hL T ht
    (G := G) J hJ t k hz hg hu
  exact hband.elim fun B hB => ⟨B, hq B, hB.elim fun e hE =>
    ⟨e, hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2,
      rigidComposite π (congrArg (fun q : RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X y) (overcategoryVertex f) ⟶ X =>
        (mapHomotopyCategory q).obj (HomotopyCategory.mk t.object)) hR.symm)
        (congrArg HomotopyCategory.mk k) J j (congrArg (discreteObjectsInclusion X).obj
          (HomotopyCategory.objEquiv.symm_apply_apply A.X).symm) (homMk e) hE.2.2.2.2⟩⟩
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
set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
theorem pairExactBand {C : SSet.{u+1}} [C.Quasicategory] (hX : IsInfinityTopos.{u,u+1} C)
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
    (T : GrpObj (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)))
    [CartesianMonoidalCategory C.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory C)]
    [BraidedCategory (discreteObjectsCategory C)]
    [(discreteObjectsInclusion C).Monoidal]
    (A₀ : CommGrp (discreteObjectsCategory C))
    (he : (arrowVertexEdge (abelianEMObject hX (m₀+3) A₀).val).edge = f.edge)
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f F)).edge))
    (h : endpointLaws hX hx σ m₀ τ υ F hF A T)
    (J : HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object))
    (hJ : letI := A
          letI := T
          IsMonHom J.inv)
    {z : C _⦋0⦌} (hz : IsFinal C z) (hg : IsGerbe (m₀+2) (overcategoryVertex f))
    (Q₀ : BandedRelativeGerbe hX hz m₀ A₀ y (overcategoryVertex f) → Prop) (hq : ∀ b, Q₀ b) :
    pairedBand hX hx σ m₀ τ υ F hF A T A₀ he hL h J hJ hz hg Q₀ := by
  unfold pairedBand
  intro U s t P hP proj heq hcat mon hU k Q π j R hR
  exact pairedConnecting (f := f) (w := (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)
    hX P hx m₀ A₀ he s U hP hU hL A h.1 (G := T) J hJ t k hz hg Q₀ hq h.2
end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end
