module

public import HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter6.PointedCotensorMaps
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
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
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianSquare
import HigherToposTheory.Foundations.NaturalMonoidStructures

/-!
# Multiplicativity of the Cartesian source comparison

The projections and multiplication of the sphere group give three instances
of the same naturality square. The product universal property then identifies
the comparison on multiplication for the chosen pullback cylinder.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

public section

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation

/-- Restrict a cylinder to an edge and use the square relation in its target. -/
private theorem homMk_interval_natural {K Q : SSet.{u}} [Q.Quasicategory]
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ Q) {x y : K _⦋0⦌} (m : Edge x y)
    {a b c d : Q _⦋0⦌}
    (left : Edge a c) (right : Edge b d) (top : Edge a b) (bot : Edge c d)
    (hl : SSet.yonedaEquiv.symm left.edge = IntervalCorrespondence.intervalEdge x ≫ H)
    (hr : SSet.yonedaEquiv.symm right.edge = IntervalCorrespondence.intervalEdge y ≫ H)
    (ht : SSet.yonedaEquiv.symm m.edge ≫ IntervalCorrespondence.intervalFace K 0 ≫ H =
      SSet.yonedaEquiv.symm top.edge)
    (hb : SSet.yonedaEquiv.symm m.edge ≫ IntervalCorrespondence.intervalFace K 1 ≫ H =
      SSet.yonedaEquiv.symm bot.edge) :
    homMk top ≫ homMk right = homMk left ≫ homMk bot := by
  let S := (SSet.yonedaEquiv.symm m.edge ▷ (Δ[1] : SSet.{u})) ≫ H
  have face (j : Fin 2) : IntervalCorrespondence.intervalFace (Δ[1] : SSet.{u}) j ≫ S =
      SSet.yonedaEquiv.symm m.edge ≫ IntervalCorrespondence.intervalFace K j ≫ H := by
    dsimp only [S]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  refine RelativeHomotopyBoundary.homMk_square_comm S top right left bot
    ((face 0).trans ht) ?_ ?_ ((face 1).trans hb)
  · rw [hr]
    dsimp only [S]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [leftCylinderEndpoint, Category.assoc, whiskerRight_fst, lift_fst_assoc,
        IntervalCorrespondence.intervalEdge, lift_fst]
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ← stdSimplex.δ_zero_eq_const,
        Category.assoc, m.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    · simp [leftCylinderEndpoint, IntervalCorrespondence.intervalEdge]
  · rw [hl]
    dsimp only [S]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [leftCylinderEndpoint, Category.assoc, whiskerRight_fst, lift_fst_assoc,
        IntervalCorrespondence.intervalEdge, lift_fst]
      rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from Δ[1]), ← stdSimplex.δ_one_eq_const,
        Category.assoc, m.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    · simp [leftCylinderEndpoint, IntervalCorrespondence.intervalEdge]

/-- Existence of `OriginalCartesianSourceClass` for any evaluated product `P : EvaluatedProduct w (overcategoryVertex (triangleEdgeInSlice σ))`
(generalizing `exists_originalProductCartesianSourceClass` from `τ.evaluation` to an arbitrary vertex `w`). -/
private theorem exists_originalProductCartesianSourceClass_of_vertex
    {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    {w : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice C z)
      (overcategoryVertex g)) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex (triangleEdgeInSlice σ)))
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom)) :
    Nonempty (OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app (op ⦋0⦌) w)
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
      (evaluatedProductCartesianSquare P ≫
        (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection (pointClass z)))) := by
  let D := RelativeHomotopyBoundary.pointSlice C z
  let πD : D ⟶ C := simplicialOvercategoryProjection (pointClass z)
  let eW := overVertexEdgeStruct (overcategoryVertex g) w
  have hAux : ∀ {w' : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌}
      (_ : overcategoryVertex eW = w')
      (P' : EvaluatedProduct w' (overcategoryVertex (triangleEdgeInSlice σ))),
      Nonempty (OriginalCartesianSourceClass f F Hc
        ((sphereSliceProjection g).app (op ⦋0⦌) w')
        ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P'.evaluation))
        (evaluatedProductCartesianSquare P' ≫
          (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection (pointClass z)))) := by
    rintro _ rfl P'
    let πB : RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g) ⟶ D :=
      simplicialOvercategoryProjection (pointClass (overcategoryVertex g))
    let v := triangleEdgeInSlice σ
    let E := evaluatedProductCartesianSquare P'
    let U := E ≫ (ihom (Δ[1] : SSet.{u})).map πD
    have hCart : IsCartesianEdge (arrowEndpoint C 1) U :=
      rightFibration_preserves_arrowCartesian (isRightFibration_simplicialOvercategoryProjection _)
        (evaluatedProductCartesianSquare_isCartesian P')
    let A := edgeRelabel (eW.map πD) rfl (pointProjection_vertex g)
    have hEnd : (πB ≫ πD).app (op ⦋0⦌) (overcategoryVertex v) = x :=
      (congrArg (πD.app (op ⦋0⦌) ·) (pointProjection_vertex v)).trans (pointProjection_vertex h)
    let B := edgeRelabel (P'.evaluation.map (πB ≫ πD)) rfl hEnd
    have hA : (sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex eW) = overcategoryVertex A :=
      pointSliceMapTo_vertex πD (pointProjection_vertex g) rfl eW
    have hB : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P'.evaluation) =
        overcategoryVertex B := by
      have w : triangleBoundaryProjection σ = pointSliceMapTo (πB ≫ πD) hEnd := by
        rw [triangleBoundaryProjection, ← Category.assoc ((nativeBaseIso v).hom), nativeBaseIso_source]
        change pointSliceMapTo πB (pointProjection_vertex v) ≫
          pointSliceMapTo πD (pointProjection_vertex h) = _
        exact pointSliceMapTo_comp πB πD _ _
      rw [w]
      exact pointSliceMapTo_vertex (πB ≫ πD) hEnd rfl P'.evaluation
    have hu : U ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge := by
      dsimp only [U]
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
        (evaluatedProductCartesianSquare_cospan v eW P').1]
      exact (SSet.yonedaEquiv_symm_comp v.edge πD).trans (triangleEdgeInSlice_projection σ)
    have hu₁ : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ U)) =
        SSet.yonedaEquiv.symm A.edge := by
      dsimp only [U]
      rw [arrowVertexEquiv_postcomp, evaluatedProductCartesianSquare_target v eW P']
      exact SSet.yonedaEquiv_symm_comp eW.edge πD
    have hu₀ : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ U)) =
        SSet.yonedaEquiv.symm B.edge := by
      dsimp only [U]
      rw [arrowVertexEquiv_postcomp, evaluatedProductCartesianSquare_source P']
      change SSet.yonedaEquiv.symm (P'.evaluation.map πB).edge ≫ πD =
        SSet.yonedaEquiv.symm (P'.evaluation.map (πB ≫ πD)).edge
      exact SSet.yonedaEquiv_symm_comp (P'.evaluation.map πB).edge πD
    rw [hA, hB]
    exact exists_typedSlicePullback_cartesianSourceClass f hC A B F Hc hHc hCart hu hu₁ hu₀
  exact hAux (overcategoryVertex_overVertexEdgeStruct _ w) P

set_option backward.isDefEq.respectTransparency false in
private theorem fixedTargetMap_postcomp {D C : SSet.{u}} (π : D ⟶ C)
    (v : D _⦋0⦌) {y : C _⦋0⦌} (hv : π.app (op ⦋0⦌) v = y) :
    overcategoryToFixedTargetArrowFiber (pointClass v) ≫
        pullback.fst (arrowEndpoint D 1) (pointClass v) ≫ (ihom (Δ[1] : SSet.{u})).map π =
      sliceMapOfEq π v hv ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫
        pullback.fst (arrowEndpoint C 1) (pointClass y) := by
  subst hv
  apply uncurry_injective
  rw [← Category.assoc, uncurry_natural_right]
  have hL := fatOvercategoryFixedTargetIso_hom_fst (pointClass v)
    (𝟙 _ ≫ fatOvercategoryComparison (pointClass v))
  have hR := fatOvercategoryFixedTargetIso_hom_fst (pointClass (π.app (op ⦋0⦌) v))
    (sliceMapOfEq π v rfl ≫ fatOvercategoryComparison (pointClass (π.app (op ⦋0⦌) v)))
  rw [fatOvercategoryHomEquiv_comparison] at hL hR
  simp only [overcategoryToFixedTargetArrowFiber, Category.id_comp, Category.assoc] at hL hR ⊢
  rw [hL, hR]
  simp only [Category.assoc, fatJoinCylinder_comparison_assoc]
  congr 2
  rw [sliceMapOfEq_rfl]
  change (simplicialOvercategoryHomEquiv (pointClass v) _ (𝟙 _)).val ≫ π =
    (simplicialOvercategoryHomEquiv (pointClass (π.app (op ⦋0⦌) v)) _ (pointSliceMap π v)).val
  rw [← Category.id_comp (pointSliceMap π v), pointSliceMap]
  change _ = (simplicialOvercategoryHomEquiv (pointClass (π.app (op ⦋0⦌) v)) _
    (𝟙 _ ≫ simplicialOvercategoryChange (pointClass v) (𝟙 (Δ[0] : SSet.{u})) π
      (by rw [Category.id_comp, SSet.const_comp]))).val
  rw [simplicialOvercategoryHomEquiv_change,
    show 𝟙 (simplicialOvercategory (pointClass v)) ×ₘ 𝟙 (Δ[0] : SSet.{u}) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem arrowsOfOverEdge_nativeBaseIso_face0 {C : SSet.{u}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    let e := triangleEdgeInSlice σ
    let πD := simplicialOvercategoryProjection (pointClass z)
    IntervalCorrespondence.intervalFace (boundarySlice e) 0 ≫
      arrowsOfOverEdge (nativeBaseIso e).hom ≫ (ihom (Δ[1] : SSet.{u})).map πD =
    triangleBoundaryProjection σ ≫ overcategoryToFixedTargetArrowFiber (pointClass x) ≫
      pullback.fst (arrowEndpoint C 1) (pointClass x) := by
  intro e πD
  rw [← Category.assoc, arrowsOfOverEdge_face (nativeBaseIso e).hom 0 (stdSimplex.δ (1 : Fin 2))
    stdSimplex.δ_one_eq_const (edgeVertex_δ_one (edgeSimplex e))]
  have hE0 : edgeEndpointPoint (edgeSimplex e) 0 = pointClass (overcategoryVertex h) := by
    rw [edgeEndpointPoint_zero, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hCast :
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) (edgeVertex_δ_one (edgeSimplex e)) ≫
        overcategoryToFixedTargetArrowFiber (edgeEndpointPoint (edgeSimplex e) 0) ≫
        pullback.fst (arrowEndpoint (RelativeHomotopyBoundary.pointSlice C z) 1)
          (edgeEndpointPoint (edgeSimplex e) 0) =
      RelativeHomotopyBoundary.edgeSourceSlice e ≫
        overcategoryToFixedTargetArrowFiber (pointClass (overcategoryVertex h)) ≫
        pullback.fst (arrowEndpoint (RelativeHomotopyBoundary.pointSlice C z) 1)
          (pointClass (overcategoryVertex h)) := by
    have hR : simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
        (edgeVertex_δ_one (edgeSimplex e)) =
        RelativeHomotopyBoundary.edgeSourceSlice e ≫
          eqToHom (congrArg simplicialOvercategory hE0.symm) := by
      unfold RelativeHomotopyBoundary.edgeSourceSlice
      have := restrict_diagram_eq (a := stdSimplex.δ (1 : Fin 2))
        (rfl : edgeSimplex e = edgeSimplex e) hE0.symm
        (by rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
        (edgeVertex_δ_one (edgeSimplex e))
      simpa only [eqToHom_refl, Category.id_comp] using this
    rw [hR, Category.assoc, ← Category.assoc (eqToHom _), fixedTarget_cast hE0.symm,
      Category.assoc, fixedTarget_fst_cast hE0.symm]
  simp only [Category.assoc]
  rw [reassoc_of% hCast]
  rw [fixedTargetMap_postcomp πD (overcategoryVertex h) (pointProjection_vertex h)]
  have hTri : (nativeBaseIso e).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice e ≫
      sliceMapOfEq πD (overcategoryVertex h) (pointProjection_vertex h) =
      triangleBoundaryProjection σ := by
    rw [← Category.assoc, ← RelativeHomotopyDeltaComparison.boundarySliceToSource,
      RelativeHomotopyDeltaComparison.triangleBoundaryProjection_eq_comp_triangleSliceEquiv]
    rfl
  rw [← Category.assoc (RelativeHomotopyBoundary.edgeSourceSlice e), ← Category.assoc (nativeBaseIso e).hom,
    hTri]

set_option backward.isDefEq.respectTransparency false in
private theorem arrowsOfOverEdge_nativeBaseIso_face1 {C : SSet.{u}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    let e := triangleEdgeInSlice σ
    let πD := simplicialOvercategoryProjection (pointClass z)
    IntervalCorrespondence.intervalFace (boundarySlice e) 1 ≫
      arrowsOfOverEdge (nativeBaseIso e).hom ≫ (ihom (Δ[1] : SSet.{u})).map πD =
    simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) ≫
      sphereSliceProjection g ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫
      pullback.fst (arrowEndpoint C 1) (pointClass y) := by
  intro e πD
  rw [← Category.assoc, arrowsOfOverEdge_face (nativeBaseIso e).hom 1 (stdSimplex.δ (0 : Fin 2))
    stdSimplex.δ_zero_eq_const (edgeVertex_δ_zero (edgeSimplex e))]
  have hE1 : edgeEndpointPoint (edgeSimplex e) 1 = pointClass (overcategoryVertex g) := by
    rw [edgeEndpointPoint_one, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hTgt : (nativeBaseIso e).hom ≫
      simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        (edgeVertex_δ_zero (edgeSimplex e)) =
      simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) ≫
        eqToHom (congrArg simplicialOvercategory hE1.symm) := by
    have hProj : (nativeBaseIso e).hom ≫ edgeTargetSlice e =
        simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) :=
      nativeBaseIso_projection e
    have hR : simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        (edgeVertex_δ_zero (edgeSimplex e)) =
        edgeTargetSlice e ≫ eqToHom (congrArg simplicialOvercategory hE1.symm) := by
      unfold edgeTargetSlice
      have := restrict_diagram_eq (a := stdSimplex.δ (0 : Fin 2))
        (rfl : edgeSimplex e = edgeSimplex e) hE1.symm
        (by rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
        (edgeVertex_δ_zero (edgeSimplex e))
      simpa only [eqToHom_refl, Category.id_comp] using this
    rw [hR, ← Category.assoc, hProj]
  simp only [Category.assoc]
  rw [← Category.assoc (nativeBaseIso e).hom, hTgt, Category.assoc,
    ← Category.assoc (eqToHom _), fixedTarget_cast hE1.symm, Category.assoc,
    ← Category.assoc (eqToHom _), fixedTarget_fst_cast hE1.symm,
    fixedTargetMap_postcomp πD (overcategoryVertex g) (pointProjection_vertex g)]
  have hSph : sliceMapOfEq πD (overcategoryVertex g) (pointProjection_vertex g) =
      sphereSliceProjection g :=
    (pointSliceMapTo_eq_change πD (pointProjection_vertex g)).symm
  rw [hSph]

set_option backward.isDefEq.respectTransparency false in
private theorem cylinder_at0_eq_typedSlicePullback {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y)
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion)
    (ι₀ : fixedTargetArrowFiber (pointClass x) ⟶
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).total)
    (hι₀Fst : ι₀ ≫ pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge) =
      pullback.fst (arrowEndpoint C 1) (pointClass x))
    (hι₀Snd : ι₀ ≫ pullback.snd (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    IntervalCorrespondence.intervalFace _ 0 ≫ Hc.hom =
      eqToHom (congrArg simplicialOvercategory (endpoint_one f)) ≫ typedSlicePullback f F ≫
        overcategoryToFixedTargetArrowFiber (pointClass x) ≫ ι₀ := by
  let p := arrowEndpoint C 1
  let f₁ := SSet.yonedaEquiv.symm f.edge
  rw [Hc.atSource]
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [hι₀Fst]
    change F ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f₁ 0) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 0).inv ≫
        pullback.fst (pullback.snd p f₁) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        pullback.fst p f₁ = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
    dsimp only [typedSlicePullback]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (eqToHom (congrArg simplicialOvercategory (endpoint_zero f))),
      fixedTarget_cast (endpoint_zero f), Category.assoc, fixedTarget_fst_cast (endpoint_zero f)]
  · simp only [Category.assoc]
    rw [hι₀Snd]
    change F ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f₁ 0) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 0).inv ≫
        pullback.fst (pullback.snd p f₁) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        pullback.snd p f₁ = _
    rw [pullback.condition]
    simp only [SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem cylinder_at1_eq_fiber {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y)
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion)
    (ι₁ : fixedTargetArrowFiber (pointClass y) ⟶
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).total)
    (hι₁Fst : ι₁ ≫ pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge) =
      pullback.fst (arrowEndpoint C 1) (pointClass y))
    (hι₁Snd : ι₁ ≫ pullback.snd (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1)) :
    IntervalCorrespondence.intervalFace _ 1 ≫ Hc.hom =
      eqToHom (congrArg simplicialOvercategory (endpoint_one f)) ≫
        overcategoryToFixedTargetArrowFiber (pointClass y) ≫ ι₁ := by
  let p := arrowEndpoint C 1
  let f₁ := SSet.yonedaEquiv.symm f.edge
  rw [Hc.atTarget]
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [hι₁Fst]
    change overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f₁ 1) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 1).inv ≫
        pullback.fst (pullback.snd p f₁) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        pullback.fst p f₁ = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (eqToHom (congrArg simplicialOvercategory (endpoint_one f))),
      fixedTarget_cast (endpoint_one f), Category.assoc, fixedTarget_fst_cast (endpoint_one f)]
  · simp only [Category.assoc]
    rw [hι₁Snd]
    change overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f₁ 1) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 1).inv ≫
        pullback.fst (pullback.snd p f₁) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        pullback.snd p f₁ = _
    rw [pullback.condition]
    simp only [SSet.comp_const]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the fixed Cartesian source comparison:**
for any morphism `m : Edge w₁ w₂` in `(C_{/z})_{/g}` and any product lift
`m' : Edge (overcategoryVertex P₁.evaluation) (overcategoryVertex P₂.evaluation)` in
`boundarySlice (triangleEdgeInSlice σ)` satisfying `m' ≫ evaluatedProductFst P₂ = evaluatedProductFst P₁ ≫ m`,
the Cartesian source comparisons `T₁`, `T₂` intertwine `m'.map (triangleBoundaryProjection σ)`
with `m.map (sphereSliceProjection g ≫ typedSlicePullback f F)` in `ho(pointSlice C x)`. -/
private theorem originalCartesianSourceClass_natural
    {C : SSet.{u}} [C.Quasicategory]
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
    (P₂ : EvaluatedProduct w₂ (overcategoryVertex (triangleEdgeInSlice σ)))
    (m : Edge w₁ w₂)
    (m' : Edge (overcategoryVertex P₁.evaluation) (overcategoryVertex P₂.evaluation))
    (hm : homMk (m'.map (simplicialOvercategoryProjection
        (pointClass (overcategoryVertex (triangleEdgeInSlice σ))))) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (pointProjection_vertex P₂.evaluation)) ≫
      homMk (evaluatedProductFst P₂) =
      eqToHom (congrArg HomotopyCategory.mk
        (pointProjection_vertex P₁.evaluation)) ≫
      homMk (evaluatedProductFst P₁) ≫ homMk m)
    (T₁ : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app (op ⦋0⦌) w₁)
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P₁.evaluation))
      (evaluatedProductCartesianSquare P₁ ≫
        (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection (pointClass z))))
    (T₂ : OriginalCartesianSourceClass f F Hc
      ((sphereSliceProjection g).app (op ⦋0⦌) w₂)
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P₂.evaluation))
      (evaluatedProductCartesianSquare P₂ ≫
        (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection (pointClass z)))) :
    homMk (m'.map (triangleBoundaryProjection σ)) ≫ homMk T₂.edge =
      homMk T₁.edge ≫ homMk (m.map (sphereSliceProjection g ≫ typedSlicePullback f F)) := by
  let D := RelativeHomotopyBoundary.pointSlice C z
  let πD : D ⟶ C := simplicialOvercategoryProjection (pointClass z)
  let e := triangleEdgeInSlice σ
  let p := arrowEndpoint C 1
  let f₁ := SSet.yonedaEquiv.symm f.edge
  let M := slicePullbackCorrespondence f₁
  have _ : InnerFibration p := hC.innerFibration
  have hIF1 : InnerFibration (pullback.snd p f₁) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback p f₁)
      ((innerFibration_iff _).1 hC.innerFibration))
  have hIFx : InnerFibration (pullback.snd p (pointClass x)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback p (pointClass x)) ((innerFibration_iff _).1 hC.innerFibration))
  have hIFy : InnerFibration (pullback.snd p (pointClass y)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback p (pointClass y)) ((innerFibration_iff _).1 hC.innerFibration))
  have _ : M.total.Quasicategory := @quasicategory_of_innerFibration _ _ (pullback.snd p f₁) hIF1 inferInstance
  have _ : (fixedTargetArrowFiber (pointClass x)).Quasicategory :=
    @quasicategory_of_innerFibration _ _ (pullback.snd p (pointClass x)) hIFx inferInstance
  have _ : (fixedTargetArrowFiber (pointClass y)).Quasicategory :=
    @quasicategory_of_innerFibration _ _ (pullback.snd p (pointClass y)) hIFy inferInstance
  -- Fiber inclusions `ι₀ : fixedTargetArrowFiber x ⟶ M.total` and `ι₁ : fixedTargetArrowFiber y ⟶ M.total`.
  let ι₀ : fixedTargetArrowFiber (pointClass x) ⟶ M.total :=
    pullback.lift (pullback.fst p (pointClass x)) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (by
        rw [pullback.condition, ← SSet.comp_const (pullback.snd p (pointClass x)),
          ← stdSimplex.δ_one_eq_const, Category.assoc, f.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero])
  let ι₁ : fixedTargetArrowFiber (pointClass y) ⟶ M.total :=
    pullback.lift (pullback.fst p (pointClass y)) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
      (by
        rw [pullback.condition, ← SSet.comp_const (pullback.snd p (pointClass y)),
          ← stdSimplex.δ_zero_eq_const, Category.assoc, f.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero])
  -- Helper lifting an `M.total`-edge from its `fst` and `snd` projections.
  let cast₁ := eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
  let cast₀ := eqToHom (congrArg simplicialOvercategory (endpoint_zero f))
  have hH_at0 : IntervalCorrespondence.intervalFace _ 0 ≫ Hc.hom =
      eqToHom (congrArg simplicialOvercategory (endpoint_one f)) ≫ typedSlicePullback f F ≫
        overcategoryToFixedTargetArrowFiber (pointClass x) ≫ ι₀ :=
    cylinder_at0_eq_typedSlicePullback f Hc ι₀ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hH_at1 : IntervalCorrespondence.intervalFace _ 1 ≫ Hc.hom =
      eqToHom (congrArg simplicialOvercategory (endpoint_one f)) ≫
        overcategoryToFixedTargetArrowFiber (pointClass y) ≫ ι₁ :=
    cylinder_at1_eq_fiber f Hc ι₁ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  -- Pull back along the equivalence `W := mapHomotopyCategory (fixedTargetMap x)`.
  let W := mapHomotopyCategory (overcategoryToFixedTargetArrowFiber (pointClass x))
  let : W.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber
        (pointClass x))).isEquivalence_mapHomotopyCategory
  apply W.map_injective
  rw [W.map_comp, W.map_comp, T₁.edge_class, T₂.edge_class]
  -- Pick representative edges `α, β` in `fixedTargetArrowFiber (pointClass x)` for LHS and RHS.
  let u₀ := (overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
    ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P₁.evaluation))
  let v₀ := (overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
    ((typedSlicePullback f F).app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) w₂))
  let lhsHom : HomotopyCategory.mk u₀ ⟶ HomotopyCategory.mk v₀ :=
    W.map (homMk (m'.map (triangleBoundaryProjection σ))) ≫
      homMk (T₂.triangle.edge.ofEq (fixedTargetPoint x _) (fixedTargetPoint x _))
  let rhsHom : HomotopyCategory.mk u₀ ⟶ HomotopyCategory.mk v₀ :=
    homMk (T₁.triangle.edge.ofEq (fixedTargetPoint x _) (fixedTargetPoint x _)) ≫
      W.map (homMk (m.map (sphereSliceProjection g ≫ typedSlicePullback f F)))
  obtain ⟨α, hα⟩ := exists_edge_of_homotopyCategory_hom lhsHom
  obtain ⟨β, hβ⟩ := exists_edge_of_homotopyCategory_hom rhsHom
  change lhsHom = rhsHom
  rw [← hα, ← hβ]
  -- Build the Cartesian edge `V₂` in `M.total` at `w₂` and cancel it via `cancel_cartesian_in_correspondence`.
  let c₁ := SSet.yonedaEquiv (pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w₁) ≫ cast₁)
  let c₂ := SSet.yonedaEquiv (pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w₂) ≫ cast₁)
  let hV_map (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌) :
      (Δ[1] : SSet.{u}) ⟶ M.total :=
    IntervalCorrespondence.intervalEdge
      (SSet.yonedaEquiv (pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w) ≫ cast₁)) ≫ Hc.hom
  have hV_src (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌) :
      stdSimplex.δ (1 : Fin 2) ≫ hV_map w =
      SSet.const (ι₀.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
        ((typedSlicePullback f F).app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) w)))) := by
    dsimp only [hV_map]
    rw [← Category.assoc, intervalEdge_first, Category.assoc, hH_at0, ← Category.assoc]
    have hConst : (SSet.const (SSet.yonedaEquiv
        (pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w) ≫ cast₁)) : (Δ[0] : SSet.{u}) ⟶ _) =
        pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w) ≫ cast₁ := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hConst]
    dsimp only [cast₁]
    rw [Category.assoc (pointClass _), eqToHom_trans, eqToHom_refl, Category.comp_id]
    dsimp only [pointClass]
    rw [← Category.assoc, SSet.const_comp, ← Category.assoc, SSet.const_comp, SSet.const_comp]
  have hV_tgt (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌) :
      stdSimplex.δ (0 : Fin 2) ≫ hV_map w =
      SSet.const (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) w))) := by
    dsimp only [hV_map]
    rw [← Category.assoc, intervalEdge_last, Category.assoc, hH_at1, ← Category.assoc]
    have hConst : (SSet.const (SSet.yonedaEquiv
        (pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w) ≫ cast₁)) : (Δ[0] : SSet.{u}) ⟶ _) =
        pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w) ≫ cast₁ := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [hConst]
    dsimp only [cast₁]
    rw [Category.assoc (pointClass _), eqToHom_trans, eqToHom_refl, Category.comp_id]
    dsimp only [pointClass]
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
  let mkV (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌) :
      Edge (ι₀.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
          ((typedSlicePullback f F).app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) w))))
        (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) w))) :=
    Edge.mk (SSet.yonedaEquiv (hV_map w))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hV_src, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hV_tgt, SSet.yonedaEquiv_const])
  have hV_edge (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌) :
      SSet.yonedaEquiv.symm (mkV w).edge = hV_map w := Equiv.symm_apply_apply _ _
  have hw₂_proj : M.projection.app (op ⦋0⦌) (ι₁.app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) w₂))) = stdSimplex.obj₀Equiv.symm 1 := by
    have hι₁Snd : ι₁ ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
      pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hι₁Snd (op ⦋0⦌))
      ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) w₂))
  refine cancel_cartesian_in_correspondence hC f α β _ hw₂_proj ι₀ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) (mkV w₂) (by erw [hV_edge]; exact hHc c₂) ?_
  -- Now work purely in `ho(M.total)`.
  let Mι₀ := mapHomotopyCategory ι₀
  let Mι₁ := mapHomotopyCategory ι₁
  rw [← mapHomotopyCategory_map_homMk ι₀ α, ← mapHomotopyCategory_map_homMk ι₀ β, hα, hβ]
  dsimp only [lhsHom, rhsHom]
  erw [(mapHomotopyCategory ι₀).map_comp, (mapHomotopyCategory ι₀).map_comp]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  -- Step A: Lift `T_i.triangle` to `M.total` to get `Mι₀(T_i.edge) ≫ V_i = U_i` in `ho(M.total)`.
  have hU_over (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌)
      (P : EvaluatedProduct w (overcategoryVertex e)) :
      (evaluatedProductCartesianSquare P ≫ (ihom (Δ[1] : SSet.{u})).map πD) ≫ p = f₁ := by
    let eW := overVertexEdgeStruct (overcategoryVertex g) w
    have hAux : ∀ {w' : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌}
        (_ : overcategoryVertex eW = w')
        (P' : EvaluatedProduct w' (overcategoryVertex e)),
        (evaluatedProductCartesianSquare P' ≫ (ihom (Δ[1] : SSet.{u})).map πD) ≫ p = f₁ := by
      rintro _ rfl P'
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
        (evaluatedProductCartesianSquare_cospan e eW P').1]
      exact (SSet.yonedaEquiv_symm_comp e.edge πD).trans (triangleEdgeInSlice_projection σ)
    exact hAux (overcategoryVertex_overVertexEdgeStruct _ w) P
  let U_lift (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌)
      (P : EvaluatedProduct w (overcategoryVertex e)) : (Δ[1] : SSet.{u}) ⟶ M.total :=
    pullback.lift (evaluatedProductCartesianSquare P ≫ (ihom (Δ[1] : SSet.{u})).map πD)
      (𝟙 (Δ[1] : SSet.{u})) (by rw [Category.id_comp]; exact hU_over w P)
  have hT_eq (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌)
      (P : EvaluatedProduct w (overcategoryVertex e))
      (T : OriginalCartesianSourceClass f F Hc ((sphereSliceProjection g).app (op ⦋0⦌) w)
        ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
        (evaluatedProductCartesianSquare P ≫ (ihom (Δ[1] : SSet.{u})).map πD)) :
      ∃ U : Edge (ι₀.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
            ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))))
          (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) w))),
        SSet.yonedaEquiv.symm U.edge = U_lift w P ∧
        Mι₀.map (homMk (T.triangle.edge.ofEq (fixedTargetPoint x _) (fixedTargetPoint x _))) ≫
          homMk (mkV w) = homMk U := by
    let tri : (Δ[2] : SSet.{u}) ⟶ M.total :=
      pullback.lift T.triangle.triangle (stdSimplex.σ (0 : Fin 2)) T.triangle.base
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ tri = U_lift w P := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, T.triangle.long, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ tri = SSet.yonedaEquiv.symm (mkV w).edge := by
      rw [hV_edge]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, T.triangle.last]; rfl
      · rw [Category.assoc, pullback.lift_snd]
        have hOver := Hc.edge_over (SSet.yonedaEquiv
          (pointClass ((sphereSliceProjection g).app (op ⦋0⦌) w) ≫ cast₁))
        change _ = (IntervalCorrespondence.intervalEdge _ ≫ Hc.hom) ≫ M.projection
        rw [Category.assoc, hOver]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ tri =
        SSet.yonedaEquiv.symm
          ((T.triangle.edge.ofEq (fixedTargetPoint x _) (fixedTargetPoint x _)).map ι₀).edge := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
        exact T.triangle.first.symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, SSet.comp_const]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    let U : Edge (ι₀.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
            ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))))
          (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) w))) :=
      Edge.mk (SSet.yonedaEquiv (U_lift w P))
        (by
          rw [← hd1, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h12 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
              stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
          rw [h12, Category.assoc, hd2, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          exact ((T.triangle.edge.ofEq (fixedTargetPoint x _) (fixedTargetPoint x _)).map ι₀).src_eq)
        (by
          rw [← hd1, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
          have h00 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (1 : Fin 3) =
              stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
            apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
          rw [h00, Category.assoc, hd0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
          exact (mkV w).tgt_eq)
    have hU : SSet.yonedaEquiv.symm U.edge = U_lift w P := Equiv.symm_apply_apply _ _
    have hComp := compStructOfFaces tri hd2 hd0 (hd1.trans hU.symm)
    refine ⟨U, hU, ?_⟩
    rw [mapHomotopyCategory_map_homMk]
    exact HomotopyCategory.homMk_comp_homMk hComp
  obtain ⟨U₁, hU₁, hT₁Eq⟩ := hT_eq w₁ P₁ T₁
  obtain ⟨U₂, hU₂, hT₂Eq⟩ := hT_eq w₂ P₂ T₂
  -- Step B: Naturality of `Hc.hom` on `m`: `Mι₀(W(F_x(π_g(m)))) ≫ V₂ = V₁ ≫ Mι₁(fixedTarget_y(π_g(m)))`.
  have hH_nat :
      Mι₀.map (W.map (homMk (m.map (sphereSliceProjection g ≫ typedSlicePullback f F)))) ≫
        homMk (mkV w₂) =
      homMk (mkV w₁) ≫
        Mι₁.map (homMk ((m.map (sphereSliceProjection g)).map
          (overcategoryToFixedTargetArrowFiber (pointClass y)))) := by
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    refine homMk_interval_natural Hc.hom ((m.map (sphereSliceProjection g)).map cast₁)
      (mkV w₁) (mkV w₂) _ _ ?_ ?_ ?_ ?_
    · rw [hV_edge]
      simp only [hV_map, pointClass, SSet.const_comp, SSet.yonedaEquiv_const]
    · rw [hV_edge]
      simp only [hV_map, pointClass, SSet.const_comp, SSet.yonedaEquiv_const]
    · rw [hH_at0]
      simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      dsimp only [cast₁]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [hH_at1]
      simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      dsimp only [cast₁]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- Step C: Split `U_i` via `evaluatedProductSplitTriangle P_i` and use naturality of `arrowsOfOverEdge`.
  have hOver_cond : (arrowsOfOverEdge (nativeBaseIso e).hom ≫ (ihom (Δ[1] : SSet.{u})).map πD) ≫ p =
      snd (boundarySlice e) (Δ[1] : SSet.{u}) ≫ f₁ := by
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
      arrowsOfOverEdge_over, Category.assoc]
    exact congrArg (snd (boundarySlice e) (Δ[1] : SSet.{u}) ≫ ·)
      ((SSet.yonedaEquiv_symm_comp e.edge πD).trans (triangleEdgeInSlice_projection σ))
  let H_over : (boundarySlice e ⊗ (Δ[1] : SSet.{u})) ⟶ M.total :=
    pullback.lift (arrowsOfOverEdge (nativeBaseIso e).hom ≫ (ihom (Δ[1] : SSet.{u})).map πD)
      (snd (boundarySlice e) (Δ[1] : SSet.{u})) hOver_cond
  have hOver_f0 : IntervalCorrespondence.intervalFace (boundarySlice e) 0 ≫ H_over =
      triangleBoundaryProjection σ ≫ overcategoryToFixedTargetArrowFiber (pointClass x) ≫ ι₀ := by
    apply pullback.hom_ext
    · simp only [H_over, Category.assoc, pullback.lift_fst]
      rw [pullback.lift_fst]
      exact arrowsOfOverEdge_nativeBaseIso_face0 σ
    · simp only [H_over, ι₀, Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace,
        lift_snd, SSet.comp_const]
  have hOver_f1 : IntervalCorrespondence.intervalFace (boundarySlice e) 1 ≫ H_over =
      simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) ≫
        sphereSliceProjection g ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫ ι₁ := by
    apply pullback.hom_ext
    · simp only [H_over, Category.assoc, pullback.lift_fst]
      rw [pullback.lift_fst]
      exact arrowsOfOverEdge_nativeBaseIso_face1 σ
    · simp only [H_over, ι₁, Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace,
        lift_snd, SSet.comp_const]
  let mkK (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌)
      (P : EvaluatedProduct w (overcategoryVertex e)) :
      Edge (ι₀.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
          ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))))
        (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection (pointClass (overcategoryVertex e))).app (op ⦋0⦌)
              (overcategoryVertex P.evaluation))))) :=
    Edge.mk (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge (overcategoryVertex P.evaluation) ≫ H_over))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, intervalEdge_first, Category.assoc,
          hOver_f0, ← Category.assoc, SSet.const_comp, ← Category.assoc, SSet.const_comp,
          SSet.const_comp, SSet.yonedaEquiv_const])
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, intervalEdge_last, Category.assoc,
          hOver_f1, ← Category.assoc, SSet.const_comp, ← Category.assoc, SSet.const_comp,
          ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const])
  have hK_edge (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌)
      (P : EvaluatedProduct w (overcategoryVertex e)) :
      SSet.yonedaEquiv.symm (mkK w P).edge =
        IntervalCorrespondence.intervalEdge (overcategoryVertex P.evaluation) ≫ H_over :=
    Equiv.symm_apply_apply _ _
  -- Naturality of `H_over` along `m'`:
  have hOver_nat :
      Mι₀.map (W.map (homMk (m'.map (triangleBoundaryProjection σ)))) ≫ homMk (mkK w₂ P₂) =
      homMk (mkK w₁ P₁) ≫
        Mι₁.map (homMk (((m'.map (simplicialOvercategoryProjection
          (pointClass (overcategoryVertex e)))).map (sphereSliceProjection g)).map
          (overcategoryToFixedTargetArrowFiber (pointClass y)))) := by
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    refine homMk_interval_natural H_over m' (mkK w₁ P₁) (mkK w₂ P₂) _ _
      (hK_edge w₁ P₁) (hK_edge w₂ P₂) ?_ ?_
    · rw [hOver_f0]
      simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      rfl
    · rw [hOver_f1]
      simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      rfl
  -- Split `U_i` using `evaluatedProductSplitTriangle P_i`:
  have hU_split (w : (RelativeHomotopyBoundary.pointSlice D (overcategoryVertex g)) _⦋0⦌)
      (P : EvaluatedProduct w (overcategoryVertex e))
      (U : Edge (ι₀.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass x)).app (op ⦋0⦌)
            ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))))
          (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) w))))
      (hU : SSet.yonedaEquiv.symm U.edge = U_lift w P) :
      homMk U = homMk (mkK w P) ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk
          (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) v)))) (pointProjection_vertex P.evaluation)) ≫
        Mι₁.map (homMk (((evaluatedProductFst P).map (sphereSliceProjection g)).map
          (overcategoryToFixedTargetArrowFiber (pointClass y)))) := by
    let Φ : (Δ[2] : SSet.{u}) ⟶ M.total :=
      pullback.lift (evaluatedProductSplitTriangle P ≫ (ihom (Δ[1] : SSet.{u})).map πD)
        (stdSimplex.σ (1 : Fin 2))
        (by
          rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
            ← Category.assoc, evaluatedProductSplitTriangle_over, Category.assoc]
          exact congrArg (stdSimplex.σ (1 : Fin 2) ≫ ·)
            ((SSet.yonedaEquiv_symm_comp e.edge πD).trans (triangleEdgeInSlice_projection σ)))
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ Φ = SSet.yonedaEquiv.symm U.edge := by
      rw [hU]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, evaluatedProductSplitTriangle_d1,
          pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ Φ = SSet.yonedaEquiv.symm (mkK w P).edge := by
      rw [hK_edge]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, evaluatedProductSplitTriangle_d2,
          Category.assoc, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          IntervalCorrespondence.intervalEdge, lift_snd]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    let fstE := ((((evaluatedProductFst P).map (sphereSliceProjection g)).map
        (overcategoryToFixedTargetArrowFiber (pointClass y))).map ι₁).ofEq
      (congrArg (fun v ↦ ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app
        (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) v))) (pointProjection_vertex P.evaluation).symm)
      rfl
    have hfstE : SSet.yonedaEquiv.symm fstE.edge =
        SSet.yonedaEquiv.symm (evaluatedProductFst P).edge ≫
          sphereSliceProjection g ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫ ι₁ := by
      change SSet.yonedaEquiv.symm ((((evaluatedProductFst P).map (sphereSliceProjection g)).map
        (overcategoryToFixedTargetArrowFiber (pointClass y))).map ι₁).edge = _
      simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ Φ = SSet.yonedaEquiv.symm fstE.edge := by
      rw [hfstE]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, evaluatedProductSplitTriangle_d0]
        simp only [ι₁, Category.assoc, pullback.lift_fst]
        have hSlice : ∀ {v : D _⦋0⦌} {t : C _⦋0⦌} (hv : πD.app (op ⦋0⦌) v = t),
            sliceMapOfEq πD v hv = pointSliceMapTo πD hv := by
          rintro v _ rfl
          rw [sliceMapOfEq_rfl, pointSliceMapTo, eqToHom_refl, Category.comp_id]
        have hPost := fixedTargetMap_postcomp πD (overcategoryVertex g) (pointProjection_vertex g)
        rw [hSlice] at hPost
        exact congrArg (SSet.yonedaEquiv.symm (evaluatedProductFst P).edge ≫ ·) hPost
      · simp only [Φ, ι₁, Category.assoc, pullback.lift_snd, SSet.comp_const]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    have hComp := compStructOfFaces Φ hd2 hd0 hd1
    have hEq := (HomotopyCategory.homMk_comp_homMk hComp).symm
    have hOfEq : homMk fstE =
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk
          (ι₁.app (op ⦋0⦌) ((overcategoryToFixedTargetArrowFiber (pointClass y)).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) v)))) (pointProjection_vertex P.evaluation)) ≫
        Mι₁.map (homMk (((evaluatedProductFst P).map (sphereSliceProjection g)).map
          (overcategoryToFixedTargetArrowFiber (pointClass y)))) := by
      have key : ∀ {a₁ a₂ b₁ : M.total _⦋0⦌} (ha : a₁ = a₂) (e₀ : Edge a₁ b₁),
          homMk (e₀.ofEq ha rfl) = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₀ := by
        rintro a₁ _ b₁ rfl e₀; simp only [eqToHom_refl, Category.id_comp]; rfl
      rw [key, mapHomotopyCategory_map_homMk]
    rwa [hOfEq] at hEq
  -- Step D: Combine Steps A, B, C and `hm`.
  rw [hT₂Eq, hH_nat, ← Category.assoc, hT₁Eq, hU_split w₁ P₁ U₁ hU₁, hU_split w₂ P₂ U₂ hU₂,
    ← Category.assoc, hOver_nat, Category.assoc, Category.assoc, Category.assoc]
  congr 1
  -- Push `hm` along `G := mapHomotopyCategory (sphereSliceProjection g ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫ ι₁)`.
  let G := mapHomotopyCategory
    (sphereSliceProjection g ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫ ι₁)
  have hMap := congrArg G.map hm
  simp only [G.map_comp, eqToHom_map] at hMap
  have hGMap : ∀ {a₁ b₁} (e₀ : Edge a₁ b₁),
      G.map (homMk e₀) =
        Mι₁.map (homMk ((e₀.map (sphereSliceProjection g)).map
          (overcategoryToFixedTargetArrowFiber (pointClass y)))) := fun e₀ ↦ by
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    rfl
  simpa only [hGMap, Category.assoc] using hMap

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem evaluatedProductFst_transport {D : SSet.{u + 1}} [D.Quasicategory]
    {a b : D _⦋0⦌} {e : Edge a b}
    {v : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
    (Q : EvaluatedProduct v (overcategoryVertex e)) :
    let π := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass (overcategoryVertex e)))
    π.map (eqToHom (congrArg HomotopyCategory.mk
        (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ Q).symm)) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex (evaluatedProductToSliceProdCone Q).ev₁)) ≫
      homMk (evaluatedProductToSliceProdCone Q).ev₂ =
    eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex Q.evaluation)) ≫
      homMk (evaluatedProductFst Q) := by
  intro π
  rw [eqToHom_map]
  have key : ∀ {a₀ a₁ a₂ b₁ : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
      (h1 : a₀ = a₁) (h2 : a₀ = a₂) (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₁),
      e₁.edge = e₂.edge →
      eqToHom (congrArg HomotopyCategory.mk h1) ≫ homMk e₁ =
        eqToHom (congrArg HomotopyCategory.mk h2) ≫ homMk e₂ := by
    rintro a₀ _ _ b₁ rfl rfl e₁ e₂ he
    simp only [eqToHom_refl, Category.id_comp]
    exact congrArg homMk (Edge.ext he)
  erw [eqToHom_trans_assoc]
  exact key ((congrArg ((simplicialOvercategoryProjection _).app (op ⦋0⦌))
      (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ Q).symm).trans
      (simplicialOvercategoryProjection_overcategoryVertex
        (evaluatedProductToSliceProdCone Q).ev₁))
    (pointProjection_vertex Q.evaluation) (evaluatedProductToSliceProdCone Q).ev₂
    (evaluatedProductFst Q) rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bijective_evaluatedProductFst_comp {D : SSet.{u + 1}} [D.Quasicategory]
    {a b : D _⦋0⦌} (e : Edge a b)
    {v : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
    (Q : EvaluatedProduct v (overcategoryVertex e))
    (Z : (boundarySlice e).HomotopyCategory) :
    let πe := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass (overcategoryVertex e)))
    Function.Bijective (fun k : Z ⟶ HomotopyCategory.mk (overcategoryVertex Q.evaluation) ↦
      πe.map k ≫ eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex Q.evaluation)) ≫
        homMk (evaluatedProductFst Q)) := by
  intro πe
  let Qc := evaluatedProductToSliceProdCone Q
  induction Z using HomotopyCategory.rec with
  | mk z₀ =>
    let zE := overVertexEdgeStruct (overcategoryVertex e) z₀
    let eZ : HomotopyCategory.mk z₀ ≅ HomotopyCategory.mk (overcategoryVertex zE) :=
      eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct _ z₀).symm)
    let eQ : HomotopyCategory.mk (overcategoryVertex Q.evaluation) ≅
        HomotopyCategory.mk (overcategoryVertex Qc.ev₁) :=
      eqToIso (congrArg HomotopyCategory.mk
        (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ Q).symm)
    have hForm : ∀ (k : HomotopyCategory.mk z₀ ⟶ HomotopyCategory.mk (overcategoryVertex Q.evaluation)),
        πe.map k ≫ eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex Q.evaluation)) ≫
          homMk (evaluatedProductFst Q) =
        πe.map eZ.hom ≫ eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex zE)) ≫
          sliceSourceHom (eZ.inv ≫ k ≫ eQ.hom) ≫ homMk Qc.ev₂ := fun k ↦ by
      erw [← evaluatedProductFst_transport Q, ← Category.assoc, ← πe.map_comp]
      have hh := congrArg (· ≫ homMk Qc.ev₂)
        (projection_map_eq_sliceSourceHom_of_vertex z₀ (k ≫ eQ.hom))
      simp only [Category.assoc] at hh
      exact hh
    constructor
    · intro k₁ k₂ hEq
      dsimp only at hEq
      rw [hForm k₁, hForm k₂] at hEq
      have h1 : sliceSourceHom (eZ.inv ≫ k₁ ≫ eQ.hom) ≫ homMk Qc.ev₂ =
          sliceSourceHom (eZ.inv ≫ k₂ ≫ eQ.hom) ≫ homMk Qc.ev₂ := by
        exact (cancel_epi (eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex zE)))).1
          ((cancel_epi (πe.map eZ.hom)).1 hEq)
      have h2 := Qc.isLimit.eq_of_sliceSourceHom_comp_eq Qc.base_eq Qc.hev₁ Qc.hev₂ h1
      exact (cancel_mono eQ.hom).1 ((cancel_epi eZ.inv).1 h2)
    · intro g₀
      let g₁ := eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex zE).symm) ≫ πe.map eZ.inv ≫ g₀
      obtain ⟨k₀, hk₀⟩ := Qc.isLimit.exists_sliceSourceHom_comp_eq Qc.base_eq Qc.hev₁ Qc.hev₂ zE g₁
      refine ⟨eZ.hom ≫ k₀ ≫ eQ.inv, ?_⟩
      dsimp only
      rw [hForm]
      have hSimplify : eZ.inv ≫ (eZ.hom ≫ k₀ ≫ eQ.inv) ≫ eQ.hom = k₀ := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hSimplify, hk₀]
      dsimp only [g₁]
      erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
        ← πe.map_comp, Iso.hom_inv_id, πe.map_id, Category.id_comp]

/-- The multiplication on generalized elements comes from the sphere mapping space,
independently of the chosen products on the slice. -/
private theorem sphereTruncationEval_mul_change {X : SSet.{u + 1}} [X.Quasicategory]
    {y z : X _⦋0⦌} {g : Edge y z}
    (τ : SphereTruncation (overcategoryVertex g) 1)
    [I : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory]
    (J : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory)
    {Z : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory}
    (a b : Z ⟶ HomotopyCategory.mk (overcategoryVertex τ.evaluation)) :
    (letI := I; letI := sphereTruncationEvalGrpObj τ; a * b) =
      (letI := J; letI := sphereTruncationEvalGrpObj τ; a * b) := by
  have aux : ∀ (v : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
          (overcategoryVertex g)) _⦋0⦌)
      (h : cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex 1) = v)
      (a b : Z ⟶ HomotopyCategory.mk v),
      (letI := I; letI := grpObjOfEq h (sphereEvaluationGrpObj (n := 0) τ.cone_restrict τ.isLimit); a * b) =
      (letI := J
       letI := grpObjOfEq h (sphereEvaluationGrpObj (n := 0) τ.cone_restrict τ.isLimit)
       a * b) := by
    intro v h
    subst v
    induction Z using HomotopyCategory.rec with
    | mk d =>
      intro a b
      obtain ⟨u, rfl⟩ := (bijective_sphereEvaluationHom (n := 0) (d := d) τ.cone_restrict τ.isLimit).2 a
      obtain ⟨v, rfl⟩ := (bijective_sphereEvaluationHom (n := 0) (d := d) τ.cone_restrict τ.isLimit).2 b
      let _ := I
      refine (sphereEvaluationHom_mul (n := 0) τ.cone_restrict τ.isLimit u v).symm.trans ?_
      let _ := J
      exact sphereEvaluationHom_mul (n := 0) τ.cone_restrict τ.isLimit u v
  exact aux _ (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm a b

/-- The pulled-back group multiplies the images of generalized sphere elements
using the original product choice. -/
private theorem originalSourceEval_map_mul {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    (τ : SphereTruncation (overcategoryVertex g) 1)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory]
    {Z : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory}
    (a b : Z ⟶ HomotopyCategory.mk (overcategoryVertex τ.evaluation)) :
    letI := sphereTruncationEvalGrpObj τ
    letI := originalSourceEvalGrpObj hX (f := f) τ F hF
    let Φ := mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)
    Φ.map (a * b) = lift (Φ.map a) (Φ.map b) ≫
      μ[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))] := by
  let Φ := mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)
  let : HasFiniteProducts
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory :=
    (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX z)
      (overcategoryVertex g)).hasFiniteProducts_homotopyCategory
  have hM' := sphereTruncationEval_mul_change τ
    CartesianMonoidalCategory.ofHasFiniteProducts a b
  let _ : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory := CartesianMonoidalCategory.ofHasFiniteProducts
  let _ := sphereTruncationEvalGrpObj τ
  let : PreservesFiniteProducts Φ :=
    preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF
  let : Φ.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Φ
  refine (congrArg Φ.map hM').trans ?_
  rw [Hom.mul_def, Φ.map_comp, ← Functor.Monoidal.lift_μ, Category.assoc]
  rfl

/-- The two lifted projections exhibit a product by the evaluation bijections. -/
private theorem isIso_lift_evaluatedProjections {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (π : C ⥤ D) {P Q : C} {W V : D} (e : V = W ⊗ W)
    (p : π.obj P ⟶ W) (q : π.obj Q ⟶ V)
    (hp : ∀ Z, Function.Bijective (fun k : Z ⟶ P ↦ π.map k ≫ p))
    (hq : ∀ Z, Function.Bijective (fun k : Z ⟶ Q ↦ π.map k ≫ q))
    (a b : Q ⟶ P)
    (ha : π.map a ≫ p = q ≫ eqToHom e ≫ fst W W)
    (hb : π.map b ≫ p = q ≫ eqToHom e ≫ snd W W) :
    IsIso (lift a b) := by
  obtain ⟨i, hi⟩ := (hq (P ⊗ P)).2
    (lift (π.map (fst P P) ≫ p) (π.map (snd P P) ≫ p) ≫ eqToHom e.symm)
  dsimp only at hi
  have hi' : π.map i ≫ q ≫ eqToHom e =
      lift (π.map (fst P P) ≫ p) (π.map (snd P P) ≫ p) := by
    rw [← Category.assoc, hi, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine ⟨i, (hq Q).1 ?_, CartesianMonoidalCategory.hom_ext _ _ ((hp _).1 ?_) ((hp _).1 ?_)⟩
  · dsimp only
    rw [π.map_comp, Category.assoc, hi, π.map_id, Category.id_comp, comp_lift_assoc,
      ← π.map_comp_assoc, lift_fst, ← π.map_comp_assoc, lift_snd, ha, hb,
      ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  · dsimp only
    rw [Category.assoc, lift_fst, Category.id_comp, π.map_comp, Category.assoc, ha,
      ← Category.assoc q, ← Category.assoc,
      hi', lift_fst]
  · dsimp only
    rw [Category.assoc, lift_snd, Category.id_comp, π.map_comp, Category.assoc, hb,
      ← Category.assoc q, ← Category.assoc,
      hi', lift_snd]

set_option maxHeartbeats 7000000 in
/-- **Multiplicative and unit compatibility of the fixed Cartesian source comparison (`IsMonHom`):**
when `B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)` uses the fixed Cartesian
source comparison (`IsCartesianSourceComparison σ τ P F Hc B`), `homMk B.comparison` is a group
object isomorphism (`IsMonHom`) from the `triangleBoundaryProjection σ`-transported
`sliceProdGrpObj` on `P` to `originalSourceEvalGrpObj hX τ F hF`. -/
private theorem isMonHom_originalCartesianSourceClass
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    (τ : SphereTruncation (overcategoryVertex g) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    {Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion}
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (hCart : IsCartesianSourceComparison σ τ P F Hc B)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory]
    [CartesianMonoidalCategory (boundarySlice (triangleEdgeInSlice σ)).HomotopyCategory]
    (grpP : GrpObj (HomotopyCategory.mk
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))))
    (hGrpP :
      letI := sphereTruncationEvalGrpObj τ
      letI := grpObjOfEq (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P)
        (sliceProdGrpObj (triangleEdgeInSlice σ) (evaluatedProductToSliceProdCone P))
      letI : GrpObj ((mapHomotopyCategory (triangleBoundaryProjection σ)).obj
          (HomotopyCategory.mk (overcategoryVertex P.evaluation))) := grpP
      ∀ {Z : (boundarySlice (triangleEdgeInSlice σ)).HomotopyCategory}
        (a b : Z ⟶ HomotopyCategory.mk (overcategoryVertex P.evaluation)),
        (mapHomotopyCategory (triangleBoundaryProjection σ)).map (a * b) =
        (mapHomotopyCategory (triangleBoundaryProjection σ)).map a *
        (mapHomotopyCategory (triangleBoundaryProjection σ)).map b) :
    letI := grpP
    letI := originalSourceEvalGrpObj hX (f := f) τ F ⟨Hc, hHc⟩
    IsMonHom (homMk B.comparison) := by
  have hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F :=
    ⟨Hc, hHc⟩
  let _ : GrpObj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)) :=
    sphereTruncationEvalGrpObj τ
  let P_cone := evaluatedProductToSliceProdCone P
  let _ : GrpObj (HomotopyCategory.mk (overcategoryVertex P.evaluation)) :=
    grpObjOfEq (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P)
      (sliceProdGrpObj (triangleEdgeInSlice σ) P_cone)
  let _ : GrpObj (HomotopyCategory.mk
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))) := grpP
  let _ : GrpObj (HomotopyCategory.mk
      ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
    originalSourceEvalGrpObj hX (f := f) τ F hF
  obtain ⟨T₂, hT₂⟩ := hCart
  have one_of_mul : ∀ {A B : (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory}
      [GrpObj A] [GrpObj B] (φ : A ⟶ B) [IsIso φ],
      μ[A] ≫ φ = (φ ⊗ₘ φ) ≫ μ[B] → IsMonHom φ := fun {A B} _ _ φ _ hMul ↦ by
    refine isMonHom_of_comp_mul (asIso φ) fun {_} a b ↦ ?_
    change (a * b) ≫ φ = (a ≫ φ) * (b ≫ φ)
    rw [Hom.mul_def, Category.assoc, hMul, lift_map_assoc, Hom.mul_def]
  have : IsIso (homMk B.comparison) := B.comparison_isIso
  apply one_of_mul
  rw [hT₂]
  -- Realize `w ⊗ w` as `HomotopyCategory.mk w2` and build `P₁ : EvaluatedProduct w2 (overcategoryVertex e)`.
  have hPres : IsIndPresentableQuasicategory.{u, u + 1} X :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} X).1
      hX.isPresentableQuasicategory_anyUniverse
  have hPresZ := isPresentable_pointSlice hPres z
  have hPresZg := isPresentable_pointSlice hPresZ (overcategoryVertex g)
  let w := overcategoryVertex τ.evaluation
  obtain ⟨w2, hw2⟩ : ∃ w2 : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
      (overcategoryVertex g)) _⦋0⦌,
      HomotopyCategory.mk w2 = HomotopyCategory.mk w ⊗ HomotopyCategory.mk w := by
    generalize hObj : (HomotopyCategory.mk w ⊗ HomotopyCategory.mk w) = Z
    induction Z using HomotopyCategory.rec with
    | mk v => exact ⟨v, rfl⟩
  obtain ⟨P₁⟩ := exists_evaluatedProduct hPresZg w2 (overcategoryVertex (triangleEdgeInSlice σ))
  obtain ⟨T₁⟩ := exists_originalProductCartesianSourceClass_of_vertex
    hX.connectivityAmbient.isCartesianFibration σ P₁ F Hc hHc
  let P₁_cone := evaluatedProductToSliceProdCone P₁
  -- Representative edges `pr₁, pr₂, m_μ : Edge w2 w` for `fst`, `snd`, `μ[w]`.
  obtain ⟨pr₁_raw, hpr₁_raw⟩ := exists_edge_of_homotopyCategory_hom
    (eqToHom hw2 ≫ fst (HomotopyCategory.mk w) (HomotopyCategory.mk w))
  let pr₁ : Edge w2 w := pr₁_raw
  have hpr₁ : homMk pr₁ = eqToHom hw2 ≫ fst (HomotopyCategory.mk w) (HomotopyCategory.mk w) := hpr₁_raw
  obtain ⟨pr₂_raw, hpr₂_raw⟩ := exists_edge_of_homotopyCategory_hom
    (eqToHom hw2 ≫ snd (HomotopyCategory.mk w) (HomotopyCategory.mk w))
  let pr₂ : Edge w2 w := pr₂_raw
  have hpr₂ : homMk pr₂ = eqToHom hw2 ≫ snd (HomotopyCategory.mk w) (HomotopyCategory.mk w) := hpr₂_raw
  obtain ⟨m_μ_raw, hm_μ_raw⟩ := exists_edge_of_homotopyCategory_hom
    (eqToHom hw2 ≫ μ[HomotopyCategory.mk w])
  let m_μ : Edge w2 w := m_μ_raw
  have hm_μ : homMk m_μ = eqToHom hw2 ≫ μ[HomotopyCategory.mk w] := hm_μ_raw
  let eP₁ : HomotopyCategory.mk (overcategoryVertex P₁.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P₁_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P₁).symm)
  let eP : HomotopyCategory.mk (overcategoryVertex P.evaluation) ≅
      HomotopyCategory.mk (overcategoryVertex P_cone.ev₁) :=
    eqToIso (congrArg HomotopyCategory.mk (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P).symm)
  let πe := mapHomotopyCategory (simplicialOvercategoryProjection
    (pointClass (overcategoryVertex (triangleEdgeInSlice σ))))
  -- Helper: lift any `m : Edge w2 w` to `m' : Edge (overcategoryVertex P₁.evaluation) (overcategoryVertex P.evaluation)`
  -- representing `eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk m) ≫ eP.inv` and satisfying `hm`.
  have liftEdge : ∀ (m : Edge w2 w),
      ∃ m' : Edge (overcategoryVertex P₁.evaluation) (overcategoryVertex P.evaluation),
        homMk m' = eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk m) ≫ eP.inv ∧
        homMk (m'.map (simplicialOvercategoryProjection
            (pointClass (overcategoryVertex (triangleEdgeInSlice σ))))) ≫
          eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex P.evaluation)) ≫
          homMk (evaluatedProductFst P) =
          eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex P₁.evaluation)) ≫
          homMk (evaluatedProductFst P₁) ≫ homMk m := fun m ↦ by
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
    have transport : ∀ {A B C D : (boundarySlice (triangleEdgeInSlice σ)).HomotopyCategory}
        {V W : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
          (overcategoryVertex g)).HomotopyCategory}
        (i : A ⟶ B) (k : B ⟶ C) (j : D ≅ C) (p : πe.obj C ⟶ W) (q : πe.obj B ⟶ V) (r : V ⟶ W),
        πe.map k ≫ p = q ≫ r →
        πe.map (i ≫ k ≫ j.inv) ≫ πe.map j.hom ≫ p = (πe.map i ≫ q) ≫ r := by
      intro A B C D V W i k j p q r hk
      rw [← πe.map_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, πe.map_comp, Category.assoc, hk, Category.assoc]
    exact transport eP₁.hom (sliceProdMap P₁_cone P_cone (homMk m)) eP _ _ (homMk m) hs
  obtain ⟨pr₁', hpr₁', hpr₁Nat⟩ := liftEdge pr₁
  obtain ⟨pr₂', hpr₂', hpr₂Nat⟩ := liftEdge pr₂
  obtain ⟨m_μ', hm_μ', hm_μNat⟩ := liftEdge m_μ
  -- Check `homMk m_μ' = homMk pr₁' * homMk pr₂'` in `ho(boundarySlice e)`.
  have hm_μ_mul : homMk m_μ' = homMk pr₁' * homMk pr₂' := by
    let _ : GrpObj (HomotopyCategory.mk (overcategoryVertex P_cone.ev₁)) :=
      sliceProdGrpObj (triangleEdgeInSlice σ) P_cone
    have hCore : sliceProdMap P₁_cone P_cone (homMk m_μ) =
        sliceProdMap P₁_cone P_cone (homMk pr₁) * sliceProdMap P₁_cone P_cone (homMk pr₂) := by
      refine P_cone.isLimit.eq_of_sliceSourceHom_comp_eq P_cone.base_eq P_cone.hev₁ P_cone.hev₂ ?_
      rw [sliceProdMap_spec, sliceProdGrpObj_mul_spec, sliceProdMap_spec, sliceProdMap_spec]
      erw [hm_μ, Hom.mul_def, hpr₁, hpr₂]
      rw [← comp_lift_assoc, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
    have hMulEq : ∀ {Z : (boundarySlice (triangleEdgeInSlice σ)).HomotopyCategory}
        {A B : (boundarySlice (triangleEdgeInSlice σ)).HomotopyCategory}
        (hAB : A = B) [G : GrpObj A] (a b : Z ⟶ A),
        letI : GrpObj B := hAB ▸ G
        (a * b) ≫ eqToHom hAB = (a ≫ eqToHom hAB) * (b ≫ eqToHom hAB) := by
      rintro Z A _ rfl G a b; simp
    have hPre : eP₁.hom ≫
        (sliceProdMap P₁_cone P_cone (homMk pr₁) * sliceProdMap P₁_cone P_cone (homMk pr₂)) =
        (eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk pr₁)) *
        (eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk pr₂)) := by
      rw [Hom.mul_def, Hom.mul_def, comp_lift_assoc]
    rw [hm_μ', hpr₁', hpr₂', hCore, ← Category.assoc eP₁.hom, hPre]
    have hEq := hMulEq (congrArg HomotopyCategory.mk
        (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P))
      (eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk pr₁))
      (eP₁.hom ≫ sliceProdMap P₁_cone P_cone (homMk pr₂))
    simpa only [eP, Iso.inv, eqToIso.inv, Category.assoc] using hEq
  -- Check `IsIso (lift (homMk pr₁') (homMk pr₂'))` in `ho(boundarySlice e)`.
  have _ : IsIso (lift (homMk pr₁') (homMk pr₂') :
      HomotopyCategory.mk (overcategoryVertex P₁.evaluation) ⟶
      HomotopyCategory.mk (overcategoryVertex P.evaluation) ⊗
        HomotopyCategory.mk (overcategoryVertex P.evaluation)) := by
    let p := eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex P.evaluation)) ≫
      homMk (evaluatedProductFst P)
    let q := eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex P₁.evaluation)) ≫
      homMk (evaluatedProductFst P₁)
    refine isIso_lift_evaluatedProjections πe (P := HomotopyCategory.mk (overcategoryVertex P.evaluation))
      (Q := HomotopyCategory.mk (overcategoryVertex P₁.evaluation)) hw2 p q
      (bijective_evaluatedProductFst_comp (triangleEdgeInSlice σ) P)
      (bijective_evaluatedProductFst_comp (triangleEdgeInSlice σ) P₁)
      (homMk pr₁') (homMk pr₂') ?_ ?_
    · dsimp only [p, q]
      erw [mapHomotopyCategory_map_homMk, hpr₁Nat, hpr₁, Category.assoc]
      rfl
    · dsimp only [p, q]
      erw [mapHomotopyCategory_map_homMk, hpr₂Nat, hpr₂, Category.assoc]
      rfl
  -- Apply `originalCartesianSourceClass_natural` to `pr₁`, `pr₂`, `m_μ`.
  have hNat1 := originalCartesianSourceClass_natural hX.connectivityAmbient.isCartesianFibration
    σ hHc P₁ P pr₁ pr₁' hpr₁Nat T₁ T₂
  have hNat2 := originalCartesianSourceClass_natural hX.connectivityAmbient.isCartesianFibration
    σ hHc P₁ P pr₂ pr₂' hpr₂Nat T₁ T₂
  have hNatMul := originalCartesianSourceClass_natural hX.connectivityAmbient.isCartesianFibration
    σ hHc P₁ P m_μ m_μ' hm_μNat T₁ T₂
  -- `Qσ := mapHomotopyCategory (triangleBoundaryProjection σ)` is an equivalence (preserves products!),
  -- so `lift (Qσ(pr₁')) (Qσ(pr₂'))` is an isomorphism.
  let Qσ := mapHomotopyCategory (triangleBoundaryProjection σ)
  have _ : Qσ.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_of_trivialKanFibrations
        (triangleBoundaryProjection_trivialKanFibrations σ))).isEquivalence_mapHomotopyCategory
  let _ : PreservesFiniteProducts Qσ := inferInstance
  let _ : Qσ.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Qσ
  have hLiftIso : IsIso (lift (homMk (pr₁'.map (triangleBoundaryProjection σ)))
      (homMk (pr₂'.map (triangleBoundaryProjection σ)))) := by
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk]
    change IsIso (lift (Qσ.map (homMk pr₁')) (Qσ.map (homMk pr₂')))
    rw [← isIso_comp_right_iff _ (Functor.LaxMonoidal.μ Qσ _ _), Functor.Monoidal.lift_μ]
    exact Functor.map_isIso Qσ _
  -- Cancel `lift (Qσ(pr₁')) (Qσ(pr₂'))` on the left.
  apply (cancel_epi (lift (homMk (pr₁'.map (triangleBoundaryProjection σ)))
    (homMk (pr₂'.map (triangleBoundaryProjection σ))))).1
  -- LHS: `lift (Qσ pr₁') (Qσ pr₂') ≫ μ[Qσ P] ≫ T₂.edge = Qσ m_μ' ≫ T₂.edge`
  have hLHS :
      lift (homMk (pr₁'.map (triangleBoundaryProjection σ)))
        (homMk (pr₂'.map (triangleBoundaryProjection σ))) ≫
        μ[HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
          (overcategoryVertex P.evaluation))] ≫ homMk T₂.edge =
      homMk (m_μ'.map (triangleBoundaryProjection σ)) ≫ homMk T₂.edge := by
    rw [← Category.assoc, ← Hom.mul_def]
    exact congrArg (· ≫ homMk T₂.edge)
      ((hGrpP (homMk pr₁') (homMk pr₂')).symm.trans
        (congrArg Qσ.map hm_μ_mul.symm))
  -- RHS: `lift (Qσ pr₁') (Qσ pr₂') ≫ (T₂.edge ⊗ₘ T₂.edge) ≫ μ[Φ w] = T₁.edge ≫ Φ m_μ`
  let Φ := mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)
  have hΦMul : Φ.map (homMk m_μ) = lift (Φ.map (homMk pr₁)) (Φ.map (homMk pr₂)) ≫
      μ[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))] := by
    have hM : homMk m_μ = homMk pr₁ * homMk pr₂ := by
      rw [hm_μ, Hom.mul_def, hpr₁, hpr₂, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
    exact (congrArg Φ.map hM).trans
      (originalSourceEval_map_mul hX (f := f) τ F hF (homMk pr₁) (homMk pr₂))
  rw [hLHS, hNatMul]
  have hMapM : homMk (m_μ.map (sphereSliceProjection g ≫ typedSlicePullback f F)) = Φ.map (homMk m_μ) :=
    (mapHomotopyCategory_map_homMk _ _).symm
  erw [hMapM, hΦMul]
  erw [comp_lift_assoc]
  have hMap1 : Φ.map (homMk pr₁) = homMk (pr₁.map (sphereSliceProjection g ≫ typedSlicePullback f F)) :=
    mapHomotopyCategory_map_homMk _ _
  have hMap2 : Φ.map (homMk pr₂) = homMk (pr₂.map (sphereSliceProjection g ≫ typedSlicePullback f F)) :=
    mapHomotopyCategory_map_homMk _ _
  erw [hMap1, hMap2, ← hNat1, ← hNat2, lift_map_assoc]
  rfl

end RelativeHomotopyActionReconciliation

end

end

end HigherToposTheory
