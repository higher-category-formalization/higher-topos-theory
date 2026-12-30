module

public import HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import HigherToposTheory.Chapter6.RelativeHomotopySliceProduct

import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# The source of the boundary in the original slice

The evaluated product and the original pullback of the sphere evaluation
are compared before applying their supplied truncation units.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product furnishing the unreflected source of the native boundary
is the pullback of the actual sphere evaluation along the supplied first
arrow, for any chosen associated pullback functor. -/
theorem triangleBoundarySourceIso {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    Nonempty (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
      HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) := by
  let D := pointSlice C z
  let B := pointSlice D (overcategoryVertex g)
  let πD : D ⟶ C := simplicialOvercategoryProjection (pointClass z)
  let πB : B ⟶ D := simplicialOvercategoryProjection (pointClass (overcategoryVertex g))
  let v := triangleEdgeInSlice σ
  let E := evaluatedProductCartesianSquare P
  let U := E ≫ (ihom (Δ[1] : SSet.{u})).map πD
  have hCart : IsCartesianEdge (arrowEndpoint C 1) U :=
    rightFibration_preserves_arrowCartesian (isRightFibration_simplicialOvercategoryProjection _)
      (evaluatedProductCartesianSquare_isCartesian P)
  let A := edgeRelabel (τ.evaluation.map πD) rfl (pointProjection_vertex g)
  have hEnd : (πB ≫ πD).app (op ⦋0⦌) (overcategoryVertex v) = x :=
    (congrArg (πD.app (op ⦋0⦌) ·) (pointProjection_vertex v)).trans (pointProjection_vertex h)
  let S := edgeRelabel (P.evaluation.map (πB ≫ πD)) rfl hEnd
  have hU : U ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge := by
    dsimp only [U]
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
      evaluatedProductCartesianSquare_cospan v τ.evaluation P |>.1]
    exact (SSet.yonedaEquiv_symm_comp v.edge πD).trans (triangleEdgeInSlice_projection σ)
  have hA : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ U)) =
      SSet.yonedaEquiv.symm A.edge := by
    dsimp only [U]
    rw [arrowVertexEquiv_postcomp, evaluatedProductCartesianSquare_target v τ.evaluation P]
    exact SSet.yonedaEquiv_symm_comp τ.evaluation.edge πD
  have hS : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ U)) =
      SSet.yonedaEquiv.symm S.edge := by
    dsimp only [U]
    rw [arrowVertexEquiv_postcomp, evaluatedProductCartesianSquare_source P]
    change SSet.yonedaEquiv.symm (P.evaluation.map πB).edge ≫ πD =
      SSet.yonedaEquiv.symm (P.evaluation.map (πB ≫ πD)).edge
    exact SSet.yonedaEquiv_symm_comp (P.evaluation.map πB).edge πD
  have hA' : (sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation) =
      overcategoryVertex A :=
    pointSliceMapTo_vertex πD (pointProjection_vertex g) rfl τ.evaluation
  have hS' : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation) =
      overcategoryVertex S := by
    have w : triangleBoundaryProjection σ = pointSliceMapTo (πB ≫ πD) hEnd := by
      rw [triangleBoundaryProjection, ← Category.assoc ((nativeBaseIso v).hom), nativeBaseIso_source]
      change pointSliceMapTo πB (pointProjection_vertex v) ≫
        pointSliceMapTo πD (pointProjection_vertex h) = _
      exact pointSliceMapTo_comp πB πD _ _
    rw [w]
    exact pointSliceMapTo_vertex (πB ≫ πD) hEnd rfl P.evaluation
  rw [hA', hS']
  exact typedSlicePullback_iso_of_cartesianSquare hC f A S F hF hCart hU hA hS

section Boundary

variable {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- The image of the supplied sphere unit under the original pullback. -/
abbrev originalSphereUnit {i : ℕ} (τ : SphereTruncation (overcategoryVertex g) i)
    (F : pointSlice C y ⟶ pointSlice C x) := (τ.unit.map (sphereSliceProjection g)).map F

/-- A boundary on the original terms, with composition triangles relating
the represented restriction and the supplied 0-truncation units. -/
structure OriginalTriangleBoundary (σ : Edge.CompStruct f g h) {i : ℕ}
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (F : pointSlice C y ⟶ pointSlice C x) where
  comparison : Edge
    ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
    (F.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))
  comparison_isIso : IsIso (HomotopyCategory.homMk comparison)
  sourceUnit : Edge
    ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
    (F.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))
  sourceUnitTriangle : Edge.CompStruct comparison (originalSphereUnit τ F) sourceUnit
  sourceIsLocalization : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
    (SSet.yonedaEquiv.symm sourceUnit.edge)
  boundary : Edge (F.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))
    ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)
  composite : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
    ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)
  sourceTriangle : Edge.CompStruct sourceUnit boundary composite
  targetTriangle :
    Edge.CompStruct (triangleBoundaryEdge σ i τ P υ) (υ.unit.map (triangleBoundaryProjection σ)) composite

namespace OriginalTriangleBoundary

variable {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice C y ⟶ pointSlice C x}

theorem targetIsLocalization (σ : Edge.CompStruct f g h)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm (υ.unit.map (triangleBoundaryProjection σ)).edge) :=
  truncationUnit_map (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
    0 υ.unit υ.isLocalization

theorem sourceTruncated (B : OriginalTriangleBoundary σ τ P υ F) :
    IsTruncatedObject 0 (F.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) :=
  ((isLocalizationMorphism_iff_isIso_precompose_edge _ B.sourceUnit).1 B.sourceIsLocalization).1

theorem targetTruncated (σ : Edge.CompStruct f g h)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    IsTruncatedObject 0 ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) :=
  ((isLocalizationMorphism_iff_isIso_precompose_edge _ (υ.unit.map (triangleBoundaryProjection σ))).1
    (targetIsLocalization σ υ)).1

/-- The boundary in `Disc(C/x)`. -/
def discEdge (B : OriginalTriangleBoundary σ τ P υ F) :
    Edge (discreteVertex B.sourceTruncated) (discreteVertex (targetTruncated σ υ)) :=
  discreteEdge B.boundary B.sourceTruncated (targetTruncated σ υ)

theorem discEdge_map (B : OriginalTriangleBoundary σ τ P υ F) :
    (B.discEdge.map (truncatedObjects 0 (pointSlice C x)).ι).edge = B.boundary.edge :=
  discreteEdge_map B.boundary B.sourceTruncated (targetTruncated σ υ)

end OriginalTriangleBoundary

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction factors through the specified units when the actual
pullback carries the supplied source unit to a localization. -/
theorem exists_originalTriangleBoundary_of_unit
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (σ : Edge.CompStruct f g h) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f F)).edge)) :
    Nonempty (OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)) := by
  let Q := triangleBoundaryProjection σ
  let θ := originalSphereUnit τ (typedSlicePullback f F)
  obtain ⟨e⟩ := triangleBoundarySourceIso hC σ i τ P F hF
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom e.hom
  have hbIso : IsIso (HomotopyCategory.homMk b) := hb.symm ▸ inferInstanceAs (IsIso e.hom)
  obtain ⟨η, hη⟩ := exists_edge_of_homotopyCategory_hom (HomotopyCategory.homMk b ≫ HomotopyCategory.homMk θ)
  obtain ⟨α⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hη.symm
  have hη' := isLocalizationMorphism_of_equivalence_comp _ α hbIso hθ
  obtain ⟨δ, l, h₁, h₂, _⟩ := exists_reflectedUnitSquare (truncatedObjectProperty 0 _)
    η (υ.unit.map Q) hη' (OriginalTriangleBoundary.targetIsLocalization σ υ) (triangleBoundaryEdge σ i τ P υ)
  exact ⟨⟨b, hbIso, η, α, hη', δ, l, h₂.some, h₁.some⟩⟩

end Boundary

section Presentable

variable {C : SSet.{max (v + 1) w}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- In a presentable quasicategory, the actual associated pullback
carries the supplied source unit when it admits a right adjoint. -/
theorem exists_originalTriangleBoundary (hC : IsIndPresentableQuasicategory.{v,w} C)
    (hCart : IsCartesianFibration (arrowEndpoint C 1))
    (σ : Edge.CompStruct f g h) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    {G : pointSlice C x ⟶ pointSlice C y}
    (hAdj : IsQuasicategoryLeftAdjoint (typedSlicePullback f F) G) :
    Nonempty (OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)) := by
  apply exists_originalTriangleBoundary_of_unit hCart σ i τ P υ F hF
  exact map_zeroTruncationUnit (isPresentable_pointSlice hC y) (isPresentable_pointSlice hC x)
    (typedSlicePullback_isLeftExact hC hCart f F hF) hAdj _
    (truncationUnit_map (categorical_of_trivial (sphereSliceProjection_trivialKanFibrations g))
      0 τ.unit τ.isLocalization)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same original boundary in the discrete slice is invertible on a
supplied split triangle. Both inverse laws hold in that full subcategory. -/
theorem OriginalTriangleBoundary.splitInverse (hC : IsIndPresentableQuasicategory.{v,w} C)
    {g' : Edge y x} {σ : Edge.CompStruct f g' (Edge.id x)} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g') (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    {F : pointSlice C y ⟶ pointSlice C x}
    (B : OriginalTriangleBoundary σ τ P υ F) :
    Nonempty B.discEdge.InvStruct := by
  apply discreteBoundary_invStruct
  have hBefore := triangleBoundaryEdge_isIso σ i τ P υ
    (categorical_of_trivial (splitHemisphereRestriction_trivial hC σ i))
  have hAfter := isIso_reflectedUnitSquare (truncatedObjectProperty 0 _)
    B.sourceUnit (υ.unit.map (triangleBoundaryProjection σ)) (triangleBoundaryEdge σ i τ P υ)
    B.boundary B.sourceIsLocalization (OriginalTriangleBoundary.targetIsLocalization σ υ) hBefore
    ((HomotopyCategory.homMk_comp_homMk B.sourceTriangle).trans
      (HomotopyCategory.homMk_comp_homMk B.targetTriangle).symm)
  rw [Edge.ext B.discEdge_map]
  exact hAfter

end Presentable

end

end HigherToposTheory.RelativeHomotopyBoundary
