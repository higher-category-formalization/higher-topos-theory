module

public import HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereBoundaryReflection

/-!
# Comparison of the incident maps of the original hemisphere boundary

Restrict the target hemisphere to the composite sphere and the next composite sphere to the
source hemisphere. These restrictions give the two maps adjacent to the original boundary
in the relative sequence of HTT Remark 6.5.1.5. Reflect the restrictions along the original
truncation units and compare all three maps in the literal discrete slice using one pair of
endpoint isomorphisms.
-/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.RelativeHomotopyBoundary

universe u

attribute [local instance] quasicategory_simplicialOvercategory

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice X y ⟶ pointSlice X x}

private noncomputable abbrev relativeUnit (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :=
  (triangleRelTruncEdge σ L.seq n).ofEq rfl
    (congrArg PointedVertex.obj (L.relObj_eq n).symm)

private noncomputable abbrev compositeUnit (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :=
  (triangleCompTruncEdge σ L.seq n).ofEq rfl
    (congrArg PointedVertex.obj (L.compObj_eq n).symm)

private noncomputable abbrev pullUnit (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :=
  (trianglePullTruncEdge σ L.seq n).ofEq rfl
    (congrArg PointedVertex.obj (L.pullObj_eq n).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem comp_reflection_i (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    homMk (relativeUnit L n) ≫ homMk (L.iMap n).edge =
      triangleRawI σ L.seq n ≫ homMk (compositeUnit L n) := by
  rw [eqToHom_comp_homMk_ofEq, eqToHom_comp_homMk_ofEq]
  have h := congrArg (· ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n).symm))
    (L.iMap_truncation_square n)
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
private theorem comp_reflection_j (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    homMk (compositeUnit L n) ≫ homMk (L.jMap n).edge =
      triangleRawJ σ L.seq n ≫ homMk (pullUnit L n) := by
  rw [eqToHom_comp_homMk_ofEq, eqToHom_comp_homMk_ofEq]
  have h := congrArg (· ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq n).symm))
    (L.jMap_truncation_square n)
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The raw incident squares reflect through the original hemisphere units and the same
endpoint comparison edges as the boundary. The two resulting comparisons are in the actual
discrete slice. The composite terms use the sphere representatives of the given sequence. -/
private theorem OriginalTriangleBoundary.exists_incidentMaps_compare_disc_of_raw
    (B : OriginalTriangleBoundary σ τ P υ F) (L : RelativeHomotopyTriangleSequence σ)
    (s : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (triangleRawPullVertex σ L.seq (i + 1)))
    (t : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation))
      (triangleRawRelVertex σ L.seq i))
    (s' : Edge (F.app _ ((sphereSliceProjection g).app _ τ.object)) (L.pullObj (i + 1)).obj)
    (t' : Edge ((triangleBoundaryProjection σ).app _ υ.object) (L.relObj i).obj)
    (hs' : homMk B.sourceUnit ≫ homMk s' = homMk s ≫ homMk (pullUnit L (i + 1)))
    (ht' : homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
      homMk t ≫ homMk (relativeUnit L i))
    (ri : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation))
      (triangleRawCompVertex σ L.seq i))
    (rj : Edge (triangleRawCompVertex σ L.seq (i + 1))
      ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation)))
    (hri : homMk ri = homMk t ≫ triangleRawI σ L.seq i)
    (hrj : homMk rj ≫ homMk s = triangleRawJ σ L.seq (i + 1)) :
    letI : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (I₀ : Edge ((triangleBoundaryProjection σ).app _ υ.object) (L.compObj i).obj)
      (J₀ : Edge (L.compObj (i + 1)).obj (F.app _ ((sphereSliceProjection g).app _ τ.object))),
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk I₀ =
        homMk ri ≫ homMk (compositeUnit L i) ∧
      homMk (compositeUnit L (i + 1)) ≫ homMk J₀ = homMk rj ≫ homMk B.sourceUnit ∧
      homMk (discreteEdge I₀ (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_comp i)) =
        homMk (discreteEdge t' (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_rel i)) ≫
          homMk (discreteEdge (L.iMap i).edge (L.isTruncatedObject_rel i) (L.isTruncatedObject_comp i)) ∧
      homMk (discreteEdge J₀ (L.isTruncatedObject_comp (i + 1)) B.sourceTruncated) ≫
        homMk (discreteEdge s' B.sourceTruncated (L.isTruncatedObject_pull (i + 1))) =
          homMk (discreteEdge (L.jMap (i + 1)).edge (L.isTruncatedObject_comp (i + 1))
            (L.isTruncatedObject_pull (i + 1))) := by
  let : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let η := υ.unit.map (triangleBoundaryProjection σ)
  let D := truncatedObjectProperty 0 (pointSlice X x)
  have hiLoc : IsLocalizationMorphism D (SSet.yonedaEquiv.symm (compositeUnit L i).edge) :=
    isLocalizationMorphism_triangleCompTruncEdge σ L.seq i
  have hjLoc : IsLocalizationMorphism D (SSet.yonedaEquiv.symm (compositeUnit L (i + 1)).edge) :=
    isLocalizationMorphism_triangleCompTruncEdge σ L.seq (i + 1)
  obtain ⟨I₀, _, hi₁, hi₂, _⟩ :=
    exists_reflectedUnitSquare D η (compositeUnit L i) (OriginalTriangleBoundary.targetIsLocalization σ υ) hiLoc ri
  obtain ⟨J₀, _, hj₁, hj₂, _⟩ :=
    exists_reflectedUnitSquare D (compositeUnit L (i + 1)) B.sourceUnit hjLoc B.sourceIsLocalization rj
  have hI₀ := (HomotopyCategory.homMk_comp_homMk hi₂.some).trans
    (HomotopyCategory.homMk_comp_homMk hi₁.some).symm
  have hJ₀ := (HomotopyCategory.homMk_comp_homMk hj₂.some).trans
    (HomotopyCategory.homMk_comp_homMk hj₁.some).symm
  have hI : homMk I₀ = homMk t' ≫ homMk (L.iMap i).edge := by
    apply (bijective_precompose_localizationUnit D η (OriginalTriangleBoundary.targetIsLocalization σ υ)
      (L.isTruncatedObject_comp i)).1
    change homMk η ≫ homMk I₀ = homMk η ≫ (homMk t' ≫ homMk (L.iMap i).edge)
    rw [hI₀, ← Category.assoc, ht', Category.assoc, comp_reflection_i, ← Category.assoc, hri]
  have hJ : homMk J₀ ≫ homMk s' = homMk (L.jMap (i + 1)).edge := by
    apply (bijective_precompose_localizationUnit D (compositeUnit L (i + 1)) hjLoc
      (L.isTruncatedObject_pull (i + 1))).1
    change homMk (compositeUnit L (i + 1)) ≫ (homMk J₀ ≫ homMk s') =
      homMk (compositeUnit L (i + 1)) ≫ homMk (L.jMap (i + 1)).edge
    rw [← Category.assoc, hJ₀, Category.assoc, hs', ← Category.assoc, hrj, comp_reflection_j]
  have hdId {a : (pointSlice X x) _⦋0⦌} (ha : IsTruncatedObject 0 a) :
      homMk (discreteEdge (Edge.id a) ha ha) = 𝟙 _ := by
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι D).ordinary
    apply ff.map_injective
    let J := mapHomotopyCategory (truncatedObjects 0 (pointSlice X x)).ι
    change J.map (homMk (discreteEdge (Edge.id a) ha ha)) = J.map (𝟙 _)
    rw [J.map_id, mapHomotopyCategory_map_homMk,
      Edge.ext (discreteEdge_map (Edge.id a) ha ha)]
    change homMk (Edge.id a) = 𝟙 (HomotopyCategory.mk a)
    exact HomotopyCategory.homMk_id a
  refine ⟨I₀, J₀, hI₀, hJ₀, ?_, ?_⟩
  · have e := discreteEdge_square_of_ambient (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_comp i)
      (L.isTruncatedObject_rel i) (L.isTruncatedObject_comp i)
      I₀ (L.iMap i).edge t' (Edge.id _) (by simpa only [HomotopyCategory.homMk_id, Category.comp_id] using hI)
    simpa only [hdId, Category.comp_id] using e
  · have e := discreteEdge_square_of_ambient (L.isTruncatedObject_comp (i + 1)) B.sourceTruncated
      (L.isTruncatedObject_comp (i + 1)) (L.isTruncatedObject_pull (i + 1))
      J₀ (L.jMap (i + 1)).edge (Edge.id _) s'
        (by simpa only [HomotopyCategory.homMk_id, Category.id_comp] using hJ)
    simpa only [hdId, Category.id_comp] using e

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- The original hemisphere boundary and both incident maps agree with the geometric
relative sequence under the same endpoint comparisons. The incoming map is the reflected
restriction through the source hemisphere model. The outgoing map is the reflected
restriction from the target hemisphere model. A represented constant lower lift maps to
the sequence source point by the same source isomorphism. -/
public theorem OriginalTriangleBoundary.exists_compare_δMap_and_incidentMaps_disc
    (B : OriginalTriangleBoundary σ τ P υ F) (L : RelativeHomotopyTriangleSequence σ) :
    letI : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let hS := B.sourceTruncated
    let hT := OriginalTriangleBoundary.targetTruncated σ υ
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∃ (s' : Edge (F.app _ ((sphereSliceProjection g).app _ τ.object)) (L.pullObj (i + 1)).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app _ υ.object) (L.relObj i).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ a₀))
      (C : RelativeHomotopyDeltaComparison.TriangleHemisphereCharts σ L.seq i P υ)
      (outgoing : Edge ((triangleBoundaryProjection σ).app _ υ.object) (L.compObj i).obj)
      (incoming : Edge (L.compObj (i + 1)).obj (F.app _ ((sphereSliceProjection g).app _ τ.object))),
      let sD := discreteEdge s' hS (L.isTruncatedObject_pull (i + 1))
      let tD := discreteEdge t' hT (L.isTruncatedObject_rel i)
      IsIso (homMk sD) ∧ IsIso (homMk tD) ∧
      homMk B.discEdge ≫ homMk tD = homMk sD ≫
        homMk (discreteEdge (L.δMap i).edge (L.isTruncatedObject_pull (i + 1)) (L.isTruncatedObject_rel i)) ∧
      homMk (discreteEdge outgoing hT (L.isTruncatedObject_comp i)) =
        homMk tD ≫ homMk (discreteEdge (L.iMap i).edge
          (L.isTruncatedObject_rel i) (L.isTruncatedObject_comp i)) ∧
      homMk (discreteEdge incoming (L.isTruncatedObject_comp (i + 1)) hS) ≫ homMk sD =
        homMk (discreteEdge (L.jMap (i + 1)).edge
          (L.isTruncatedObject_comp (i + 1)) (L.isTruncatedObject_pull (i + 1))) ∧
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk outgoing =
        C.outgoing ≫ homMk (triangleCompTruncEdge σ L.seq i) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq i).symm) ∧
      (homMk (triangleCompTruncEdge σ L.seq (i + 1)) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq (i + 1)).symm)) ≫
        homMk incoming = C.incoming ≫ homMk B.sourceUnit ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj i).point ∧
      (∀ m : pointRepresentable a₀ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        (m ≫ nativeBoundarySourceComparison (triangleEdgeInSlice σ) i τ P).left =
          (pointRepresentable a₀).hom ≫ (nativeBaseIso (triangleEdgeInSlice σ)).hom ≫
            hemisphereSourcePoint (triangleEdgeInSlice σ) i →
        eId.hom ≫ homMk ((representedEdge m).map (triangleBoundaryProjection σ)) ≫
            homMk B.sourceUnit ≫ homMk s' =
          homMk (L.pullObj (i + 1)).point) := by
  let : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨s, t, s', t', eId, C, _, _, hsIso, htIso, hsUnit, htUnit, hδ, hPt, hIraw, hJraw, hSrcPoint⟩ :=
    B.exists_compare_δMap_with_incident L
  obtain ⟨ri, hri⟩ := exists_edge_of_homotopyCategory_hom C.outgoing
  obtain ⟨rj, hrj⟩ := exists_edge_of_homotopyCategory_hom C.incoming
  have hsUnit' : homMk B.sourceUnit ≫ homMk s' = homMk s ≫ homMk (pullUnit L (i + 1)) := by
    simpa only [eqToHom_comp_homMk_ofEq] using hsUnit
  have htUnit' : homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
      homMk t ≫ homMk (relativeUnit L i) := by
    simpa only [eqToHom_comp_homMk_ofEq] using htUnit
  obtain ⟨I₀, J₀, hI₀, hJ₀, hI, hJ⟩ :=
    B.exists_incidentMaps_compare_disc_of_raw L s t s' t' hsUnit' htUnit' ri rj (hri.trans hIraw) (by rw [hrj]; exact hJraw)
  let hS := B.sourceTruncated
  let hT := OriginalTriangleBoundary.targetTruncated σ υ
  let hP := L.isTruncatedObject_pull (i + 1)
  let hR := L.isTruncatedObject_rel i
  refine ⟨s', t', eId, C, I₀, J₀, discreteEdge_isIso_of_ambient s' hS hP hsIso,
    discreteEdge_isIso_of_ambient t' hT hR htIso,
    discreteEdge_square_of_ambient hS hT hP hR B.boundary (L.δMap i).edge s' t' hδ, hI, hJ, ?_, ?_, hPt, hSrcPoint⟩
  · simpa only [hri, compositeUnit, eqToHom_comp_homMk_ofEq] using hI₀
  · simpa only [hrj, compositeUnit, eqToHom_comp_homMk_ofEq] using hJ₀

end HigherToposTheory.RelativeHomotopyBoundary
