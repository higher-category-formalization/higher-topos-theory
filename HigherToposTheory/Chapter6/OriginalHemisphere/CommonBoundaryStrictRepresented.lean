module

public import HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryConeCharts
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryConeCharts
public import HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
public import HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
public import HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
public import HigherToposTheory.Chapter4.PointedMappingFibration
import all HigherToposTheory.Chapter4.PointedMappingFibration
public import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap

/-!
# The strict hemisphere restriction as a represented map

Projection from the actual iterated slice of the supplied triangle recovers
the chart image of the strict restriction, including its two endpoints.
-/

open CategoryTheory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen

attribute [local instance] quasicategory_simplicialOvercategory
local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

/-- A specified edge can be read back literally from a map of its point
representables. The construction prescribes the value at the identity
test before extending it by right Yoneda. -/
theorem exists_representedEdge_eq {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) :
    ∃ r : pointRepresentable a ⟶ pointRepresentable b, representedEdge r = e := by
  let d : Over.mk (pointClass a) ⟶ pointRepresentable b :=
    Over.homMk (SSet.const (overcategoryVertex e)) (pointProjection_edge e)
  have hR : rightFibrations (pointRepresentable b).hom :=
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  let r := pointOvercategoryYonedaMap (pointRepresentable b) hR a d
  refine ⟨r, ?_⟩
  have hI : actualPointOvercategoryIdentity a = SSet.const (overcategoryVertex (Edge.id a)) := by
    apply (simplicialOvercategoryHomEquiv (pointClass a) (Δ[0] : SSet.{u})).injective
    apply Subtype.ext
    rw [actualPointOvercategoryIdentity_evaluation,
      ← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    have h : SSet.yonedaEquiv.symm (Edge.id a).edge =
        (SSet.const a : (Δ[1] : SSet.{u}) ⟶ D) := by
      rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [h, SSet.comp_const]
  have hr := pointOvercategoryYonedaMap_identity (pointRepresentable b) hR a d
  change actualPointOvercategoryIdentity a ≫ r.left = SSet.const (overcategoryVertex e) at hr
  rw [hI, ← sectionOnIdentity, ← representedEdge_value] at hr
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  apply (cancel_epi joinPointIso.hom).1
  rw [← simplicialOvercategoryVertexEquiv_overcategoryVertex,
    ← simplicialOvercategoryVertexEquiv_overcategoryVertex]
  exact congrArg (fun v ↦ ((simplicialOvercategoryVertexEquiv (pointClass b)) v).val)
    (by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hr)

/-- The domain of the actual strict lower-hemisphere restriction as a
Kan object over the ordinary source base. -/
public def strictHemisphereSource {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Fibration p] [Fibration q] (i : ℕ) : KanSlice X :=
  ⟨Over.mk (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X), by
    let : Fibration (liftedSphereLastEvaluation p q i) := fibration_liftedSphereLastEvaluation p q i
    change Fibration (liftedSphereLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X)
    infer_instance⟩

/-- The codomain retains the prescribed upper image and the actual
last vertex of the equator. -/
public def strictHemisphereTarget {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Fibration p] [Fibration q] (i : ℕ) : KanSlice X :=
  ⟨Over.mk (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X), by
    let : Fibration (liftedEquatorOverLastEvaluation p q i) :=
      fibration_liftedEquatorOverLastEvaluation p q i
    change Fibration (liftedEquatorOverLastEvaluation p q i ≫ pointCotensorNatIso.hom.app X)
    infer_instance⟩

/-- The right side of the represented comparison can be realized in the
actual iterated slice with prescribed lifts of both chart vertices. When
read back in the original source slice it is the literal strict restriction
followed by the same source chart. -/
theorem exists_represented_strictHemisphereRestriction
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (i : ℕ)
    {a b : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (ha : (triangleBoundaryProjection σ).app _ a =
      CX.app _ ((coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice X))).symm
        (strictHemisphereSource p q i)))
    (hb : (triangleBoundaryProjection σ).app _ b =
      CX.app _ ((coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice X))).symm
        (strictHemisphereTarget p q i))) :
    ∃ r : pointRepresentable a ⟶ pointRepresentable b,
      ((representedEdge r).map (triangleBoundaryProjection σ)).edge =
        ((strictSliceEdge (A := strictHemisphereSource p q i)
          (B := strictHemisphereTarget p q i) (strictBoundaryRestriction p q i)).map CX).edge := by
  let Q := triangleBoundaryProjection σ
  let e := (strictSliceEdge (A := strictHemisphereSource p q i)
    (B := strictHemisphereTarget p q i) (strictBoundaryRestriction p q i)).map CX
  let e' := e.ofEq ha.symm hb.symm
  obtain ⟨k, hk⟩ := exists_edge_lift_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations σ) a b e'
  obtain ⟨r, hr⟩ := exists_representedEdge_eq k
  exact ⟨r, by rw [hr]; exact hk⟩

end
end HigherToposTheory.RelativeHomotopyBoundary
