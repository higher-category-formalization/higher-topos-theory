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

/-!
# The original sphere group and the Cartesian product comparison

For HTT 6.5.1.5 we pull the sphere group back along the given slice functor
and identify its unit. The split prism expresses the evaluated product square
as a composite in the arrow category. This lets the naturality proof cancel
the chosen Cartesian lift in the pullback correspondence.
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

/-! ### Section 1: Monoidal pullback and canonical pulled-back sphere `GrpObj` on the original source -/

section OriginalSourceGroupObject

/-- For any `SphereTruncation b (n + 1)`, the vertex `overcategoryVertex τ.evaluation` coincides
literally with `cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex (n + 1))`. -/
theorem overcategoryVertex_sphereTruncation_eq_cotensorEvaluation
    {D : SSet.{u}} {b : D _⦋0⦌} {n : ℕ} (τ : SphereTruncation b (n + 1)) :
    overcategoryVertex τ.evaluation =
      cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex (n + 1)) := by
  apply (simplicialOvercategoryVertexEquiv (pointClass b)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, cotensorEvaluation, coneSliceVertex,
    Equiv.apply_symm_apply, τ.evaluation_eq, sphereEvaluationEdge, ← Category.assoc]
  exact congrArg (· ≫ _) (Iso.hom_inv_id_assoc _ _)

/-- In any ∞-topos `X`, `mapHomotopyCategory (sphereSliceProjection g)` preserves finite products. -/
theorem preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {y z : X _⦋0⦌} (g : Edge y z) :
    PreservesFiniteProducts (mapHomotopyCategory (sphereSliceProjection g)) := by
  have hXz := isInfinityTopos_simplicialOvercategory hX z
  have hXzg := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex g)
  have hCat : categoricalEquivalences (sphereSliceProjection g) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ sphereSliceProjection_trivialKanFibrations g)
  refine preservesFiniteProducts_mapHomotopyCategory (sphereSliceProjection g) fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, hlim⟩ := hXzg.connectivityAmbient.exists_isLimitDiagram (nerve (Discrete A)) d
  exact ⟨q, hq, hlim, (isLimitDiagram_comp_iff_of_categoricalEquivalences hCat q).2 hlim⟩

/-- In any ∞-topos `X`, `mapHomotopyCategory (typedSlicePullback f F)` preserves finite products. -/
theorem preservesFiniteProducts_mapHomotopyCategory_typedSlicePullback
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} (f : Edge x y)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    PreservesFiniteProducts (mapHomotopyCategory (typedSlicePullback f F)) := by
  have hXy := isInfinityTopos_simplicialOvercategory hX y
  refine preservesFiniteProducts_mapHomotopyCategory (typedSlicePullback f F) fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, hlim⟩ := hXy.connectivityAmbient.exists_isLimitDiagram (nerve (Discrete A)) d
  exact ⟨q, hq, hlim,
    typedSlicePullback_preservesLimits hX.connectivityAmbient.isCartesianFibration f F hF q hlim⟩

/-- The composite functor `sphereSliceProjection g ≫ typedSlicePullback f F` preserves finite
products on homotopy categories. -/
theorem preservesFiniteProducts_mapHomotopyCategory_spherePullback
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} (f : Edge x y) (g : Edge y z)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    PreservesFiniteProducts (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)) := by
  have hXz := isInfinityTopos_simplicialOvercategory hX z
  have hXzg := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex g)
  have hCat : categoricalEquivalences (sphereSliceProjection g) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ sphereSliceProjection_trivialKanFibrations g)
  refine preservesFiniteProducts_mapHomotopyCategory
    (sphereSliceProjection g ≫ typedSlicePullback f F) fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, hlim⟩ := hXzg.connectivityAmbient.exists_isLimitDiagram (nerve (Discrete A)) d
  have hlim₁ : IsLimitDiagram (q ≫ sphereSliceProjection g) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hCat q).2 hlim
  have hlim₂ : IsLimitDiagram ((q ≫ sphereSliceProjection g) ≫ typedSlicePullback f F) :=
    typedSlicePullback_preservesLimits hX.connectivityAmbient.isCartesianFibration f F hF _ hlim₁
  exact ⟨q, hq, hlim, by simpa only [Category.assoc] using hlim₂⟩

/-- Transport a `GrpObj` along an equality of vertices in a quasicategory. -/
@[instance_reducible]
private def grpObjOfEq {D : SSet.{u}} [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory]
    {a b : D _⦋0⦌} (hab : a = b) (G : GrpObj (HomotopyCategory.mk a)) :
    GrpObj (HomotopyCategory.mk b) :=
  hab ▸ G

private theorem homMk_ofEq_unit {D : SSet.{u}} [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory]
    {t a b : D _⦋0⦌} (hab : a = b) [G : GrpObj (HomotopyCategory.mk a)]
    (e : Edge t a) (he : homMk e = toUnit (HomotopyCategory.mk t) ≫ η[HomotopyCategory.mk a]) :
    letI := grpObjOfEq hab G
    homMk (e.ofEq rfl hab) = toUnit (HomotopyCategory.mk t) ≫ η[HomotopyCategory.mk b] := by
  subst hab
  exact he

/-- Canonical sphere evaluation `GrpObj` on `overcategoryVertex τ.evaluation` in
`ho(pointSlice (pointSlice X z) (overcategoryVertex g))`. -/
@[instance_reducible]
def sphereTruncationEvalGrpObj {X : SSet.{u + 1}} [X.Quasicategory]
    {y z : X _⦋0⦌} {g : Edge y z}
    [CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory]
    (τ : SphereTruncation (overcategoryVertex g) 1) :
    GrpObj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)) :=
  grpObjOfEq (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
    (sphereEvaluationGrpObj (n := 0) τ.cone_restrict τ.isLimit)

/-- Unique canonical `GrpObj` on `τ.object` in `ho(pointSlice (pointSlice X z) (overcategoryVertex g))`
for which `homMk τ.unit` is a monoid homomorphism (`#3653`). -/
theorem existsUnique_grpObj_sphereTruncation
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {y z : X _⦋0⦌} {g : Edge y z}
    [CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory]
    (τ : SphereTruncation (overcategoryVertex g) 1) :
    letI := sphereTruncationEvalGrpObj τ
    ∃! G : GrpObj (HomotopyCategory.mk τ.object), letI := G; IsMonHom (homMk τ.unit) := by
  let _ := sphereTruncationEvalGrpObj τ
  have hXz := isInfinityTopos_simplicialOvercategory hX z
  have hXzg := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex g)
  exact hXzg.existsUnique_grpObj_zeroTruncation τ.isLocalization

/-- The canonical pulled-back `GrpObj` structure on
`F_x((sphereSliceProjection g)(overcategoryVertex τ.evaluation))` in `ho(pointSlice X x)`. -/
@[instance_reducible]
def originalSourceEvalGrpObj {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    (τ : SphereTruncation (overcategoryVertex g) 1)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory] :
    GrpObj (HomotopyCategory.mk
      ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
  have hXz := isInfinityTopos_simplicialOvercategory hX z
  have hXzg := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex g)
  letI : HasFiniteProducts
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory :=
    hXzg.hasFiniteProducts_homotopyCategory
  letI : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  letI : PreservesFiniteProducts
      (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)) :=
    preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF
  letI : (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  letI : GrpObj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)) :=
    sphereTruncationEvalGrpObj τ
  (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)).grpObjObj
    (G := HomotopyCategory.mk (overcategoryVertex τ.evaluation))

/-- The canonical pulled-back `GrpObj` structure on the original source object
`F_x((sphereSliceProjection g)(τ.object))` in `ho(pointSlice X x)`, uniquely characterized by
`IsMonHom (homMk (originalSphereUnit τ (typedSlicePullback f F)))`. -/
theorem existsUnique_originalSourceGrpObj
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    (τ : SphereTruncation (overcategoryVertex g) 1)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (RelativeHomotopyBoundary.pointSlice X x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f F)).edge))
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory] :
    letI := originalSourceEvalGrpObj hX (f := f) τ F hF
    ∃! G : GrpObj (HomotopyCategory.mk
        ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))),
      letI := G
      IsMonHom (homMk (originalSphereUnit τ (typedSlicePullback f F))) := by
  let _ := originalSourceEvalGrpObj hX (f := f) τ F hF
  exact (isInfinityTopos_simplicialOvercategory hX x).existsUnique_grpObj_zeroTruncation hθ

set_option backward.isDefEq.respectTransparency false in
/-- The canonical pulled-back `GrpObj` on `F_x((sphereSliceProjection g)(τ.object))` in
`ho(pointSlice X x)` obtained directly from `existsUnique_originalSourceGrpObj`, together with
its `IsMonHom` characterization and constant-cone unit equation. -/
theorem originalSourceGrpObj_unit_eq
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z}
    (τ : SphereTruncation (overcategoryVertex g) 1)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [G : GrpObj (HomotopyCategory.mk
      ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)))]
    (hUnitMon : letI := originalSourceEvalGrpObj hX (f := f) τ F hF
      IsMonHom (homMk (originalSphereUnit τ (typedSlicePullback f F))))
    {κ : simplicialJoin (Δ[1] : SSet.{u + 1}) (Equator 1) ⟶ RelativeHomotopyBoundary.pointSlice X z}
    (hκ : IsConstantConeMorphism (overcategoryVertex g) τ.cone κ) :
    let c : Edge (overcategoryVertex (Edge.id (overcategoryVertex g)))
        (overcategoryVertex τ.evaluation) :=
      (hκ.constantPoint (boundaryLastVertex 1)).ofEq rfl
        (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
    let eF : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk ((sphereSliceProjection g ≫ typedSlicePullback f F).app (op ⦋0⦌)
          (overcategoryVertex (Edge.id (overcategoryVertex g)))) := by
      have hFin1 : IsFinal (RelativeHomotopyBoundary.pointSlice X x) (overcategoryVertex (Edge.id x)) :=
        isFinal_overcategoryVertex_id x
      letI : PreservesFiniteProducts
          (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)) :=
        preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF
      have t1 := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin1).isTerminal_homotopyCategory.some
      have tG := ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_overcategoryVertex_id (overcategoryVertex g))).isTerminal_homotopyCategory.some
      have t2 : IsTerminal ((mapHomotopyCategory
          (sphereSliceProjection g ≫ typedSlicePullback f F)).obj
          (HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex g))))) :=
        let hLim := isLimitOfPreserves
          (mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)) tG
        IsTerminal.ofUniqueHom
          (fun Z ↦ hLim.lift (Cone.mk Z ⟨fun j ↦ j.as.elim, fun {j} _ _ ↦ j.as.elim⟩))
          (fun Z m ↦ hLim.uniq (Cone.mk Z ⟨fun j ↦ j.as.elim, fun {j} _ _ ↦ j.as.elim⟩) m
            (fun j ↦ j.as.elim))
      exact t1.uniqueUpToIso t2
    eF.hom ≫
      homMk (c.map (sphereSliceProjection g ≫ typedSlicePullback f F)) ≫
      homMk (originalSphereUnit τ (typedSlicePullback f F)) =
      toUnit (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) ≫
        η[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] := by
  intro c eF
  have hXz := isInfinityTopos_simplicialOvercategory hX z
  have hXzg := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex g)
  let _ : HasFiniteProducts
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory :=
    hXzg.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let Φ := mapHomotopyCategory (sphereSliceProjection g ≫ typedSlicePullback f F)
  let _ : PreservesFiniteProducts Φ :=
    preservesFiniteProducts_mapHomotopyCategory_spherePullback hX f g F hF
  let _ : Φ.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Φ
  let _ : GrpObj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)) :=
    sphereTruncationEvalGrpObj τ
  let _ : GrpObj (HomotopyCategory.mk
      ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
    originalSourceEvalGrpObj hX (f := f) τ F hF
  have hcEq : homMk c = toUnit _ ≫ η[HomotopyCategory.mk (overcategoryVertex τ.evaluation)] := by
    let _ := sphereEvaluationGrpObj (n := 0) τ.cone_restrict τ.isLimit
    exact homMk_ofEq_unit (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ).symm
      (hκ.constantPoint (boundaryLastVertex 1)) (homMk_constantPoint_eq (n := 0) hκ τ.isLimit)
  have hMapC : homMk (c.map (sphereSliceProjection g ≫ typedSlicePullback f F)) = Φ.map (homMk c) :=
    (mapHomotopyCategory_map_homMk _ c).symm
  rw [hMapC, hcEq, Φ.map_comp]
  have hOne : Φ.map η[HomotopyCategory.mk (overcategoryVertex τ.evaluation)] =
      inv (Functor.LaxMonoidal.ε Φ) ≫
        η[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))] := by
    rw [IsIso.eq_inv_comp]
    rfl
  rw [Category.assoc (Φ.map (toUnit _)), hOne, Category.assoc, hUnitMon.one_hom,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact toUnit_unique _ _

end OriginalSourceGroupObject

/-! ### Section 2: Fixed Cartesian source comparison, naturality, and `IsMonHom` -/

section FixedCartesianComparison

/-- Public characterization of the fixed Cartesian source comparison on an
`OriginalTriangleBoundary`: `B.comparison` is realized by an `OriginalCartesianSourceClass`
triangle over `stdSimplex.σ 0 ≫ edgeSimplex f` comparing `originalProductCartesianSquare σ P`
with the component of the pullback cylinder `H` at `(sphereSliceProjection g)(overcategoryVertex τ.evaluation)`. -/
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

/-- Existence of an `OriginalTriangleBoundary` with `IsCartesianSourceComparison` in any ∞-topos
for any associated right pullback `(F, H, hH)`. -/
theorem exists_originalTriangleBoundary_isCartesianSourceComparison
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (H : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion)
    (hH : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ H.hom)) :
    ∃ B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F),
      IsCartesianSourceComparison σ τ P F H B := by
  have hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F :=
    ⟨H, hH⟩
  obtain ⟨B₀⟩ := hX.exists_originalTriangleBoundary_of_isAssociatedRight σ i τ P υ F hF
  obtain ⟨T, B, hB⟩ := exists_originalTriangleBoundary_with_cartesianSource σ P
    hX.connectivityAmbient.isCartesianFibration F H hH B₀.originalSphereUnit_isLocalization
  exact ⟨B, T, congrArg homMk hB⟩

/-- Uniqueness of the comparison class `homMk B.comparison` for `IsCartesianSourceComparison`. -/
theorem isCartesianSourceComparison_homMk_eq
    {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    {H : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion}
    (hH : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ H.hom))
    {B₁ B₂ : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)}
    (h₁ : IsCartesianSourceComparison σ τ P F H B₁)
    (h₂ : IsCartesianSourceComparison σ τ P F H B₂) :
    homMk B₁.comparison = homMk B₂.comparison := by
  obtain ⟨T₁, hT₁⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  rw [hT₁, hT₂]
  exact OriginalCartesianSourceClass.edge_homMk_eq hC f F H hH T₁ T₂

/-! #### Simplicial prism factoring `evaluatedProductCartesianSquare` through `arrowsOfOverEdge` -/

/-- Swap isomorphism on `twoPoints = Δ[0] ⨿ Δ[0]`. -/
private def twoPointsSwap :
    ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ≅ ((Δ[0] : SSet.{u}) ⨿ Δ[0]) where
  hom := coprod.desc coprod.inr coprod.inl
  inv := coprod.desc coprod.inr coprod.inl
  hom_inv_id := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, coprod.inr_desc, Category.comp_id])
    (by rw [coprod.inr_desc_assoc, coprod.inl_desc, Category.comp_id])
  inv_hom_id := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, coprod.inr_desc, Category.comp_id])
    (by rw [coprod.inr_desc_assoc, coprod.inl_desc, Category.comp_id])

/-- The second projection edge `P.apex ⟶ a` of an `EvaluatedProduct a b` (along `coprod.inl`). -/
private def evaluatedProductFst {D : SSet.{u}} {a b : D _⦋0⦌} (P : EvaluatedProduct a b) :
    Edge P.apex a :=
  let mapE : (Δ[1] : SSet.{u}) ⟶ D :=
    limitEvaluationEdge (coprod.inl : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) ≫ P.cone
  have hSrc : D.δ 1 (SSet.yonedaEquiv mapE) = P.apex := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ limitEvaluationEdge
        (coprod.inl : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) =
      stdSimplex.δ (1 : Fin 2) ≫ limitEvaluationEdge
        (coprod.inr : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) := by
      unfold limitEvaluationEdge
      have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, ← Category.assoc, hInl, simplicialJoinInl_naturality,
        simplicialJoinInl_naturality]
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [mapE]
    rw [← Category.assoc, h0, Category.assoc, ← P.evaluation_eq,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact P.evaluation.src_eq
  have hTgt : D.δ 0 (SSet.yonedaEquiv mapE) = a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [mapE]
    rw [← Category.assoc, pointJoinVertexEdge_target, Category.assoc, P.cone_restrict,
      coprod.inl_desc, SSet.yonedaEquiv_const]
  ⟨SSet.yonedaEquiv mapE, hSrc, hTgt⟩

private theorem evaluatedProductFst_eq {D : SSet.{u}} {a b : D _⦋0⦌} (P : EvaluatedProduct a b) :
    SSet.yonedaEquiv.symm (evaluatedProductFst P).edge =
      limitEvaluationEdge (coprod.inl : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⨿ Δ[0]) ≫ P.cone :=
  Equiv.symm_apply_apply _ _

/-- Convert any `EvaluatedProduct w (overcategoryVertex e)` in `pointSlice D b` into a
`SliceProdCone e w` with the EXACT SAME `ev₁` vertex (`overcategoryVertex P_cone.ev₁ = overcategoryVertex P.evaluation`)! -/
private def evaluatedProductToSliceProdCone {X : SSet.{u + 1}} [X.Quasicategory]
    {a b : X _⦋0⦌} {e : Edge a b} {w : (RelativeHomotopyBoundary.pointSlice X b) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex e)) : SliceProdCone e w := by
  let q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ RelativeHomotopyBoundary.pointSlice X b :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ twoPointsSwap.hom) ≫ P.cone
  have hBase : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const (overcategoryVertex e)) (SSet.const w) := by
    dsimp only [q]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, P.cone_restrict]
    apply coprod.hom_ext
    · rw [coprod.inl_desc, ← Category.assoc, twoPointsSwap, coprod.inl_desc, coprod.inr_desc]
    · rw [coprod.inr_desc, ← Category.assoc, twoPointsSwap, coprod.inr_desc, coprod.inl_desc]
  have hLim : IsLimitDiagram q := (isLimitDiagram_iff_of_iso twoPointsSwap P.cone).1 P.isLimit
  have hApex : P.apex = SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q) := by
    dsimp only [q]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hSrc := P.evaluation.src_eq.symm
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv P.evaluation.edge, P.evaluation_eq,
      ← stdSimplex.yonedaEquiv_δ_comp, limitEvaluationEdge, ← Category.assoc, ← Category.assoc,
      hInl, simplicialJoinInl_naturality, Category.id_comp] at hSrc
    exact hSrc
  have hEv1 : SSet.yonedaEquiv.symm (P.evaluation.ofEq hApex rfl).edge =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q := by
    change SSet.yonedaEquiv.symm P.evaluation.edge = _
    rw [P.evaluation_eq, limitEvaluationEdge]
    dsimp only [q]
    rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
      prod_comp, Category.id_comp, twoPointsSwap, coprod.inl_desc]
  have hEv2 : SSet.yonedaEquiv.symm ((evaluatedProductFst P).ofEq hApex rfl).edge =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q := by
    change SSet.yonedaEquiv.symm (evaluatedProductFst P).edge = _
    rw [evaluatedProductFst_eq, limitEvaluationEdge]
    dsimp only [q]
    rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
      prod_comp, Category.id_comp, twoPointsSwap, coprod.inr_desc]
  exact ⟨q, hBase, hLim, P.evaluation.ofEq hApex rfl, (evaluatedProductFst P).ofEq hApex rfl, hEv1, hEv2⟩

private theorem overcategoryVertex_evaluatedProductToSliceProdCone_ev₁
    {X : SSet.{u + 1}} [X.Quasicategory] {a b : X _⦋0⦌} {e : Edge a b}
    {w : (RelativeHomotopyBoundary.pointSlice X b) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex e)) :
    overcategoryVertex (evaluatedProductToSliceProdCone P).ev₁ =
      overcategoryVertex P.evaluation := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  rfl

/-- Cast `evaluatedProductToSliceProdCone P` to a `SliceProdCone e (cotensorEvaluation τ.cone ...)`
along `overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ`, keeping the exact same `ev₁`
vertex (`overcategoryVertex P.evaluation`). -/
private def evaluatedProductToCotensorSliceProdCone {D : SSet.{u + 1}} [D.Quasicategory]
    {a b : D _⦋0⦌} {e : Edge a b} (τ : SphereTruncation b 1)
    (P : BoundarySourceProduct e τ) :
    SliceProdCone e (cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex 1)) :=
  overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ ▸
    evaluatedProductToSliceProdCone P

private theorem overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁
    {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌} {e : Edge a b}
    (τ : SphereTruncation b 1) (P : BoundarySourceProduct e τ) :
    overcategoryVertex (evaluatedProductToCotensorSliceProdCone τ P).ev₁ =
      overcategoryVertex P.evaluation := by
  have hAux : ∀ {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌} (hw : w₁ = w₂)
      (Q : SliceProdCone e w₁), overcategoryVertex (hw ▸ Q : SliceProdCone e w₂).ev₁ =
      overcategoryVertex Q.ev₁ := by
    rintro w₁ _ rfl Q; rfl
  exact (hAux (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    (evaluatedProductToSliceProdCone P)).trans
    (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P)

private theorem evaluatedProductToCotensorSliceProdCone_ev₂_edge
    {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌} {e : Edge a b}
    (τ : SphereTruncation b 1) (P : BoundarySourceProduct e τ) :
    (evaluatedProductToCotensorSliceProdCone τ P).ev₂.edge = (evaluatedProductFst P).edge := by
  have hAux : ∀ {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌} (hw : w₁ = w₂)
      (Q : SliceProdCone e w₁), (hw ▸ Q : SliceProdCone e w₂).ev₂.edge = Q.ev₂.edge := by
    rintro w₁ _ rfl Q; rfl
  exact hAux (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    (evaluatedProductToSliceProdCone P)

/-- The monotone map `φ : Δ[2] ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1]` sending `(i, j) ↦ (decide (2 ≤ i + j), j)`,
splitting any square `q : Δ[1] ⊗ Δ[1] ⟶ C` into the composite of its lower triangle (over `e`)
and its upper triangle (over `id_target`). -/
private def squareSplitPrism : ((Δ[2] : SSet.{u}) ⊗ Δ[1]) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) where
  app n := TypeCat.ofHom fun (p : ((Δ[2] : SSet.{u}) ⊗ Δ[1]).obj n) ↦
    let α := stdSimplex.asOrderHom p.1
    let β := stdSimplex.asOrderHom p.2
    (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k ↦ if 2 ≤ (α k).val + (β k).val then (1 : Fin 2) else 0,
        fun i j hij ↦ by
          have hα : (α i).val ≤ (α j).val := α.monotone hij
          have hβ : (β i).val ≤ (β j).val := β.monotone hij
          dsimp only
          split_ifs with h1 h2 h2
          · exact le_rfl
          · omega
          · exact Fin.zero_le _
          · exact le_rfl⟩), p.2)
  naturality _ _ _ := by
    ext ⟨p1, p2⟩
    refine Prod.ext ?_ rfl
    apply stdSimplex.ext; intro k; rfl

private theorem squareSplitPrism_d1 :
    (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ squareSplitPrism.{u} =
      𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]) := by
  apply CartesianMonoidalCategory.hom_ext
  · ext n ⟨p1, p2⟩
    apply stdSimplex.ext; intro k
    change (if 2 ≤ ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom p1 k)).val +
        (stdSimplex.asOrderHom p2 k).val then (1 : Fin 2) else 0) =
      stdSimplex.asOrderHom p1 k
    generalize stdSimplex.asOrderHom p1 k = a
    generalize stdSimplex.asOrderHom p2 k = b
    fin_cases a <;> fin_cases b <;> rfl
  · ext n ⟨p1, p2⟩; rfl

private theorem hom_ext_stdSimplex_one {A : SSet.{u}} {f g : A ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ v : A _⦋0⦌, (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) ≫ f = SSet.const v ≫ g) :
    f = g := by
  ext n x
  apply stdSimplex.ext; intro k
  let c : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop k
  have hv := congrArg (fun m ↦ stdSimplex.asOrderHom (SSet.yonedaEquiv m) 0) (h (A.map c.op x))
  have hf : stdSimplex.asOrderHom
        (SSet.yonedaEquiv ((SSet.const (A.map c.op x) : (Δ[0] : SSet.{u}) ⟶ A) ≫ f)) 0 =
      stdSimplex.asOrderHom (f.app n x) k := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hNat := ConcreteCategory.congr_hom (f.naturality c.op) x
    dsimp only [types_comp_apply] at hNat
    rw [hNat]; rfl
  have hg : stdSimplex.asOrderHom
        (SSet.yonedaEquiv ((SSet.const (A.map c.op x) : (Δ[0] : SSet.{u}) ⟶ A) ≫ g)) 0 =
      stdSimplex.asOrderHom (g.app n x) k := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hNat := ConcreteCategory.congr_hom (g.naturality c.op) x
    dsimp only [types_comp_apply] at hNat
    rw [hNat]; rfl
  rw [hf, hg] at hv
  exact hv

private theorem hom_ext_stdSimplex_two {A : SSet.{u}} {f g : A ⟶ (Δ[2] : SSet.{u})}
    (h : ∀ v : A _⦋0⦌, (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) ≫ f = SSet.const v ≫ g) :
    f = g := by
  ext n x
  apply stdSimplex.ext; intro k
  let c : ⦋0⦌ ⟶ n.unop := SimplexCategory.const ⦋0⦌ n.unop k
  have hv := congrArg (fun m ↦ stdSimplex.asOrderHom (SSet.yonedaEquiv m) 0) (h (A.map c.op x))
  have hf : stdSimplex.asOrderHom
        (SSet.yonedaEquiv ((SSet.const (A.map c.op x) : (Δ[0] : SSet.{u}) ⟶ A) ≫ f)) 0 =
      stdSimplex.asOrderHom (f.app n x) k := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hNat := ConcreteCategory.congr_hom (f.naturality c.op) x
    dsimp only [types_comp_apply] at hNat
    rw [hNat]; rfl
  have hg : stdSimplex.asOrderHom
        (SSet.yonedaEquiv ((SSet.const (A.map c.op x) : (Δ[0] : SSet.{u}) ⟶ A) ≫ g)) 0 =
      stdSimplex.asOrderHom (g.app n x) k := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hNat := ConcreteCategory.congr_hom (g.naturality c.op) x
    dsimp only [types_comp_apply] at hNat
    rw [hNat]; rfl
  rw [hf, hg] at hv
  exact hv

private theorem hom_ext_square {A : SSet.{u}} {f g : A ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1])}
    (h : ∀ v : A _⦋0⦌, (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) ≫ f = SSet.const v ≫ g) :
    f = g := by
  apply CartesianMonoidalCategory.hom_ext
  · exact hom_ext_stdSimplex_one fun v ↦ by rw [← Category.assoc, ← Category.assoc, h v]
  · exact hom_ext_stdSimplex_one fun v ↦ by rw [← Category.assoc, ← Category.assoc, h v]

private theorem const_pair_eq_lift {A B : SSet.{u}} (v : (A ⊗ B) _⦋0⦌) :
    (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A ⊗ B) = lift (SSet.const v.1) (SSet.const v.2) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, SSet.const_comp]; rfl
  · rw [lift_snd, SSet.const_comp]; rfl

set_option backward.isDefEq.respectTransparency true in
private theorem squareSplitPrism_d2 :
    (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ squareSplitPrism.{u} =
      lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
        (fst (Δ[1] : SSet.{u}) Δ[1])) (snd (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[1] ≫
        (simplicialJoinStdIso 0 1).hom ≫ squareTriangle 0 := by
  apply hom_ext_square
  intro v
  rw [const_pair_eq_lift]
  obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
  obtain ⟨b, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
  rw [← ha, ← hb]
  have hbCases : b = (0 : Fin 2) ∨ b = (1 : Fin 2) := by fin_cases b <;> simp
  rcases hbCases with rfl | rfl
  · have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm a) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          (fst (Δ[1] : SSet.{u}) Δ[1])) (snd (Δ[1] : SSet.{u}) Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0])
          (SSet.const (stdSimplex.obj₀Equiv.symm a)) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, Category.id_comp, lift_fst, SSet.ι₀_fst, SSet.comp_const]
        · simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd, SSet.ι₀_fst]
      · simp only [Category.assoc, lift_snd, SSet.ι₀_snd, SSet.comp_const]
    rw [← Category.assoc (lift _ _) (lift _ _), hL, Category.assoc,
      ι₀_fatJoinCylinderComparison_assoc, ← Category.assoc, lift_fst_assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl]
    fin_cases a <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl))
  · have hR : lift (SSet.const (stdSimplex.obj₀Equiv.symm a) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          (fst (Δ[1] : SSet.{u}) Δ[1])) (snd (Δ[1] : SSet.{u}) Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0])
          (SSet.const (stdSimplex.obj₀Equiv.symm a)) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, Category.id_comp, lift_fst, SSet.ι₁_fst, SSet.comp_const]
        · simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd, SSet.ι₁_fst]
      · simp only [Category.assoc, lift_snd, SSet.ι₁_snd, SSet.comp_const]
    rw [← Category.assoc (lift _ _) (lift _ _), hR, Category.assoc,
      ι₁_fatJoinCylinderComparison_assoc, ← Category.assoc, lift_snd_assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr]
    fin_cases a <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl))

set_option backward.isDefEq.respectTransparency true in
private theorem squareSplitPrism_d0 :
    (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{u})) ≫ squareSplitPrism.{u} =
      lift (lift (fst (Δ[1] : SSet.{u}) Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) (snd (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
        (simplicialJoinStdIso 1 0).hom ≫ squareTriangle 1 := by
  apply hom_ext_square
  intro v
  rw [const_pair_eq_lift]
  obtain ⟨a, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
  obtain ⟨b, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
  rw [← ha, ← hb]
  have hbCases : b = (0 : Fin 2) ∨ b = (1 : Fin 2) := by fin_cases b <;> simp
  rcases hbCases with rfl | rfl
  · have hL : lift (SSet.const (stdSimplex.obj₀Equiv.symm a) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) Δ[1])
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) (snd (Δ[1] : SSet.{u}) Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm a) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, Category.id_comp, lift_fst, SSet.ι₀_fst]
        · simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd, SSet.ι₀_fst, SSet.comp_const]
      · simp only [Category.assoc, lift_snd, SSet.ι₀_snd, SSet.comp_const]
    rw [← Category.assoc (lift _ _) (lift _ _), hL, Category.assoc,
      ι₀_fatJoinCylinderComparison_assoc, ← Category.assoc, lift_fst_assoc,
      ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl]
    fin_cases a <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl))
  · have hR : lift (SSet.const (stdSimplex.obj₀Equiv.symm a) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        lift (lift (fst (Δ[1] : SSet.{u}) Δ[1])
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) (snd (Δ[1] : SSet.{u}) Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm a) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, Category.id_comp, lift_fst, SSet.ι₁_fst]
        · simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd, SSet.ι₁_fst, SSet.comp_const]
      · simp only [Category.assoc, lift_snd, SSet.ι₁_snd, SSet.comp_const]
    rw [← Category.assoc (lift _ _) (lift _ _), hR, Category.assoc,
      ι₁_fatJoinCylinderComparison_assoc, ← Category.assoc, lift_snd_assoc,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr]
    fin_cases a <;>
      (apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k; rfl))

private theorem asCylinder_injective {K X : SSet.{u}} {a b : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (h : asCylinder a = asCylinder b) : a = b := by
  have := congrArg asArrow h
  rwa [asArrow_asCylinder, asArrow_asCylinder] at this

/-- The 2-simplex in `Arr(D)` obtained by splitting `evaluatedProductCartesianSquare P`
along `squareSplitPrism`. Its three faces are:
- `d₁`: `evaluatedProductCartesianSquare P`,
- `d₂`: `intervalEdge (overcategoryVertex P.evaluation) ≫ arrowsOfOverEdge (nativeBaseIso e).hom`,
- `d₀`: `(evaluatedProductFst P)` in `fixedTargetArrowFiber (pointClass b)`. -/
private def evaluatedProductSplitTriangle {D : SSet.{u}} {a b : D _⦋0⦌} {e : Edge a b}
    {w : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex e)) :
    (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D :=
  asArrow (squareSplitPrism ≫ cospanConeProductIso.inv ≫ productCospanCone P)

private theorem evaluatedProductSplitTriangle_d1 {D : SSet.{u}} {a b : D _⦋0⦌} {e : Edge a b}
    {w : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex e)) :
    stdSimplex.δ (1 : Fin 3) ≫ evaluatedProductSplitTriangle P =
      evaluatedProductCartesianSquare P := by
  apply asCylinder_injective
  rw [asCylinder_natural, evaluatedProductSplitTriangle, evaluatedProductCartesianSquare,
    asCylinder_asArrow, asCylinder_asArrow, ← Category.assoc, squareSplitPrism_d1,
    Category.id_comp]

private theorem inl_comp_associator_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (simplicialJoinAssocIso X Y Z).inv =
    simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z :=
  inl_simplicialJoinAssocIso_inv X Y Z

private theorem inl_inr_comp_associator_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) ≫
      (simplicialJoinAssocIso X Y Z).inv =
    simplicialJoinInr X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, inl_simplicialJoinAssocIso_hom,
    simplicialJoinInr_naturality]

private theorem inl_map_assoc {X Y X' Y' Z : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : simplicialJoin X' Y' ⟶ Z) :
    simplicialJoinInl X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ h =
    f ≫ simplicialJoinInl X' Y' ≫ h := by
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

private theorem inr_map_assoc {X Y X' Y' Z : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : simplicialJoin X' Y' ⟶ Z) :
    simplicialJoinInr X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ h =
    g ≫ simplicialJoinInr X' Y' ≫ h := by
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]

private theorem inr_inr_comp_associator_inv (X Y Z : SSet.{u}) :
    simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) ≫
      (simplicialJoinAssocIso X Y Z).inv =
    simplicialJoinInr (simplicialJoin X Y) Z := by
  rw [← Category.assoc, Iso.comp_inv_eq, ← inr_simplicialJoinAssocIso_hom]

set_option maxHeartbeats 600000 in
private theorem joinStdIso_assoc_zero :
    (simplicialJoinStdIso.{u} 1 0).hom ≫ (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) =
    simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).hom := by
  rw [← Iso.comp_inv_eq]
  have : IsIso (simplicialJoinBifunctor.map
      ((simplicialJoinStdIso.{u} 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))) :=
    (simplicialJoinBifunctor.mapIso ((simplicialJoinStdIso.{u} 0 0).prod (Iso.refl _))).isIso_hom
  apply (cancel_mono (simplicialJoinBifunctor.map
    ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})))).1
  apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
  have hL :
      ((simplicialJoinStdIso.{u} 1 0).hom ≫ (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv)) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso.{u} 1 0).hom := by
    apply (cancel_epi (simplicialJoinStdIso 1 0).inv).1
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    have hPent :
        (simplicialJoinStdIso.{u} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
        (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom = 𝟙 (Δ[2] : SSet.{u}) := by
      apply hom_ext_stdSimplex_two
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [Category.comp_id]
      have hiCases : i = (0 : Fin 3) ∨ i = (1 : Fin 3) ∨ i = (2 : Fin 3) := by
        fin_cases i <;> simp
      rcases hiCases with rfl | rfl | rfl
      · have hi0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :
            (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ (simplicialJoinStdIso 0 1).inv =
            simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have hA0 := inl_comp_associator_inv.{u} (Δ[0] : SSet.{u}) Δ[0] Δ[0]
        rw [← Category.assoc, hi0, inl_map_assoc, Category.id_comp, reassoc_of% hA0, inl_map_assoc,
          ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl,
          simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      · have hi1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) :
            (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ (simplicialJoinStdIso 0 1).inv =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
              simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
          rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have hj0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
            (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have hA1 := inl_inr_comp_associator_inv.{u} (Δ[0] : SSet.{u}) Δ[0] Δ[0]
        rw [← Category.assoc, hi1, Category.assoc, inr_map_assoc, ← Category.assoc, hj0,
          reassoc_of% hA1, inl_map_assoc, ← Category.assoc (simplicialJoinInr _ _),
          simplicialJoinStdIso_inr, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      · have hi2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) :
            (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ (simplicialJoinStdIso 0 1).inv =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
              simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
          rw [Iso.comp_inv_eq, Category.assoc, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have hj1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
            (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have hA2 := inr_inr_comp_associator_inv.{u} (Δ[0] : SSet.{u}) Δ[0] Δ[0]
        rw [← Category.assoc, hi2, Category.assoc, inr_map_assoc, ← Category.assoc, hj1,
          reassoc_of% hA2, inr_map_assoc, Category.id_comp, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    simpa only [Category.assoc] using hPent
  simp only [Category.assoc] at hL ⊢
  rw [hL, ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp,
    prod_comp, Iso.inv_hom_id, Category.id_comp]
  change (simplicialJoinStdIso 1 0).hom =
    simplicialJoinBifunctor.map (𝟙 _) ≫ (simplicialJoinStdIso 1 0).hom
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

set_option maxHeartbeats 1200000 in
private theorem evaluatedProductSplitTriangle_d2 {D : SSet.{u}} {a b : D _⦋0⦌} {e : Edge a b}
    {w : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex e)) :
    stdSimplex.δ (2 : Fin 3) ≫ evaluatedProductSplitTriangle P =
      IntervalCorrespondence.intervalEdge (overcategoryVertex P.evaluation) ≫
        arrowsOfOverEdge (nativeBaseIso e).hom := by
  apply asCylinder_injective
  rw [asCylinder_natural, evaluatedProductSplitTriangle, asCylinder_asArrow, ← Category.assoc,
    squareSplitPrism_d2]
  have hSq0 : (simplicialJoinStdIso.{u} 0 1).hom ≫ squareTriangle 0 ≫ cospanConeProductIso.inv =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₀₂) := by
    rw [← cospanConeProductIso_triangleZero, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      cospanConeTriangle]
    erw [Iso.hom_inv_id_assoc]
    rfl
  have hRHS :
      asCylinder (IntervalCorrespondence.intervalEdge (overcategoryVertex P.evaluation) ≫
          arrowsOfOverEdge (nativeBaseIso e).hom) =
      lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
        (fst (Δ[1] : SSet.{u}) Δ[1])) (snd (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[1] ≫
        (simplicialOvercategoryHomEquiv (edgeSimplex e) (Δ[0] : SSet.{u})
          (pointClass (overcategoryVertex P.evaluation) ≫ (nativeBaseIso e).hom)).val := by
    rw [asCylinder, arrowsOfOverEdge, uncurry_natural_left, uncurry_curry]
    have hCoord :
        ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
          ((Δ[1] : SSet.{u}) ◁ IntervalCorrespondence.intervalEdge (overcategoryVertex P.evaluation))) ≫
          (β_ (Δ[1] : SSet.{u}) _).hom =
        lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
          (fst (Δ[1] : SSet.{u}) Δ[1])) (snd (Δ[1] : SSet.{u}) Δ[1]) ≫
          ((pointClass (overcategoryVertex P.evaluation) ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalEdge, SSet.comp_const]
      · simp [IntervalCorrespondence.intervalEdge]
    simp only [← Category.assoc]
    rw [hCoord, Category.assoc, Category.assoc, Category.assoc,
      fatJoinCylinderComparison_naturality_assoc, ← simplicialOvercategoryHomEquiv_naturality]
  rw [hRHS]
  simp only [Category.assoc]
  refine congrArg (fun m ↦
    lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (fst (Δ[1] : SSet.{u}) Δ[1]))
      (snd (Δ[1] : SSet.{u}) Δ[1]) ≫ fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[1] ≫ m) ?_
  rw [← Category.assoc (squareTriangle 0), ← Category.assoc (simplicialJoinStdIso 0 1).hom, hSq0]
  -- Now compare the two maps `simplicialJoin Δ[0] Δ[1] ⟶ D`!
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₀₂) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ productCospanIso.inv) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) pairShape Δ[0]).inv ≫
      joinExtension (pointClass b) P.cone = _
  rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ horn₂₂.ι₀₂)),
    ← Functor.map_comp, prod_comp, Category.id_comp, productCospan_first]
  have hOver :
      (simplicialOvercategoryHomEquiv (edgeSimplex e) (Δ[0] : SSet.{u})
        (pointClass (overcategoryVertex P.evaluation) ≫ (nativeBaseIso e).hom)).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ joinPointIso.inv) ≫
        (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
        joinExtension (pointClass b)
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ P.cone) := by
    have hNat := simplicialOvercategoryHomEquiv_restrict
      (p := rightConeDiagram e (Δ[0] : SSet.{u})) (r := edgeSimplex e)
      joinPointIso.inv (rightConeDiagram_point e)
      (pointClass (overcategoryVertex P.evaluation) ≫ (rightConeSliceIso e (Δ[0] : SSet.{u})).hom)
    change (simplicialOvercategoryHomEquiv (edgeSimplex e) (Δ[0] : SSet.{u})
      ((pointClass (overcategoryVertex P.evaluation) ≫
        (rightConeSliceIso e (Δ[0] : SSet.{u})).hom) ≫
        simplicialOvercategoryRestrict joinPointIso.inv (rightConeDiagram_point e))).val = _
    rw [hNat]
    congr 1
    have hEq1 : (simplicialOvercategoryHomEquiv (rightConeDiagram e (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u})
        (pointClass (overcategoryVertex P.evaluation) ≫
          (rightConeSliceIso e (Δ[0] : SSet.{u})).hom)).val =
        (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
        joinExtension (pointClass b)
          ((simplicialOvercategoryHomEquiv (pointClass (overcategoryVertex e)) (Δ[0] : SSet.{u})
            (pointClass (overcategoryVertex P.evaluation))).val) := by
      unfold rightConeSliceIso
      rw [Iso.trans_hom, ← Category.assoc]
      have hCast : ∀ {p₁ p₂ : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D} (hp : p₁ = p₂)
          (g : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p₁),
          (simplicialOvercategoryHomEquiv p₂ (Δ[0] : SSet.{u})
            (g ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
          (simplicialOvercategoryHomEquiv p₁ (Δ[0] : SSet.{u}) g).val := by
        rintro p₁ _ rfl g; simp
      rw [hCast (const_overcategory_join e)]
      exact diagramSliceReassociation_probe (pointClass b) (pointClass (overcategoryVertex e))
        (pointClass (overcategoryVertex P.evaluation))
    rw [hEq1]
    congr 2
    have hEv : (simplicialOvercategoryHomEquiv (pointClass (overcategoryVertex e)) (Δ[0] : SSet.{u})
        (pointClass (overcategoryVertex P.evaluation))).val =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ P.cone := by
      apply (cancel_epi (simplicialJoinStdIso.{u} 0 0).inv).1
      change (simplicialJoinStdIso.{u} 0 0).inv ≫
        joinExtension (pointClass (overcategoryVertex e))
          (pointClass (overcategoryVertex P.evaluation)) = _
      erw [joinExtension_overcategoryVertex P.evaluation, edgeSimplex, P.evaluation_eq,
        limitEvaluationEdge, Category.assoc]
    rw [hEv]
  rw [hOver]
  have hAssocNat :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 Δ[0]))) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) pairShape Δ[0]).inv =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ joinPointIso.inv) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape)) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) := by
    have h1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 Δ[0]))) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ joinPointIso.inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 Δ[0])) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp]; rfl
    rw [h1, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq]
    erw [Category.assoc,
      simplicialJoinAssocIso_naturality (𝟙 (Δ[0] : SSet.{u}))
        (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) (𝟙 (Δ[0] : SSet.{u})),
      Iso.inv_hom_id_assoc]
    rfl
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 Δ[0]))) ≫
    (simplicialJoinAssocIso (Δ[0] : SSet.{u}) pairShape Δ[0]).inv ≫
    joinExtension (pointClass b) P.cone = _
  rw [← Category.assoc, hAssocNat]
  erw [Category.assoc, Category.assoc, joinExtension_restrict (pointClass b) P.cone]
  rfl

set_option maxHeartbeats 1200000 in
private theorem evaluatedProductSplitTriangle_d0 {D : SSet.{u}} {a b : D _⦋0⦌} {e : Edge a b}
    {w : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex e)) :
    stdSimplex.δ (0 : Fin 3) ≫ evaluatedProductSplitTriangle P =
      SSet.yonedaEquiv.symm (evaluatedProductFst P).edge ≫
        overcategoryToFixedTargetArrowFiber (pointClass b) ≫
        pullback.fst (arrowEndpoint D 1) (pointClass b) := by
  apply asCylinder_injective
  rw [asCylinder_natural, evaluatedProductSplitTriangle, asCylinder_asArrow, ← Category.assoc,
    squareSplitPrism_d0]
  have hRHS :
      asCylinder (SSet.yonedaEquiv.symm (evaluatedProductFst P).edge ≫
          overcategoryToFixedTargetArrowFiber (pointClass b) ≫
          pullback.fst (arrowEndpoint D 1) (pointClass b)) =
      lift (lift (fst (Δ[1] : SSet.{u}) Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) (snd (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
        joinExtension (pointClass b) (SSet.yonedaEquiv.symm (evaluatedProductFst P).edge) := by
    rw [asCylinder, overcategoryToFixedTargetArrowFiber, ← Category.assoc]
    have hF := fatOvercategoryFixedTargetIso_hom_fst (pointClass b)
      (SSet.yonedaEquiv.symm (evaluatedProductFst P).edge ≫ fatOvercategoryComparison (pointClass b))
    rw [fatOvercategoryHomEquiv_comparison] at hF
    simp only [Category.assoc] at hF ⊢
    rw [hF, ← Category.assoc, fatJoinCylinder_comparison_assoc]
    have hCoord :
        (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
          lift (lift (snd (Δ[1] : SSet.{u}) Δ[1])
            (stdSimplex.isTerminalObj₀.from _)) (fst (Δ[1] : SSet.{u}) Δ[1]) =
        lift (lift (fst (Δ[1] : SSet.{u}) Δ[1])
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))) (snd (Δ[1] : SSet.{u}) Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, ← Category.assoc, hCoord]
  rw [hRHS]
  simp only [Category.assoc]
  congr 2
  have hSq1 : squareTriangle 1 ≫ cospanConeProductIso.inv =
      (simplicialJoinStdIso.{u} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₁₂) := by
    rw [← cospanConeProductIso_triangleOne, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      cospanConeTriangle]
    rfl
  rw [← Category.assoc (squareTriangle 1), hSq1]
  change (simplicialJoinStdIso.{u} 1 0).hom ≫
      ((simplicialJoinStdIso 0 1).inv ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn₂₂.ι₁₂)) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ productCospanIso.inv) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) pairShape Δ[0]).inv ≫
      joinExtension (pointClass b) P.cone = _
  rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ horn₂₂.ι₁₂)),
    ← Functor.map_comp, prod_comp, Category.id_comp, productCospan_second]
  change (simplicialJoinStdIso.{u} 1 0).hom ≫ (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 Δ[0]))) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) pairShape Δ[0]).inv ≫
      joinExtension (pointClass b) P.cone = _
  have hSplit :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 Δ[0]))) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ×ₘ 𝟙 Δ[0])) := by
    rw [← Functor.map_comp, prod_comp, Category.id_comp]
  rw [reassoc_of% hSplit, ← Category.assoc (simplicialJoinStdIso 0 1).inv,
    ← Category.assoc (simplicialJoinStdIso 1 0).hom, joinStdIso_assoc_zero]
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinAssocIso _ _ _).hom,
    ← simplicialJoinAssocIso_naturality (𝟙 (Δ[0] : SSet.{u}))
      (coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) (𝟙 (Δ[0] : SSet.{u})),
    Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 Δ[0])),
    ← Functor.map_comp, prod_comp, Category.id_comp]
  erw [← joinExtension_restrict]
  rw [evaluatedProductFst_eq, limitEvaluationEdge, Category.assoc]

set_option maxHeartbeats 600000 in
private theorem evaluatedProductSplitTriangle_over {D : SSet.{u}} {a b : D _⦋0⦌} {e : Edge a b}
    {w : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
    (P : EvaluatedProduct w (overcategoryVertex e)) :
    evaluatedProductSplitTriangle P ≫ arrowEndpoint D 1 =
      stdSimplex.σ (1 : Fin 2) ≫ edgeSimplex e := by
  have hBase : evaluatedProductCartesianSquare P ≫ arrowEndpoint D 1 = edgeSimplex e := by
    let eW := overVertexEdgeStruct b w
    have hAux : ∀ {w' : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌}
        (_ : overcategoryVertex eW = w') (P' : EvaluatedProduct w' (overcategoryVertex e)),
        evaluatedProductCartesianSquare P' ≫ arrowEndpoint D 1 = edgeSimplex e := by
      rintro _ rfl P'
      exact (evaluatedProductCartesianSquare_cospan e eW P').1
    exact hAux (overcategoryVertex_overVertexEdgeStruct b w) P
  rw [← hBase, evaluatedProductSplitTriangle, evaluatedProductCartesianSquare, asArrow, asArrow,
    curry_arrowEndpoint, curry_arrowEndpoint]
  have hCoord :
      leftCylinderEndpoint 1 (Δ[2] : SSet.{u}) ≫ (β_ (Δ[2] : SSet.{u}) Δ[1]).inv ≫
        squareSplitPrism.{u} =
      stdSimplex.σ (1 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫
        (β_ (Δ[1] : SSet.{u}) Δ[1]).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · ext n x
      apply stdSimplex.ext; intro k
      change (if 2 ≤ (stdSimplex.asOrderHom x k).val + 1 then (1 : Fin 2) else 0) =
        (SimplexCategory.σ (1 : Fin 2)).toOrderHom (stdSimplex.asOrderHom x k)
      generalize stdSimplex.asOrderHom x k = a
      fin_cases a <;> rfl
    · ext n x
      apply stdSimplex.ext; intro k; rfl
  simpa only [Category.assoc] using
    congrArg (· ≫ cospanConeProductIso.inv ≫ productCospanCone P) hCoord

/-! #### Cartesian cancellation and naturality of `OriginalCartesianSourceClass` -/

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- If two edges in the fixed-target arrow fiber over `x` become equal in the homotopy category of
the slice-pullback correspondence `M.total = pullback (arrowEndpoint C 1) f₁` after postcomposing
with a `M.projection`-Cartesian edge over `0 → 1`, then they are already equal in
`ho(fixedTargetArrowFiber (pointClass x))`. -/
private theorem cancel_cartesian_in_correspondence {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {x y : C _⦋0⦌} (f : Edge x y)
    {u v : (fixedTargetArrowFiber (pointClass x)) _⦋0⦌}
    (α β : Edge u v)
    (w : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).total _⦋0⦌)
    (hw : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection.app (op ⦋0⦌) w =
      stdSimplex.obj₀Equiv.symm 1)
    (ι₀ : fixedTargetArrowFiber (pointClass x) ⟶
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).total)
    (hι₀Fst : ι₀ ≫ pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge) =
      pullback.fst (arrowEndpoint C 1) (pointClass x))
    (hι₀Proj : ι₀ ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (V : Edge (ι₀.app (op ⦋0⦌) v) w)
    (hVCart : IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (SSet.yonedaEquiv.symm V.edge))
    [((slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).total).Quasicategory]
    [(fixedTargetArrowFiber (pointClass x)).Quasicategory]
    (hEq : homMk (α.map ι₀) ≫ homMk V = homMk (β.map ι₀) ≫ homMk V) :
    homMk α = homMk β := by
  let p := arrowEndpoint C 1
  let f₁ := SSet.yonedaEquiv.symm f.edge
  let M := slicePullbackCorrespondence f₁
  obtain ⟨W, hW⟩ := exists_edge_of_homotopyCategory_hom (homMk (α.map ι₀) ≫ homMk V)
  obtain ⟨σα⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hW.symm
  obtain ⟨σβ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hEq.symm.trans hW.symm)
  have hProjEdge : ∀ {a₀ : (fixedTargetArrowFiber (pointClass x)) _⦋0⦌}
      (E : Edge (ι₀.app (op ⦋0⦌) a₀) w),
      SSet.yonedaEquiv.symm E.edge ≫ M.projection = 𝟙 (Δ[1] : SSet.{u}) := fun {a₀} E ↦ by
    apply hom_ext_stdSimplex_one
    intro k
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases i
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ _ = _
      rw [← stdSimplex.δ_one_eq_const, ← Category.assoc, E.δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, Category.assoc, hι₀Proj, SSet.comp_const,
        Category.comp_id]
      rfl
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ _ = _
      rw [← stdSimplex.δ_zero_eq_const, ← Category.assoc, E.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp, hw, Category.comp_id]
      rfl
  have hProjTri : ∀ {e₁ : Edge u v} (τ : Edge.CompStruct (e₁.map ι₀) V W),
      SSet.yonedaEquiv.symm τ.simplex ≫ M.projection = stdSimplex.σ (0 : Fin 2) := fun {e₁} τ ↦ by
    apply hom_ext_stdSimplex_one
    intro k
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    have hV0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hV1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hV2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    fin_cases i
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ = _
      rw [hV0, Category.assoc, ← Category.assoc (stdSimplex.δ (2 : Fin 3)),
        stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂, ← Category.assoc, (e₁.map ι₀).δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, Category.assoc, hι₀Proj, SSet.comp_const]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ = _
      rw [hV1, Category.assoc, ← Category.assoc (stdSimplex.δ (2 : Fin 3)),
        stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂, ← Category.assoc, (e₁.map ι₀).δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, Category.assoc, hι₀Proj, SSet.comp_const]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    · change (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) ≫ _ = _
      rw [hV2, Category.assoc, ← Category.assoc (stdSimplex.δ (0 : Fin 3)),
        stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, ← Category.assoc, V.δ_zero_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp, hw]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  let mkTri := fun (e₁ : Edge u v) (τ : Edge.CompStruct (e₁.map ι₀) V W) ↦
    SSet.yonedaEquiv.symm τ.simplex ≫ pullback.fst p f₁
  -- Build the `Λ[3, 3]` horn in `(ihom Δ[1]).obj C` over `stdSimplex.σ 0 ≫ stdSimplex.σ 0 ≫ f₁`
  -- with faces `(0 ↦ σβ, 1 ↦ σα, 2 ↦ σ 0 ≫ W)` and lift against the Cartesian edge `V ≫ fst`.
  let u₀ := SSet.yonedaEquiv.symm W.edge ≫ pullback.fst p f₁
  let u₁ := SSet.yonedaEquiv.symm V.edge ≫ pullback.fst p f₁
  let T₁ := mkTri α σα
  let T₂ := mkTri β σβ
  have hT₁_long : stdSimplex.δ (1 : Fin 3) ≫ T₁ = u₀ := by
    dsimp only [T₁, mkTri, u₀]; rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σα.d₁]
  have hT₂_long : stdSimplex.δ (1 : Fin 3) ≫ T₂ = u₀ := by
    dsimp only [T₂, mkTri, u₀]; rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σβ.d₁]
  have hT₁_last : stdSimplex.δ (0 : Fin 3) ≫ T₁ = u₁ := by
    dsimp only [T₁, mkTri, u₁]; rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σα.d₀]
  have hT₂_last : stdSimplex.δ (0 : Fin 3) ≫ T₂ = u₁ := by
    dsimp only [T₂, mkTri, u₁]; rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σβ.d₀]
  have hT₁_first : stdSimplex.δ (2 : Fin 3) ≫ T₁ =
      SSet.yonedaEquiv.symm α.edge ≫ pullback.fst p (pointClass x) := by
    dsimp only [T₁, mkTri]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σα.d₂, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc, hι₀Fst]
  have hT₂_first : stdSimplex.δ (2 : Fin 3) ≫ T₂ =
      SSet.yonedaEquiv.symm β.edge ≫ pullback.fst p (pointClass x) := by
    dsimp only [T₂, mkTri]
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, σβ.d₂, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, Category.assoc, hι₀Fst]
  have hT₁_base : T₁ ≫ p = stdSimplex.σ (0 : Fin 2) ≫ f₁ := by
    dsimp only [T₁, mkTri]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f₁) (hProjTri σα)
  have hT₂_base : T₂ ≫ p = stdSimplex.σ (0 : Fin 2) ≫ f₁ := by
    dsimp only [T₂, mkTri]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f₁) (hProjTri σβ)
  have hu₀_base : u₀ ≫ p = f₁ := by
    dsimp only [u₀]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ f₁) (hProjEdge W)).trans (Category.id_comp f₁)
  have hCartU₁ : IsCartesianEdge p u₁ :=
    (hC.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p f₁)
      (SSet.yonedaEquiv.symm V.edge)).1 hVCart
  have hj_fst : SSet.const u ≫ pullback.fst p (pointClass x) = stdSimplex.δ (1 : Fin 2) ≫ u₀ := by
    have hd : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← SSet.yonedaEquiv_symm_zero, ← α.δ_one_yonedaEquiv_symm, Category.assoc, ← hT₁_first,
      ← hT₁_long, ← Category.assoc, hd, Category.assoc]
  let faces : ∀ (m : Fin 4), m ≠ 3 → ((Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :=
    fun m _ ↦ if m = 0 then T₂ else if m = 1 then T₁ else stdSimplex.σ (0 : Fin 2) ≫ u₀
  have hcompat : horn.IsCompatible (i := (3 : Fin 4)) faces := by
    have hδ0σ0 : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        𝟙 _ := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    have hδ1σ0 : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
        𝟙 _ := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [horn.isCompatible_iff]
    intro m n hm hn hmn
    fin_cases m <;> fin_cases n
    · exact absurd hmn (by decide)
    · exact hT₂_last.trans hT₁_last.symm
    · change stdSimplex.δ (1 : Fin 3) ≫ T₂ = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ u₀
      rw [hT₂_long, ← Category.assoc, hδ0σ0, Category.id_comp]
    · exact (hn rfl).elim
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · change stdSimplex.δ (1 : Fin 3) ≫ T₁ = stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ u₀
      rw [hT₁_long, ← Category.assoc, hδ1σ0, Category.id_comp]
    · exact (hn rfl).elim
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact absurd hmn (by decide)
    · exact (hn rfl).elim
    · exact (hm rfl).elim
    · exact (hm rfl).elim
    · exact (hm rfl).elim
    · exact (hm rfl).elim
  let d := hcompat.desc
  have f₀ : horn.ι (3 : Fin 4) 0 (by decide) ≫ d = T₂ := by
    simpa only [d, faces, ite_true] using hcompat.ι_desc 0 (by decide)
  have f₁' : horn.ι (3 : Fin 4) 1 (by decide) ≫ d = T₁ := by
    simpa only [d, faces, show (1 : Fin 4) ≠ 0 by decide, ite_false, ite_true] using
      hcompat.ι_desc 1 (by decide)
  have f₂ : horn.ι (3 : Fin 4) 2 (by decide) ≫ d = stdSimplex.σ (0 : Fin 2) ≫ u₀ := by
    simpa only [d, faces, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      ite_false] using hcompat.ι_desc 2 (by decide)
  let c₃ : (Δ[3] : SSet.{u}) ⟶ C := stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ f₁
  have sq : CommSq d Λ[3, (3 : Fin 4)].ι p c₃ := ⟨by
    apply horn.hom_ext'
    intro m hm
    rw [← Category.assoc, show horn.ι (3 : Fin 4) m hm ≫ d = faces m hm from hcompat.ι_desc m hm,
      ← Category.assoc, horn.ι_ι]
    fin_cases m
    · change T₂ ≫ p = stdSimplex.δ (0 : Fin 4) ≫ c₃
      rw [hT₂_base]; dsimp only [c₃]; rw [← Category.assoc]
      have hd : (stdSimplex.δ (0 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (0 : Fin 3) =
          𝟙 _ := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [hd, Category.id_comp]
    · change T₁ ≫ p = stdSimplex.δ (1 : Fin 4) ≫ c₃
      rw [hT₁_base]; dsimp only [c₃]; rw [← Category.assoc]
      have hd : (stdSimplex.δ (1 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (0 : Fin 3) =
          𝟙 _ := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [hd, Category.id_comp]
    · change (stdSimplex.σ (0 : Fin 2) ≫ u₀) ≫ p = stdSimplex.δ (2 : Fin 4) ≫ c₃
      rw [Category.assoc, hu₀_base]; dsimp only [c₃]; rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    · exact (hm rfl).elim⟩
  have hfinal : lastOuterHornFinalEdge 1 ≫ d = u₁ := by
    have hLast : lastOuterHornFinalEdge.{u} 1 =
        stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) 0 (by decide) := by
      apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
      refine (lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
      rw [Category.assoc, horn.ι_ι]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [hLast, Category.assoc, f₀, hT₂_last]
  obtain ⟨l⟩ :=
    ((isCartesianEdge_iff_hasLift_lastOuterHorn p u₁).1 hCartU₁ 1 sq hfinal).exists_lift
  have hfac : Λ[2 + 1, (3 : Fin 4)].ι ≫ l.l = d := l.fac_left
  have hl₀ : stdSimplex.δ (0 : Fin 4) ≫ l.l = T₂ := by
    rw [← horn.ι_ι_assoc (3 : Fin 4) 0 (by decide), hfac, f₀]
  have hl₁ : stdSimplex.δ (1 : Fin 4) ≫ l.l = T₁ := by
    rw [← horn.ι_ι_assoc (3 : Fin 4) 1 (by decide), hfac, f₁']
  have hl₂ : stdSimplex.δ (2 : Fin 4) ≫ l.l = stdSimplex.σ (0 : Fin 2) ≫ u₀ := by
    rw [← horn.ι_ι_assoc (3 : Fin 4) 2 (by decide), hfac, f₂]
  let w₃ := stdSimplex.δ (3 : Fin 4) ≫ l.l
  have ha : stdSimplex.δ (1 : Fin 2) ≫ f₁ = pointClass x := by
    rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hw₃ : w₃ ≫ p = stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u}) ≫ pointClass x := by
    dsimp only [w₃]
    rw [Category.assoc, l.fac_right, ← ha]
    dsimp only [c₃]
    have hd : (stdSimplex.δ (3 : Fin 4) : (Δ[2] : SSet.{u}) ⟶ Δ[3]) ≫ stdSimplex.σ (0 : Fin 3) ≫
        stdSimplex.σ (0 : Fin 2) =
        stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ (3 : Fin 4)),
      hd, Category.assoc]
  let W₃ := pullback.lift w₃ (stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u})) hw₃
  have hW₂ : stdSimplex.δ (2 : Fin 3) ≫ W₃ = SSet.yonedaEquiv.symm (Edge.id u).edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      dsimp only [w₃]
      have hd₁ : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      have hd₂ : (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, hd₁, Category.assoc, hl₂, ← Category.assoc, hd₂, Category.assoc,
        ← hj_fst, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hW₀ : stdSimplex.δ (0 : Fin 3) ≫ W₃ = SSet.yonedaEquiv.symm β.edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← hT₂_first]
      dsimp only [w₃]
      have hd : (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, hd, Category.assoc, hl₀]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hW₁ : stdSimplex.δ (1 : Fin 3) ≫ W₃ = SSet.yonedaEquiv.symm α.edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← hT₁_first]
      dsimp only [w₃]
      have hd : (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
      rw [← Category.assoc, hd, Category.assoc, hl₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hcomp := compStructOfFaces W₃ hW₂ hW₀ hW₁
  have hEq' := HomotopyCategory.homMk_comp_homMk hcomp
  have hId : HomotopyCategory.homMk (Edge.id u) = 𝟙 (HomotopyCategory.mk u) :=
    HomotopyCategory.homMk_id u
  rw [hId, Category.id_comp] at hEq'
  exact hEq'.symm

end FixedCartesianComparison

end RelativeHomotopyActionReconciliation

end

end

end HigherToposTheory
