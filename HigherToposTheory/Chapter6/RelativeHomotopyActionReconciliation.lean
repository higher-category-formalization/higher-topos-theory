module

public import HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
public import HigherToposTheory.Chapter6.RelativeHomotopyBoundaryIncidence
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

import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import HigherToposTheory.Chapter6.RelativeHomotopyActionSources
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter6.RelativeHomotopyActionCartesian
import all HigherToposTheory.Chapter6.RelativeHomotopyActionNative
import all HigherToposTheory.Chapter6.RelativeHomotopyActionChart
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryIncidence
import all HigherToposTheory.Chapter6.RelativeHomotopyActionSources
import all HigherToposTheory.Chapter6.RelativeHomotopyActionPullGroup

/-!
# Transport of the degree-zero group action

The canonical pullback group satisfies the two equations used to build the
action. Transport along fixed group and target comparisons retains those
comparisons in the slice and in its category of discrete objects.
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
section TransportedGroupActionIdentification

/-- Transport a `PointedDegreeZeroGroupAction` across equalities of vertices and edges. -/
private def pointedDegreeZeroGroupActionOfEq {E : SSet.{u}} [E.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory]
    {t : E _⦋0⦌} {G₁ G₂ F₁ F₂ D₁ D₂ : PointedVertex E t}
    {δ₁ : PointedMorphism G₁ F₁} {i₁ : PointedMorphism F₁ D₁}
    {δ₂ : PointedMorphism G₂ F₂} {i₂ : PointedMorphism F₂ D₂}
    (hG : G₁ = G₂) (hF : F₁ = F₂) (hD : D₁ = D₂)
    (hδ : hG ▸ hF ▸ δ₁ = δ₂) (hi : hF ▸ hD ▸ i₁ = i₂)
    (A : PointedDegreeZeroGroupAction δ₁ i₁) :
    PointedDegreeZeroGroupAction δ₂ i₂ := by
  subst hG hF hD hδ hi; exact A

/-- **Canonical degree-0 group action on `L : RelativeHomotopyTriangleSequence σ`:**
for every `L : RelativeHomotopyTriangleSequence σ`, there exist `A` in `ho(pointSlice X x)` and
`ADisc` in `Disc(X_{/x})` whose `GrpObj` structures are literally `canonicalTrianglePullGrpObj hX L`
and `canonicalTrianglePullGrpObjInDisc hX L`. -/
theorem exists_canonicalTriangleGroupAction
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (A : PointedDegreeZeroGroupAction (L.δMap 0) (L.iMap 0))
      (ADisc : PointedDegreeZeroGroupActionInDisc (L.δMap 0) (L.iMap 0)
        (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
        (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0) (L.isTruncatedObject_comp 0)),
      A.grpObj = canonicalTrianglePullGrpObj hX L ∧
      ADisc.grpObj = canonicalTrianglePullGrpObjInDisc hX L := by
  let : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let hEx := isInfinityTopos_simplicialOvercategory hX x
  let hXz := isInfinityTopos_simplicialOvercategory hX z
  let hXzh := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex h)
  let _ : HasFiniteProducts
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex h)).HomotopyCategory := hXzh.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex h)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  obtain ⟨hUnitS, hMulS⟩ := canonicalPullObjGrpObj_unit_and_mulAct2 hXz L.seq
  let c := pullAct2LimitCone hXz (triangleEdgeInSlice σ)
  obtain ⟨A_S, hA_S⟩ := exists_pointedDegreeZeroGroupAction_of_grpObj hXz L.seq
    (canonicalPullObjGrpObj hXz L.seq) hUnitS c (hMulS c)
  let A_Φ := A_S.map_of_isCategoricalEquivalence hXzh hEx
    (categoricalEquivalences_triangleSliceEquiv h)
    (isFinal_overcategoryVertex_id (overcategoryVertex h))
  -- Identify `A_Φ.grpObj` with `grpObjMapEquiv (categoricalEquivalences_triangleSliceEquiv h) (canonicalPullObjGrpObj hXz L.seq)`.
  have hAΦ_grp : A_Φ.grpObj =
      grpObjMapEquiv (categoricalEquivalences_triangleSliceEquiv h)
        (canonicalPullObjGrpObj hXz L.seq) := by
    cases A_S
    dsimp only at hA_S
    subst hA_S
    rfl
  -- Transport across basepoint equality `triangleSliceEquiv_id h` and `L.pullObj_eq 1 / L.relObj_eq 0 / L.compObj_eq 0`!
  have hBaseEq : ∀ {E : SSet.{u + 1}} [E.Quasicategory]
      [CartesianMonoidalCategory E.HomotopyCategory]
      {t₁ t₂ : E _⦋0⦌} (ht : t₁ = t₂) {G F D : PointedVertex E t₁}
      {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
      (A : PointedDegreeZeroGroupAction δ₁ i₀),
      ∃ A' : PointedDegreeZeroGroupAction
          (trianglePointedMorphismOfEq ht δ₁) (trianglePointedMorphismOfEq ht i₀),
        A'.grpObj = A.grpObj := by
    rintro E _ _ t₁ _ rfl G F D δ₁ i₀ A; exact ⟨A, rfl⟩
  obtain ⟨A_t, hAt_grp⟩ := hBaseEq (triangleSliceEquiv_id h) A_Φ
  have hG : trianglePullObj σ L.seq 1 = L.pullObj 1 := (L.pullObj_eq 1).symm
  have hF : triangleRelObj σ L.seq 0 = L.relObj 0 := (L.relObj_eq 0).symm
  have hD : triangleCompObj σ L.seq 0 = L.compObj 0 := (L.compObj_eq 0).symm
  have hδ : hG ▸ hF ▸ triangleδMap σ L.seq 0 = L.δMap 0 := by
    have hAux : ∀ {G₁ G₂ F₁ F₂ : PointedVertex (RelativeHomotopyBoundary.pointSlice X x)
          (overcategoryVertex (Edge.id x))}
        (hG' : G₁ = G₂) (hF' : F₁ = F₂)
        (m₁ : PointedMorphism G₁ F₁) (m₂ : PointedMorphism G₂ F₂),
        m₁.edge.edge = m₂.edge.edge → hG' ▸ hF' ▸ m₁ = m₂ := by
      rintro G₁ _ F₁ _ rfl rfl m₁ m₂ he
      cases m₁; cases m₂; simp only [PointedMorphism.mk.injEq]; exact Edge.ext he
    exact hAux hG hF (triangleδMap σ L.seq 0) (L.δMap 0) (L.δMap_edge_eq 0).symm
  have hi : hF ▸ hD ▸ triangleIMap σ L.seq 0 = L.iMap 0 := by
    have hAux : ∀ {F₁ F₂ D₁ D₂ : PointedVertex (RelativeHomotopyBoundary.pointSlice X x)
          (overcategoryVertex (Edge.id x))}
        (hF' : F₁ = F₂) (hD' : D₁ = D₂)
        (m₁ : PointedMorphism F₁ D₁) (m₂ : PointedMorphism F₂ D₂),
        m₁.edge.edge = m₂.edge.edge → hF' ▸ hD' ▸ m₁ = m₂ := by
      rintro F₁ _ D₁ _ rfl rfl m₁ m₂ he
      cases m₁; cases m₂; simp only [PointedMorphism.mk.injEq]; exact Edge.ext he
    exact hAux hF hD (triangleIMap σ L.seq 0) (L.iMap 0) (L.iMap_edge_eq 0).symm
  let A_L : PointedDegreeZeroGroupAction (L.δMap 0) (L.iMap 0) :=
    pointedDegreeZeroGroupActionOfEq hG hF hD hδ hi A_t
  have hAL_grp : A_L.grpObj = canonicalTrianglePullGrpObj hX L := by
    have hTransport : ∀ {G₁ G₂ F₁ F₂ D₁ D₂ : PointedVertex (RelativeHomotopyBoundary.pointSlice X x)
          (overcategoryVertex (Edge.id x))}
        (hG' : G₁ = G₂) (hF' : F₁ = F₂) (hD' : D₁ = D₂)
        {δ₁ : PointedMorphism G₁ F₁} {i₁ : PointedMorphism F₁ D₁}
        {δ₂ : PointedMorphism G₂ F₂} {i₂ : PointedMorphism F₂ D₂}
        (hδ' : hG' ▸ hF' ▸ δ₁ = δ₂) (hi' : hF' ▸ hD' ▸ i₁ = i₂)
        (A : PointedDegreeZeroGroupAction δ₁ i₁),
        (pointedDegreeZeroGroupActionOfEq hG' hF' hD' hδ' hi' A).grpObj =
          grpObjOfEq (congrArg PointedVertex.obj hG') A.grpObj := by
      rintro G₁ _ F₁ _ D₁ _ rfl rfl rfl δ₁ i₁ _ _ rfl rfl A; rfl
    rw [hTransport hG hF hD hδ hi A_t, hAt_grp, hAΦ_grp]
    rfl
  let ADisc_L := A_L.toDisc hEx (isFinal_overcategoryVertex_id x)
    (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0) (L.isTruncatedObject_comp 0)
  have hADisc_grp : ADisc_L.grpObj = canonicalTrianglePullGrpObjInDisc hX L := by
    dsimp only [ADisc_L, PointedDegreeZeroGroupAction.toDisc, canonicalTrianglePullGrpObjInDisc]
    have hAux : ∀ {G₁ G₂ : GrpObj (HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull 1)).val)}
        (hEq : G₁ = G₂),
        (letI := G₁; (existsUnique_grpObj_discreteObjectsCategory
          (discreteObj (L.isTruncatedObject_pull 1))).exists.choose) =
        (letI := G₂; (existsUnique_grpObj_discreteObjectsCategory
          (discreteObj (L.isTruncatedObject_pull 1))).exists.choose) := by
      rintro G₁ _ rfl; rfl
    exact hAux hAL_grp
  exact ⟨A_L, ADisc_L, hAL_grp, hADisc_grp⟩

/-- **Reconciled transported degree-0 group action on the original source and target objects in
`ho(pointSlice X x)` (HTT Remark 6.5.1.5, printed pp. 660–661):**
for an `OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)` and a
`RelativeHomotopyTriangleSequence σ` `L`, equips
`G_orig := (typedSlicePullback f F)((sphereSliceProjection g)(τ.object))` with its canonical
pulled-back sphere `GrpObj` structure and transports the canonical degree-0 right and left group
actions of `L` along the fixed reconciled comparison isomorphisms `(s', t')` onto
`(G_orig, F_orig := (triangleBoundaryProjection σ)(υ.object))`. -/
structure ReconciledOriginalGroupAction {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory] where
  /-- Fixed source comparison edge `G_orig ⟶ (L.pullObj 1).obj` (reconciling both `δ` and `GrpObj`). -/
  s' : Edge ((typedSlicePullback f F).app (op ⦋0⦌)
      ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) (L.pullObj 1).obj
  /-- Fixed target comparison edge `F_orig ⟶ (L.relObj 0).obj`. -/
  t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj 0).obj
  isIso_s' : IsIso (homMk s')
  isIso_t' : IsIso (homMk t')
  /-- Canonical degree-0 group action on `L` with `seqAction.grpObj = canonicalTrianglePullGrpObj hX L`. -/
  seqAction : PointedDegreeZeroGroupAction (L.δMap 0) (L.iMap 0)
  seqAction_grpObj : seqAction.grpObj = canonicalTrianglePullGrpObj hX L
  /-- `homMk s'` is a `GrpObj` isomorphism (preserving both multiplication and unit) from
  `originalSourceGrpObj` to `seqAction.grpObj`. -/
  isMonHom_s' :
    letI := originalSourceGrpObj hX hF B
    letI := seqAction.grpObj
    IsMonHom (homMk s')
  /-- Boundary compatibility: `B.boundary` agrees with `L.δMap 0` via `(s', t')`. -/
  boundary_comm : homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap 0).edge
  /-- Constant upper-hemisphere basepoint of `F_orig` (transporting `(L.relObj 0).point`). -/
  targetPoint : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)
  targetPoint_comm : targetPoint ≫ homMk t' = homMk (L.relObj 0).point
  /-- Right-action morphism `G_orig ⊗ F_orig ⟶ F_orig` in `ho(pointSlice X x)`. -/
  actHom :
    HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) ⊗
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) ⟶
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)
  /-- Left-action morphism `leftAct(g, u) := act(g⁻¹, u) : G_orig ⊗ F_orig ⟶ F_orig`. -/
  leftActHom :
    HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) ⊗
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) ⟶
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)
  /-- Equivariance of the transported right action with `seqAction.actHom`. -/
  actHom_equivariant : actHom ≫ homMk t' = (homMk s' ⊗ₘ homMk t') ≫ seqAction.actHom
  /-- Equivariance of the transported left action with `seqAction.leftActHom`. -/
  leftActHom_equivariant : leftActHom ≫ homMk t' = (homMk s' ⊗ₘ homMk t') ≫ seqAction.leftActHom
  /-- Right-action unit law on `(G_orig, F_orig)`. -/
  right_unit_law :
    letI := originalSourceGrpObj hX hF B
    (λ_ (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object))).inv ≫
      (η[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] ▷
        HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)) ≫
      actHom = 𝟙 _
  /-- Left-action unit law on `(G_orig, F_orig)`. -/
  left_unit_law :
    letI := originalSourceGrpObj hX hF B
    (λ_ (HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object))).inv ≫
      (η[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] ▷
        HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)) ≫
      leftActHom = 𝟙 _
  /-- Right-action multiplication law `act(g₁ * g₂, u) = act(g₂, act(g₁, u))` on `(G_orig, F_orig)`. -/
  right_mul_law :
    letI := originalSourceGrpObj hX hF B
    (μ[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] ▷
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)) ≫ actHom =
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom) ≫ actHom
  /-- Exact left-action associativity law `(g₁ * g₂) · u = g₁ · (g₂ · u)` on `(G_orig, F_orig)`. -/
  left_mul_law :
    letI := originalSourceGrpObj hX hF B
    (μ[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] ▷
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)) ≫ leftActHom =
    (α_ _ _ _).hom ≫
      (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) ◁ leftActHom) ≫ leftActHom
  /-- Compatibility of `actHom` with `B.boundary`: `act(g, targetPoint) = B.boundary(g)`. -/
  right_delta_law :
    let tId := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
    lift (𝟙 _) (tId.from _ ≫ targetPoint) ≫ actHom = homMk B.boundary
  /-- Compatibility of `leftActHom` with `B.boundary` and inversion:
  `leftAct(g, targetPoint) = B.boundary(g⁻¹)`. -/
  left_delta_inv_law :
    letI := originalSourceGrpObj hX hF B
    let tId := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
    lift (𝟙 _) (tId.from _ ≫ targetPoint) ≫ leftActHom = ι[_] ≫ homMk B.boundary
  /-- `i₀`-invariance of `actHom` (via `t' ≫ L.iMap 0`). -/
  right_inv_law :
    actHom ≫ homMk t' ≫ homMk (L.iMap 0).edge = snd _ _ ≫ homMk t' ≫ homMk (L.iMap 0).edge
  /-- `i₀`-invariance of `leftActHom` (via `t' ≫ L.iMap 0`). -/
  left_inv_law :
    leftActHom ≫ homMk t' ≫ homMk (L.iMap 0).edge = snd _ _ ≫ homMk t' ≫ homMk (L.iMap 0).edge

/-- **Reconciled transported degree-0 group action on the original source and target objects in the
ordinary topos `Disc(X_{/x})` (HTT Remark 6.5.1.5, printed pp. 660–661):**
discrete-topos counterpart of `ReconciledOriginalGroupAction`, including `IsMonHom (homMk sDisc)`,
unit/associativity/boundary/`i₀`-invariance diagrams, and an `EffectiveEpi` orbit map in `Disc(X_{/x})`. -/
structure ReconciledOriginalGroupActionInDisc {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] where
  sDisc :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    Edge (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) (discreteObj (L.isTruncatedObject_pull 1))
  tDisc :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    Edge (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
      (discreteObj (L.isTruncatedObject_rel 0))
  inv_sDisc : Nonempty sDisc.InvStruct
  inv_tDisc : Nonempty tDisc.InvStruct
  seqAction : PointedDegreeZeroGroupActionInDisc (L.δMap 0) (L.iMap 0)
    (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
    (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0) (L.isTruncatedObject_comp 0)
  seqAction_grpObj : seqAction.grpObj = canonicalTrianglePullGrpObjInDisc hX L
  isMonHom_sDisc :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    letI := originalSourceGrpObjInDisc hX hF B
    letI := seqAction.grpObj
    IsMonHom (homMk sDisc)
  boundary_comm :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    homMk B.discEdge ≫ homMk tDisc =
      homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap 0).edge
        (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0))
  actHom :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ⊗
      (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ)) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ⟶
    (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ)) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))
  leftActHom :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ⊗
      (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ)) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ⟶
    (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ)) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))
  actHom_equivariant :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    actHom ≫ homMk tDisc = (homMk sDisc ⊗ₘ homMk tDisc) ≫ seqAction.actHom
  leftActHom_equivariant :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    leftActHom ≫ homMk tDisc = (homMk sDisc ⊗ₘ homMk tDisc) ≫ seqAction.leftActHom
  right_unit_law :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    letI := originalSourceGrpObjInDisc hX hF B
    (λ_ (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ)) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))).inv ≫
      (η[(HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] ▷ _) ≫
      actHom = 𝟙 _
  left_unit_law :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    letI := originalSourceGrpObjInDisc hX hF B
    (λ_ (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ)) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))).inv ≫
      (η[(HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] ▷ _) ≫
      leftActHom = 𝟙 _
  right_mul_law :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    letI := originalSourceGrpObjInDisc hX hF B
    (μ[(HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] ▷ _) ≫ actHom =
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ actHom) ≫ actHom
  left_mul_law :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    letI := originalSourceGrpObjInDisc hX hF B
    (μ[(HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] ▷ _) ≫ leftActHom =
    (α_ _ _ _).hom ≫ (_ ◁ leftActHom) ≫ leftActHom
  orbitMap :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ⊗
      (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ)) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ⟶
    (HomotopyCategory.mk (discreteObj seqAction.action.isTruncPair) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))
  orbitMap_fst :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    orbitMap ≫ homMk (discreteEdgeOf seqAction.action.pairFst seqAction.action.isTruncPair
        (L.isTruncatedObject_rel 0)) =
      snd _ _ ≫ homMk tDisc
  orbitMap_snd :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    orbitMap ≫ homMk (discreteEdgeOf seqAction.action.pairSnd seqAction.action.isTruncPair
        (L.isTruncatedObject_rel 0)) =
      actHom ≫ homMk tDisc
  orbit_effectiveEpi : CategoryTheory.EffectiveEpi orbitMap

private theorem isMonHom_of_grpObj_eq {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y : C} [GrpObj X] {G₁ G₂ : GrpObj Y} (hG : G₁ = G₂) {f : X ⟶ Y}
    (hf : letI := G₂; IsMonHom f) : letI := G₁; IsMonHom f := by
  subst hG; exact hf

section TransportLaws

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]
  {G F G' F' : C} [GrpObj G] [GrpObj G']
  {s : G ⟶ G'} {t : F ⟶ F'} [Mono t] {a : G ⊗ F ⟶ F} {b : G' ⊗ F' ⟶ F'}

private theorem transport_unit (hs : IsMonHom s) (ha : a ≫ t = (s ⊗ₘ t) ≫ b)
    (hb : (λ_ F').inv ≫ (η[G'] ▷ F') ≫ b = 𝟙 F') :
    (λ_ F).inv ≫ (η[G] ▷ F) ≫ a = 𝟙 F := by
  apply (cancel_mono t).1
  rw [Category.id_comp, Category.assoc, Category.assoc, ha,
    whiskerRight_comp_tensorHom_assoc, hs.one_hom, leftUnitor_inv_comp_tensorHom_assoc,
    hb, Category.comp_id]

private theorem transport_right_mul (hs : IsMonHom s) (ha : a ≫ t = (s ⊗ₘ t) ≫ b)
    (hb : (μ[G'] ▷ F') ≫ b =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ b) ≫ b) :
    (μ[G] ▷ F) ≫ a =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ a) ≫ a := by
  apply (cancel_mono t).1
  rw [Category.assoc, ha, Category.assoc, ha, whiskerRight_comp_tensorHom_assoc,
    hs.mul_hom, ← tensorHom_comp_whiskerRight_assoc, hb, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [lift_map, comp_lift, Category.assoc _ a t, ha, ← Category.assoc _ (s ⊗ₘ t), lift_map,
    ← Category.assoc _ _ b, comp_lift]
  simp only [Category.assoc, tensorHom_fst_assoc, tensorHom_fst, tensorHom_snd]

private theorem transport_left_mul (hs : IsMonHom s) (ha : a ≫ t = (s ⊗ₘ t) ≫ b)
    (hb : (μ[G'] ▷ F') ≫ b = (α_ G' G' F').hom ≫ (G' ◁ b) ≫ b) :
    (μ[G] ▷ F) ≫ a = (α_ G G F).hom ≫ (G ◁ a) ≫ a := by
  apply (cancel_mono t).1
  rw [Category.assoc, ha, Category.assoc, Category.assoc, ha,
    whiskerRight_comp_tensorHom_assoc, hs.mul_hom, ← tensorHom_comp_whiskerRight_assoc,
    hb, associator_naturality_assoc, whiskerLeft_comp_tensorHom_assoc, ha,
    tensorHom_comp_whiskerLeft_assoc]

end TransportLaws

set_option maxHeartbeats 900000 in
/-- Transport both actions along prescribed comparison edges, retaining the edges
so the incident maps can use the same witnesses. -/
private theorem transport_degreeZeroGroupAction
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∀
      (s' : Edge ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) (L.pullObj 1).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj 0).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
          HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (sDisc : Edge (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated)
          (discreteObj (L.isTruncatedObject_pull 1)))
      (tDisc : Edge (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
          (discreteObj (L.isTruncatedObject_rel 0)))
      (_hs'Iso : IsIso (homMk s')) (_ht'Iso : IsIso (homMk t'))
      (_hBdry : homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap 0).edge)
      (_hTargetPt : eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj 0).point)
      (_hsDiscInv : Nonempty sDisc.InvStruct) (_htDiscInv : Nonempty tDisc.InvStruct)
      (_hDiscBdry : homMk B.discEdge ≫ homMk tDisc =
        homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap 0).edge
          (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0)))
      (_hs'Mon : letI := originalSourceGrpObj hX hF B
                 letI := canonicalTrianglePullGrpObj hX L
                 IsMonHom (homMk s'))
      (_hsDiscMon : letI := originalSourceGrpObjInDisc hX hF B
                    letI := canonicalTrianglePullGrpObjInDisc hX L
                    IsMonHom (homMk sDisc)),
    ∃ (R : ReconciledOriginalGroupAction hX hF B L)
      (RDisc : ReconciledOriginalGroupActionInDisc hX hF B L),
      R.s' = s' ∧ R.t' = t' ∧ RDisc.sDisc = sDisc ∧ RDisc.tDisc = tDisc := by
  let : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  intro a₀ s' t' eId sDisc tDisc hs'Iso ht'Iso hBdry hTargetPt hsDiscInv htDiscInv
    hDiscBdry hs'Mon hsDiscMon
  obtain ⟨A_L, ADisc_L, hAL_grp, hADisc_grp⟩ := exists_canonicalTriangleGroupAction hX L
  have : IsIso (homMk s') := hs'Iso
  have : IsIso (homMk t') := ht'Iso
  have hsDiscIso : IsIso (homMk sDisc) := (isIso_homMk_iff_nonempty_invStruct sDisc).2 hsDiscInv
  have htDiscIso : IsIso (homMk tDisc) := (isIso_homMk_iff_nonempty_invStruct tDisc).2 htDiscInv
  have : IsIso (homMk sDisc) := hsDiscIso
  have : IsIso (homMk tDisc) := htDiscIso
  -- Transport `A_L` along `(s', t')` in `ho(pointSlice X x)`!
  let G_orig := HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
    ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))
  let F_orig := HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object)
  let _ : GrpObj G_orig := originalSourceGrpObj hX hF B
  let _ : GrpObj (HomotopyCategory.mk (L.pullObj 1).obj) := A_L.grpObj
  have hs'MonA : IsMonHom (homMk s') := isMonHom_of_grpObj_eq hAL_grp hs'Mon
  have hs'Inv : ι[G_orig] ≫ homMk s' = homMk s' ≫ ι[HomotopyCategory.mk (L.pullObj 1).obj] :=
    GrpObj.inv_hom (homMk s')
  let actOrig : G_orig ⊗ F_orig ⟶ F_orig :=
    (homMk s' ⊗ₘ homMk t') ≫ A_L.actHom ≫ inv (homMk t')
  let leftActOrig : G_orig ⊗ F_orig ⟶ F_orig := (ι[G_orig] ▷ F_orig) ≫ actOrig
  have hActEq : actOrig ≫ homMk t' = (homMk s' ⊗ₘ homMk t') ≫ A_L.actHom := by
    dsimp only [actOrig]; simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hLeftActEq : leftActOrig ≫ homMk t' = (homMk s' ⊗ₘ homMk t') ≫ A_L.leftActHom := by
    dsimp only [leftActOrig, PointedDegreeZeroGroupAction.leftActHom]
    rw [Category.assoc, hActEq, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, hs'Inv]
  have hRightUnit := transport_unit hs'MonA hActEq A_L.right_unit_law
  have hLeftUnit := transport_unit hs'MonA hLeftActEq A_L.left_unit_law
  have hRightMul := transport_right_mul hs'MonA hActEq A_L.right_mul_law
  have hLeftMul := transport_left_mul hs'MonA hLeftActEq A_L.left_mul_law
  let tgtPt : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶ F_orig :=
    eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
      homMk (υ.unit.map (triangleBoundaryProjection σ))
  have hTgtPt : tgtPt ≫ homMk t' = homMk (L.relObj 0).point := by
    dsimp only [tgtPt]; simpa only [Category.assoc] using hTargetPt
  let tId := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
  have hRightDelta : lift (𝟙 G_orig) (tId.from G_orig ≫ tgtPt) ≫ actOrig = homMk B.boundary := by
    apply (cancel_mono (homMk t')).1
    rw [Category.assoc, hActEq, hBdry, ← Category.assoc, lift_map, Category.id_comp,
      Category.assoc, hTgtPt]
    have hFrom : tId.from G_orig = homMk s' ≫ homMk A_L.action.toTermG := tId.hom_ext _ _
    rw [hFrom, Category.assoc (homMk s')]
    have hLift : lift (homMk s') (homMk s' ≫ homMk A_L.action.toTermG ≫ homMk (L.relObj 0).point) =
        homMk s' ≫ lift (𝟙 _) (homMk A_L.action.toTermG ≫ homMk (L.relObj 0).point) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hLift, Category.assoc]
    have hDeltaL : lift (𝟙 (HomotopyCategory.mk (L.pullObj 1).obj))
        (homMk A_L.action.toTermG ≫ homMk (L.relObj 0).point) ≫ A_L.actHom =
        homMk (L.δMap 0).edge := by
      obtain ⟨u₀, hu⟩ := exists_edge_of_homotopyCategory_hom
        (lift (𝟙 (HomotopyCategory.mk (L.pullObj 1).obj))
          (homMk A_L.action.toTermG ≫ homMk (L.relObj 0).point) ≫ A_L.prodIso.inv)
      let u : Edge (L.pullObj 1).obj A_L.action.prodObj := u₀
      have hu' : homMk u = lift (𝟙 _) (homMk A_L.action.toTermG ≫ homMk (L.relObj 0).point) ≫
          A_L.prodIso.inv := hu
      have hD := A_L.action.delta_law u
        (by rw [hu', Category.assoc, ← A_L.prodIso_fst, Iso.inv_hom_id_assoc, lift_fst])
        (by rw [hu', Category.assoc, ← A_L.prodIso_snd, Iso.inv_hom_id_assoc, lift_snd])
      rw [PointedDegreeZeroGroupAction.actHom, ← Category.assoc, ← hu']; exact hD
    rw [hDeltaL]
  have hLeftDelta : lift (𝟙 G_orig) (tId.from G_orig ≫ tgtPt) ≫ leftActOrig =
      ι[G_orig] ≫ homMk B.boundary := by
    apply (cancel_mono (homMk t')).1
    rw [Category.assoc, hLeftActEq, Category.assoc, hBdry, ← Category.assoc ι[G_orig], hs'Inv,
      Category.assoc, ← Category.assoc (lift _ _), lift_map, Category.id_comp, Category.assoc,
      hTgtPt]
    have hFrom : tId.from G_orig = homMk s' ≫ homMk A_L.action.toTermG := tId.hom_ext _ _
    rw [hFrom, Category.assoc (homMk s')]
    have hLift : lift (homMk s') (homMk s' ≫ homMk A_L.action.toTermG ≫ homMk (L.relObj 0).point) =
        homMk s' ≫ lift (𝟙 _) (homMk A_L.action.toTermG ≫ homMk (L.relObj 0).point) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hLift, Category.assoc, A_L.left_delta_inv_law (isFinal_overcategoryVertex_id x)]
  have hRightInv : actOrig ≫ homMk t' ≫ homMk (L.iMap 0).edge =
      snd _ _ ≫ homMk t' ≫ homMk (L.iMap 0).edge := by
    rw [← Category.assoc, hActEq, Category.assoc, PointedDegreeZeroGroupAction.actHom,
      Category.assoc, A_L.action.inv_law, ← A_L.prodIso_snd, ← Category.assoc A_L.prodIso.inv,
      Iso.inv_hom_id_assoc, ← Category.assoc, tensorHom_snd, Category.assoc]
  have hLeftInv : leftActOrig ≫ homMk t' ≫ homMk (L.iMap 0).edge =
      snd _ _ ≫ homMk t' ≫ homMk (L.iMap 0).edge := by
    rw [← Category.assoc, hLeftActEq, Category.assoc, A_L.left_inv_law, ← Category.assoc,
      tensorHom_snd, Category.assoc]
  -- Now transport `ADisc_L` along `(sDisc, tDisc)` in `Disc(X_{/x})`!
  let Gd : discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x) :=
    HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated)
  let Fd : discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x) :=
    HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
  let _ : GrpObj Gd := originalSourceGrpObjInDisc hX hF B
  let _ : GrpObj (HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull 1)) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) := ADisc_L.grpObj
  have hsDiscMonA : IsMonHom (homMk sDisc) := isMonHom_of_grpObj_eq hADisc_grp hsDiscMon
  have hsDiscInv_inv : ι[Gd] ≫ homMk sDisc =
      homMk sDisc ≫ ι[(HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull 1)) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :=
    GrpObj.inv_hom (homMk sDisc)
  let actDisc : Gd ⊗ Fd ⟶ Fd := (homMk sDisc ⊗ₘ homMk tDisc) ≫ ADisc_L.actHom ≫ inv (homMk tDisc)
  let leftActDisc : Gd ⊗ Fd ⟶ Fd := (ι[Gd] ▷ Fd) ≫ actDisc
  have hActDiscEq : actDisc ≫ homMk tDisc = (homMk sDisc ⊗ₘ homMk tDisc) ≫ ADisc_L.actHom := by
    dsimp only [actDisc]; simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hLeftActDiscEq : leftActDisc ≫ homMk tDisc =
      (homMk sDisc ⊗ₘ homMk tDisc) ≫ ADisc_L.leftActHom := by
    dsimp only [leftActDisc, PointedDegreeZeroGroupActionInDisc.leftActHom]
    rw [Category.assoc, hActDiscEq, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight, hsDiscInv_inv]
  have hRightUnitDisc := transport_unit hsDiscMonA hActDiscEq ADisc_L.right_unit_law
  have hLeftUnitDisc := transport_unit hsDiscMonA hLeftActDiscEq ADisc_L.left_unit_law
  have hRightMulDisc := transport_right_mul hsDiscMonA hActDiscEq ADisc_L.right_mul_law
  have hLeftMulDisc := transport_left_mul hsDiscMonA hLeftActDiscEq ADisc_L.left_mul_law
  let orbitDisc := (homMk sDisc ⊗ₘ homMk tDisc) ≫ ADisc_L.prodIso.inv ≫
    homMk (discreteEdgeOf ADisc_L.action.orbitMap ADisc_L.action.isTruncProd
      ADisc_L.action.isTruncPair)
  have hOrbitEpi : CategoryTheory.EffectiveEpi orbitDisc := by
    let _ := ADisc_L.action.orbit_effectiveEpi
    dsimp only [orbitDisc]
    rw [← Category.assoc]
    infer_instance
  have hOrbitFst : orbitDisc ≫ homMk (discreteEdgeOf ADisc_L.action.pairFst
      ADisc_L.action.isTruncPair (L.isTruncatedObject_rel 0)) = snd _ _ ≫ homMk tDisc := by
    dsimp only [orbitDisc]
    rw [Category.assoc, Category.assoc, ADisc_L.action.orbitMap_fst, ← ADisc_L.prodIso_snd,
      ← Category.assoc ADisc_L.prodIso.inv, Iso.inv_hom_id, Category.id_comp, tensorHom_snd]
  have hOrbitSnd : orbitDisc ≫ homMk (discreteEdgeOf ADisc_L.action.pairSnd
      ADisc_L.action.isTruncPair (L.isTruncatedObject_rel 0)) = actDisc ≫ homMk tDisc := by
    dsimp only [orbitDisc]
    rw [Category.assoc, Category.assoc, ADisc_L.action.orbitMap_snd, hActDiscEq]
    rfl
  refine ⟨
    { s' := s'
      t' := t'
      isIso_s' := hs'Iso
      isIso_t' := ht'Iso
      seqAction := A_L
      seqAction_grpObj := hAL_grp
      isMonHom_s' := hs'MonA
      boundary_comm := hBdry
      targetPoint := tgtPt
      targetPoint_comm := hTgtPt
      actHom := actOrig
      leftActHom := leftActOrig
      actHom_equivariant := hActEq
      leftActHom_equivariant := hLeftActEq
      right_unit_law := hRightUnit
      left_unit_law := hLeftUnit
      right_mul_law := hRightMul
      left_mul_law := hLeftMul
      right_delta_law := hRightDelta
      left_delta_inv_law := hLeftDelta
      right_inv_law := hRightInv
      left_inv_law := hLeftInv },
    { sDisc := sDisc
      tDisc := tDisc
      inv_sDisc := hsDiscInv
      inv_tDisc := htDiscInv
      seqAction := ADisc_L
      seqAction_grpObj := hADisc_grp
      isMonHom_sDisc := hsDiscMonA
      boundary_comm := hDiscBdry
      actHom := actDisc
      leftActHom := leftActDisc
      actHom_equivariant := hActDiscEq
      leftActHom_equivariant := hLeftActDiscEq
      right_unit_law := hRightUnitDisc
      left_unit_law := hLeftUnitDisc
      right_mul_law := hRightMulDisc
      left_mul_law := hLeftMulDisc
      orbitMap := orbitDisc
      orbitMap_fst := hOrbitFst
      orbitMap_snd := hOrbitSnd
      orbit_effectiveEpi := hOrbitEpi },
    rfl, rfl, rfl, rfl⟩

end TransportedGroupActionIdentification

/-! ### Reflection of a fixed source comparison -/

private theorem faithfulMon {C D : Type*} [Category C] [Category D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Faithful] {A B : C} [GrpObj A] [GrpObj B]
    [GrpObj (F.obj A)] [GrpObj (F.obj B)]
    (ha : ∀ {Z} (u v : Z ⟶ A), F.map (u * v) = F.map u * F.map v)
    (hb : ∀ {Z} (u v : Z ⟶ B), F.map (u * v) = F.map u * F.map v)
    (m : A ⟶ B) (hm : IsMonHom (F.map m)) : IsMonHom m := by
  have mul {Z : C} (u v : Z ⟶ A) : (u * v) ≫ m = (u ≫ m) * (v ≫ m) := by
    apply F.map_injective
    rw [hb, F.map_comp, ha, F.map_comp, F.map_comp, Hom.mul_def, Hom.mul_def,
      Category.assoc, hm.mul_hom, lift_map_assoc]
  apply isMonHom_of_mul_hom m
  simpa only [Hom.mul_def, ← lift_map_assoc, lift_fst_snd, Category.id_comp] using
    mul (fst A A) (snd A A)

private theorem discreteMon {D : SSet.{u + 1}} [D.Quasicategory]
    [CartesianMonoidalCategory D.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory D)]
    {a b : (truncatedObjects 0 D : SSet.{u + 1}) _⦋0⦌}
    (G : GrpObj (HomotopyCategory.mk a.val)) (H : GrpObj (HomotopyCategory.mk b.val))
    (m : (HomotopyCategory.mk a : discreteObjectsCategory D) ⟶ HomotopyCategory.mk b)
    (hm : @IsMonHom D.HomotopyCategory _ _ _ _ G.toMonObj H.toMonObj (discreteHomVal m)) :
    letI := G
    letI := H
    letI := (existsUnique_grpObj_discreteObjectsCategory a).exists.choose
    letI := (existsUnique_grpObj_discreteObjectsCategory b).exists.choose
    IsMonHom m := by
  let := G
  let := H
  let := (existsUnique_grpObj_discreteObjectsCategory a).exists.choose
  let := (existsUnique_grpObj_discreteObjectsCategory b).exists.choose
  let I := mapHomotopyCategory (truncatedObjects 0 D).ι
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 _)).ordinary
  let : I.Faithful := ff.faithful
  let : GrpObj (I.obj (HomotopyCategory.mk a)) := G
  let : GrpObj (I.obj (HomotopyCategory.mk b)) := H
  exact faithfulMon I (existsUnique_grpObj_discreteObjectsCategory a).exists.choose_spec
    (existsUnique_grpObj_discreteObjectsCategory b).exists.choose_spec m hm
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem reflectProductComparison
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    {Hc : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).Cylinder
      (F ≫ (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).sourceInclusion)
      (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).targetInclusion}
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))]
    (sIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex P.evaluation)) ≅ HomotopyCategory.mk (triangleRawPullVertex σ L.seq 1))
    (raw :
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (tIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex υ.evaluation)) ≅ HomotopyCategory.mk (triangleRawRelVertex σ L.seq 0)),
      homMk (triangleBoundaryEdge σ 0 τ P υ) ≫ tIso.hom =
        sIso.hom ≫ triangleRawδ σ L.seq 0 ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫ tIso.hom =
        eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≫
          (mapHomotopyCategory (triangleSliceEquiv h)).map
            ((L.seq.cones.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0)))
    (mon : ∀ (s' : Edge ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) (L.pullObj 1).obj)
        [IsIso (homMk s')],
        homMk B.sourceUnit ≫ homMk s' = sIso.hom ≫ homMk (trianglePullTruncEdge σ L.seq 1) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq 1).symm) →
        letI := originalSourceGrpObj hX (hF := ⟨Hc, hHc⟩) B
        letI := canonicalTrianglePullGrpObj hX L
        IsMonHom (homMk s')) :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    letI := originalSourceGrpObj hX (hF := ⟨Hc, hHc⟩) B
    letI := canonicalTrianglePullGrpObj hX L
    letI := originalSourceGrpObjInDisc hX (hF := ⟨Hc, hHc⟩) B
    letI := canonicalTrianglePullGrpObjInDisc hX L
    ∃ (s : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
          (triangleRawPullVertex σ L.seq 1))
      (t : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation))
          (triangleRawRelVertex σ L.seq 0))
      (s' : Edge ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) (L.pullObj 1).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj 0).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
          HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (sDisc : Edge (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated)
          (discreteObj (L.isTruncatedObject_pull 1)))
      (tDisc : Edge (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
          (discreteObj (L.isTruncatedObject_rel 0))),
      IsIso (homMk s) ∧ IsIso (homMk t) ∧
      IsIso (homMk s') ∧ IsIso (homMk t') ∧
      homMk B.sourceUnit ≫ homMk s' =
        homMk s ≫ homMk (trianglePullTruncEdge σ L.seq 1) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq 1).symm) ∧
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk t ≫ homMk (triangleRelTruncEdge σ L.seq 0) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq 0).symm) ∧
      homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap 0).edge ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj 0).point ∧
      Nonempty sDisc.InvStruct ∧ Nonempty tDisc.InvStruct ∧
      homMk B.discEdge ≫ homMk tDisc =
        homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap 0).edge
          (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0)) ∧
      IsMonHom (homMk s') ∧
      IsMonHom (homMk sDisc) ∧
      toUnit (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) ≫
          η[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] ≫ homMk s' =
        homMk (L.pullObj 1).point ∧
      toUnit (HomotopyCategory.mk (discreteObj
          (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))) :
            discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ≫
          η[(HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
            discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] ≫ homMk sDisc =
        homMk (discreteEdgeOf (L.pullObj 1).point
          (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
          (L.isTruncatedObject_pull 1)) ∧
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
          (homMk sDisc) = homMk s' ∧
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
          (homMk tDisc) = homMk t' := by
  let : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  intro a₀
  have hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F :=
    ⟨Hc, hHc⟩
  let MΦ := mapHomotopyCategory (triangleSliceEquiv h)
  obtain ⟨eId, tIso, hRaw, hPtRaw⟩ := raw
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom sIso.hom
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom tIso.hom
  obtain ⟨r, hr⟩ := exists_edge_of_homotopyCategory_hom (triangleRawδ σ L.seq 0)
  have hsIso : IsIso (homMk s) := hs.symm ▸ inferInstanceAs (IsIso sIso.hom)
  have htIso : IsIso (homMk t) := ht.symm ▸ inferInstanceAs (IsIso tIso.hom)
  let ηPull : Edge (triangleRawPullVertex σ L.seq 1) (L.pullObj 1).obj :=
    (trianglePullTruncEdge σ L.seq 1).ofEq rfl
      (congrArg PointedVertex.obj (L.pullObj_eq 1).symm)
  let θ : Edge (triangleRawRelVertex σ L.seq 0) (L.relObj 0).obj :=
    (triangleRelTruncEdge σ L.seq 0).ofEq rfl
      (congrArg PointedVertex.obj (L.relObj_eq 0).symm)
  have hηPull : IsLocalizationMorphism (truncatedObjectProperty 0 (RelativeHomotopyBoundary.pointSlice X x))
      (SSet.yonedaEquiv.symm ηPull.edge) :=
    isLocalizationMorphism_trianglePullTruncEdge σ L.seq 1
  have hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (RelativeHomotopyBoundary.pointSlice X x))
      (SSet.yonedaEquiv.symm θ.edge) :=
    isLocalizationMorphism_triangleRelTruncEdge σ L.seq 0
  have hηPullEq : homMk ηPull = homMk (trianglePullTruncEdge σ L.seq 1) ≫
      eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq 1).symm) :=
    RelativeHomotopyBoundary.eqToHom_comp_homMk_ofEq _ _
  have hθEq : homMk θ = homMk (triangleRelTruncEdge σ L.seq 0) ≫
      eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq 0).symm) :=
    RelativeHomotopyBoundary.eqToHom_comp_homMk_ofEq _ _
  have hδSq : homMk ηPull ≫ homMk (L.δMap 0).edge = homMk r ≫ homMk θ := by
    have hSq := L.δMap_truncation_square 0
    rw [hηPullEq, hθEq, hr]
    have h1 := congrArg (· ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj)
      (L.relObj_eq 0).symm)) hSq
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h1
  have hrSq : homMk (triangleBoundaryEdge σ 0 τ P υ) ≫ homMk t = homMk s ≫ homMk r := by
    rw [hs, ht, hr]; exact hRaw
  obtain ⟨s', t', hs'Iso, ht'Iso, hs'Sq, ht'Sq, hBdry⟩ :=
    B.exists_reflectedComparison ηPull θ r (L.δMap 0).edge hηPull hθ hδSq s t hsIso htIso hrSq
  -- Step 3: Lift `(s', t')` to `Disc(X_{/x})` (identical to `exists_compare_δMap_disc`)!
  let sDisc : Edge (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated)
      (discreteObj (L.isTruncatedObject_pull 1)) :=
    discreteEdge s' B.sourceTruncated (L.isTruncatedObject_pull 1)
  let tDisc : Edge (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
      (discreteObj (L.isTruncatedObject_rel 0)) :=
    discreteEdge t' (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_rel 0)
  let I := mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 _)).ordinary
  have hSMap : I.map (homMk sDisc) = homMk s' := by
    rw [mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext (discreteEdge_map s' _ _))
  have hTMap : I.map (homMk tDisc) = homMk t' := by
    rw [mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext (discreteEdge_map t' _ _))
  have hsDiscIso : IsIso (homMk sDisc) := discreteEdge_isIso_of_ambient s' B.sourceTruncated (L.isTruncatedObject_pull 1) hs'Iso
  have htDiscIso : IsIso (homMk tDisc) := discreteEdge_isIso_of_ambient t' (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_rel 0) ht'Iso
  have hDiscBdry : homMk B.discEdge ≫ homMk tDisc =
      homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap 0).edge
        (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0)) := by
    apply ff.map_injective
    rw [I.map_comp, I.map_comp, hSMap, hTMap,
      mapHomotopyCategory_ι_homMk_discreteEdgeOf (L.δMap 0).edge _ _]
    have hB : I.map (homMk B.discEdge) = homMk B.boundary := by
      rw [mapHomotopyCategory_map_homMk]
      exact congrArg homMk (Edge.ext B.discEdge_map)
    rw [hB]; exact hBdry
  have hs'Mon : letI := originalSourceGrpObj hX hF B
      letI := canonicalTrianglePullGrpObj hX L
      IsMonHom (homMk s') := by
    apply mon s'
    simpa only [hηPullEq, hs] using hs'Sq
  have hsDiscMon : letI := originalSourceGrpObjInDisc hX hF B
      letI := canonicalTrianglePullGrpObjInDisc hX L
      IsMonHom (homMk sDisc) := by
    refine discreteMon (originalSourceGrpObj hX hF B) (canonicalTrianglePullGrpObj hX L)
      (homMk sDisc) ?_
    exact (congrArg (fun m ↦ @IsMonHom _ _ _ _ _
      (originalSourceGrpObj hX hF B).toMonObj (canonicalTrianglePullGrpObj hX L).toMonObj m)
      hSMap).mpr hs'Mon
  obtain ⟨A, AD, hA, hAD⟩ := exists_canonicalTriangleGroupAction hX L
  have hUnitEq : letI := originalSourceGrpObj hX hF B
      toUnit (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) ≫
          η[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] ≫ homMk s' =
        homMk (L.pullObj 1).point := by
    let : GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))) := originalSourceGrpObj hX hF B
    let : GrpObj (HomotopyCategory.mk (L.pullObj 1).obj) := canonicalTrianglePullGrpObj hX L
    rw [hs'Mon.one_hom, ← hA]
    exact A.unit_eq.symm
  have hUnitEqDisc : letI := originalSourceGrpObjInDisc hX hF B
      toUnit (HomotopyCategory.mk (discreteObj
          (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))) :
            discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ≫
          η[(HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
            discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] ≫ homMk sDisc =
        homMk (discreteEdgeOf (L.pullObj 1).point
          (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
          (L.isTruncatedObject_pull 1)) := by
    let : GrpObj (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) :=
      originalSourceGrpObjInDisc hX hF B
    let : GrpObj (HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull 1)) :
        discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) :=
      canonicalTrianglePullGrpObjInDisc hX L
    rw [hsDiscMon.one_hom, ← hAD]
    exact AD.unit_eq.symm
  have hTargetPt : eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
        homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
      homMk (L.relObj 0).point := by
    rw [ht'Sq, ← Category.assoc (homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀)),
      ← Category.assoc eId.hom, ht, hPtRaw, hθEq]
    have hCommZ : (L.seq.cones.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0) ≫
          homMk (L.seq.relTrunc 0).truncEdge = homMk (L.seq.relObj 0).point := by
      rw [← EdgeLimitCone.homMk_basePointEdge]
      exact (L.seq.relTrunc 0).comm
    have hMap := congrArg MΦ.map hCommZ
    rw [MΦ.map_comp] at hMap
    rw [Category.assoc (eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm))]
    have hTruncMap : homMk (triangleRelTruncEdge σ L.seq 0) =
        MΦ.map (homMk (L.seq.relTrunc 0).truncEdge) :=
      (mapHomotopyCategory_map_homMk (triangleSliceEquiv h) (L.seq.relTrunc 0).truncEdge).symm
    rw [hTruncMap, ← Category.assoc (MΦ.map ((L.seq.cones.fibJoin 0).basePointHom _ _)), hMap]
    rw [mapHomotopyCategory_map_homMk]
    exact (RelativeHomotopyDeltaComparison.homMk_eq_of_edge_eq'
      (triangleSliceEquiv_id h).symm (L.relObj_obj_eq 0)
      (L.relObj 0).point ((L.seq.relObj 0).point.map (triangleSliceEquiv h))
      (L.relObj_point_edge_eq 0)).symm
  exact ⟨s, t, s', t', eId, sDisc, tDisc, hsIso, htIso, hs'Iso, ht'Iso,
    by simpa only [hηPullEq, Category.assoc] using hs'Sq,
    by simpa only [hθEq, Category.assoc] using ht'Sq,
    hBdry, hTargetPt,
    (isIso_homMk_iff_nonempty_invStruct sDisc).1 hsDiscIso,
    (isIso_homMk_iff_nonempty_invStruct tDisc).1 htDiscIso,
    hDiscBdry, hs'Mon, hsDiscMon, hUnitEq, hUnitEqDisc, hSMap, hTMap⟩

section IncidentComparison

open RelativeHomotopyDeltaComparison

set_option backward.isDefEq.respectTransparency false in
private theorem incidentCharts
    {X : SSet.{u + 1}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    (seq : RelativeHomotopySeq (triangleEdgeInSlice σ))
    (s : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (triangleRawPullVertex σ seq (i + 1)))
    (t : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation))
      (triangleRawRelVertex σ seq i)) [IsIso (homMk s)] [IsIso (homMk t)] :
    ∃ C : TriangleHemisphereCharts σ seq i P υ,
      C.outgoing = homMk t ≫ triangleRawI σ seq i ∧
      C.incoming ≫ homMk s = triangleRawJ σ seq (i + 1) := by
  obtain ⟨_, s₀, t₀, C, _, _, hi, hj, _⟩ :=
    triangleBoundaryEdge_compare_triangleRawδ_with_incident σ seq i τ P υ
  let C' : TriangleHemisphereCharts σ seq i P υ :=
    ⟨asIso (homMk s) ≪≫ s₀.symm ≪≫ C.source, asIso (homMk t) ≪≫ t₀.symm ≪≫ C.target⟩
  refine ⟨C', ?_, ?_⟩
  · have he : C'.outgoing = homMk t ≫ t₀.inv ≫ C.outgoing := by
      simp only [C', TriangleHemisphereCharts.outgoing, Iso.trans_hom, asIso_hom,
        Iso.symm_hom, Category.assoc]
    rw [he, hi, Iso.inv_hom_id_assoc]
  · have he : C'.incoming = C.incoming ≫ s₀.hom ≫ inv (homMk s) := by
      simp only [C', TriangleHemisphereCharts.incoming, Iso.trans_inv, asIso_inv,
        Iso.symm_inv, Category.assoc]
    rw [he, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hj]

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : RelativeHomotopyBoundary.pointSlice X y ⟶ RelativeHomotopyBoundary.pointSlice X x}

set_option backward.isDefEq.respectTransparency false in
private theorem reflectIncidentCharts
    (B : OriginalTriangleBoundary σ τ P υ F) (L : RelativeHomotopyTriangleSequence σ)
    (s : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (triangleRawPullVertex σ L.seq (i + 1)))
    (t : Edge ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation))
      (triangleRawRelVertex σ L.seq i))
    (s' : Edge (F.app _ ((sphereSliceProjection g).app _ τ.object)) (L.pullObj (i + 1)).obj)
    (t' : Edge ((triangleBoundaryProjection σ).app _ υ.object) (L.relObj i).obj)
    [IsIso (homMk s)] [IsIso (homMk t)]
    (hs' : homMk B.sourceUnit ≫ homMk s' = homMk s ≫ homMk (pullUnit L (i + 1)))
    (ht' : homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
      homMk t ≫ homMk (relativeUnit L i)) :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (C : TriangleHemisphereCharts σ L.seq i P υ) (I₀ : Edge ((triangleBoundaryProjection σ).app _ υ.object) (L.compObj i).obj)
      (J₀ : Edge (L.compObj (i + 1)).obj (F.app _ ((sphereSliceProjection g).app _ τ.object))),
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk I₀ =
        C.outgoing ≫ homMk (compositeUnit L i) ∧
      homMk (compositeUnit L (i + 1)) ≫ homMk J₀ = C.incoming ≫ homMk B.sourceUnit ∧
      homMk (discreteEdge I₀ (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_comp i)) =
        homMk (discreteEdge t' (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_rel i)) ≫
          homMk (discreteEdge (L.iMap i).edge (L.isTruncatedObject_rel i) (L.isTruncatedObject_comp i)) ∧
      homMk (discreteEdge J₀ (L.isTruncatedObject_comp (i + 1)) B.sourceTruncated) ≫
        homMk (discreteEdge s' B.sourceTruncated (L.isTruncatedObject_pull (i + 1))) =
          homMk (discreteEdge (L.jMap (i + 1)).edge (L.isTruncatedObject_comp (i + 1))
            (L.isTruncatedObject_pull (i + 1))) := by
  let : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨C, hi, hj⟩ := incidentCharts (P := P) (υ := υ) L.seq s t
  obtain ⟨ri, hri⟩ := exists_edge_of_homotopyCategory_hom C.outgoing
  obtain ⟨rj, hrj⟩ := exists_edge_of_homotopyCategory_hom C.incoming
  obtain ⟨I, J, hI, hJ, hiD, hjD⟩ :=
    B.exists_incidentMaps_compare_disc_of_raw L s t s' t' hs' ht' ri rj
      (hri.trans hi) (by rw [hrj]; exact hj)
  rw [hri] at hI
  rw [hrj] at hJ
  exact ⟨C, I, J, hI, hJ, hiD, hjD⟩

end IncidentComparison

private theorem mapIsoHom_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {a b c d : C} {a' d' : D} (p : a' = G.obj a) (q : a = b)
    (e : c ≅ b) (u : c ⟶ d) (r : G.obj d = d') :
    (eqToIso p ≪≫ G.mapIso (eqToIso q ≪≫ e.symm)).hom ≫ G.map u ≫ eqToHom r =
    eqToHom p ≫ G.map (eqToHom q ≫ e.inv ≫ u) ≫ eqToHom r := by
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]

/-- A comparison through two slice equivalences respects the group transported
along their composite, including both endpoint identifications. -/
private theorem grpObjMapEquiv_triangle_iso
    {A B C : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    [CartesianMonoidalCategory A.HomotopyCategory]
    [CartesianMonoidalCategory B.HomotopyCategory]
    [CartesianMonoidalCategory C.HomotopyCategory]
    {Q : A ⟶ C} {Ψ R : A ⟶ B} {Φ : B ⟶ C}
    (hQ : categoricalEquivalences Q) (hΨ : categoricalEquivalences Ψ)
    (hΦ : categoricalEquivalences Φ) (hQR : Q = R ≫ Φ) (hR : R = Ψ)
    {a a' : A _⦋0⦌} {b : B _⦋0⦌} {c : C _⦋0⦌} (ha : a = a')
    (hp : Q.app (op ⦋0⦌) a' = Φ.app (op ⦋0⦌) (R.app (op ⦋0⦌) a'))
    (hr : R.app (op ⦋0⦌) a' = Ψ.app (op ⦋0⦌) a)
    (hc : Φ.app (op ⦋0⦌) b = c)
    (G : GrpObj (HomotopyCategory.mk a)) (H : GrpObj (HomotopyCategory.mk b))
    {v : B _⦋0⦌}
    (e : HomotopyCategory.mk v ≅ HomotopyCategory.mk (Ψ.app (op ⦋0⦌) a))
    (τ : Edge v b)
    (hm : letI := grpObjMapEquiv hΨ G; letI := H; IsMonHom (e.inv ≫ homMk τ)) :
    letI := grpObjMapEquiv hQ (grpObjOfEq ha G)
    letI := grpObjOfEq hc (grpObjMapEquiv hΦ H)
    IsMonHom ((eqToIso (congrArg HomotopyCategory.mk hp) ≪≫
      (mapHomotopyCategory Φ).mapIso (eqToIso (congrArg HomotopyCategory.mk hr) ≪≫ e.symm)).hom ≫
      homMk (τ.map Φ) ≫ eqToHom (congrArg HomotopyCategory.mk hc)) := by
  have h := grpObjMapEquiv_triangle hQ hΨ hΦ hQR hR ha hp hr hc G H _ hm
  have heq := mapIsoHom_eq (mapHomotopyCategory Φ) (congrArg HomotopyCategory.mk hp)
    (congrArg HomotopyCategory.mk hr) e (homMk τ) (congrArg HomotopyCategory.mk hc)
  rw [mapHomotopyCategory_map_homMk] at heq
  erw [heq]
  exact h

private theorem reflectedMon {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsInfinityTopos.{u, u + 1} D) [CartesianMonoidalCategory D.HomotopyCategory]
    {a b c : D _⦋0⦌} {τ : Edge a b}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 D) (SSet.yonedaEquiv.symm τ.edge))
    (G : GrpObj (HomotopyCategory.mk a)) (H : GrpObj (HomotopyCategory.mk b))
    (K : GrpObj (HomotopyCategory.mk c))
    (m : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) [IsIso m]
    (n : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c)
    (h₁ : letI := G; letI := H; IsMonHom (homMk τ))
    (h₂ : letI := G; letI := K; IsMonHom n)
    (h : homMk τ ≫ m = n) : letI := H; letI := K; IsMonHom m := by
  let := G
  let := K
  let e := (asIso m).symm
  let H' := (existsUnique_grpObj_of_iso e).exists.choose
  let : GrpObj (HomotopyCategory.mk b) := H'
  have he : IsMonHom e.hom := (existsUnique_grpObj_of_iso e).exists.choose_spec
  have ht : IsMonHom (homMk τ) := by
    have heq : homMk τ = n ≫ e.hom := by
      change _ = n ≫ inv m
      rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance
  have hH : H = H' := (hD.existsUnique_grpObj_zeroTruncation hτ).unique h₁ ht
  rw [hH]
  exact inferInstanceAs (IsMonHom e.inv)
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
private def productSourceIso
    {X : SSet.{u + 1}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (L : RelativeHomotopyTriangleSequence σ) :
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex P.evaluation)) ≅
      HomotopyCategory.mk (triangleRawPullVertex σ L.seq 1) :=
  let e := triangleEdgeInSlice σ
  let P_cone := evaluatedProductToCotensorSliceProdCone τ P
  let eS := pullShapeIsoSliceProd e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit P_cone (L.seq.cones.pull 1)
  let sIsoZ : HomotopyCategory.mk ((RelativeHomotopyDeltaComparison.boundarySliceToSource e).app
        (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
      HomotopyCategory.mk (L.seq.cones.pullVertex 1) :=
    eqToIso (congrArg HomotopyCategory.mk
      ((congrArg ((RelativeHomotopyDeltaComparison.boundarySliceToSource e).app (op ⦋0⦌))
        (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm).trans
        (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫ eS.symm
  let MΦ := mapHomotopyCategory (triangleSliceEquiv h)
  let hProj := RelativeHomotopyDeltaComparison.triangleBoundaryProjection_eq_comp_triangleSliceEquiv σ
  let hObjP : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation) =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((RelativeHomotopyDeltaComparison.boundarySliceToSource e).app (op ⦋0⦌)
          (overcategoryVertex P.evaluation)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  eqToIso (congrArg HomotopyCategory.mk hObjP) ≪≫ MΦ.mapIso sIsoZ
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
private theorem comparisonMon
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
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
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    (s' : Edge ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) (L.pullObj 1).obj)
    [IsIso (homMk s')]
    (hs'Sq : homMk B.sourceUnit ≫ homMk s' =
        (productSourceIso P L).hom ≫ homMk (trianglePullTruncEdge σ L.seq 1) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq 1).symm)) :
    letI := originalSourceGrpObj hX (hF := ⟨Hc, hHc⟩) B
    letI := canonicalTrianglePullGrpObj hX L
    IsMonHom (homMk s') := by
  have hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F :=
    ⟨Hc, hHc⟩
  let hXz := isInfinityTopos_simplicialOvercategory hX z
  let hXzg := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex g)
  let hXzh := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex h)
  let hBdry := isInfinityTopos_simplicialOvercategory hXzg (overcategoryVertex (triangleEdgeInSlice σ))
  let _ : HasFiniteProducts
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory := hXzg.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex g)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let _ : HasFiniteProducts
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex h)).HomotopyCategory := hXzh.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex h)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let _ : HasFiniteProducts (boundarySlice (triangleEdgeInSlice σ)).HomotopyCategory :=
    hBdry.hasFiniteProducts_homotopyCategory
  let _ : CartesianMonoidalCategory (boundarySlice (triangleEdgeInSlice σ)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let e := triangleEdgeInSlice σ
  let P_cone := evaluatedProductToCotensorSliceProdCone τ P
  let eS := pullShapeIsoSliceProd e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit P_cone (L.seq.cones.pull 1)
  have hProj := RelativeHomotopyDeltaComparison.triangleBoundaryProjection_eq_comp_triangleSliceEquiv σ
  have hObjP : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation) =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((RelativeHomotopyDeltaComparison.boundarySliceToSource e).app (op ⦋0⦌)
          (overcategoryVertex P.evaluation)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  let _ : GrpObj (HomotopyCategory.mk (overcategoryVertex τ.evaluation)) := sphereTruncationEvalGrpObj τ
  let _ : GrpObj (HomotopyCategory.mk (cotensorEvaluation τ.cone τ.cone_restrict (boundaryLastVertex 1))) :=
    sphereEvaluationGrpObj τ.cone_restrict τ.isLimit
  have hGrpP_eq : grpObjOfEq (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P)
        (sliceProdGrpObj e P_cone) =
      grpObjOfEq (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P)
        (sliceProdGrpObj e (evaluatedProductToSliceProdCone P)) := by
    have hAux : ∀ {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
          (overcategoryVertex g)) _⦋0⦌}
        (hw : w₁ = w₂) (G₁ : GrpObj (HomotopyCategory.mk w₁))
        (Q : SliceProdCone e w₁) (hQ : overcategoryVertex Q.ev₁ = overcategoryVertex P.evaluation),
        grpObjOfEq (show overcategoryVertex (hw ▸ Q : SliceProdCone e w₂).ev₁ =
            overcategoryVertex P.evaluation from (by subst hw; exact hQ))
          (by letI : GrpObj (HomotopyCategory.mk w₂) := grpObjOfEq hw G₁
              exact sliceProdGrpObj e (hw ▸ Q : SliceProdCone e w₂)) =
        grpObjOfEq hQ
          (by letI : GrpObj (HomotopyCategory.mk w₁) := G₁
              exact sliceProdGrpObj e Q) := by
      rintro w₁ _ rfl G₁ Q hQ; rfl
    have hSphere : grpObjOfEq (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
        (sphereTruncationEvalGrpObj τ) = sphereEvaluationGrpObj τ.cone_restrict τ.isLimit := by
      have hKey : ∀ {w₁ w₂ : (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
            (overcategoryVertex g)) _⦋0⦌} (hw : w₁ = w₂) (G : GrpObj (HomotopyCategory.mk w₂)),
          grpObjOfEq hw (grpObjOfEq hw.symm G) = G := by
        rintro w₁ _ rfl G; rfl
      exact hKey (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
        (sphereEvaluationGrpObj τ.cone_restrict τ.isLimit)
    have hh := hAux (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
      (sphereTruncationEvalGrpObj τ) (evaluatedProductToSliceProdCone P)
      (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P)
    rw [hSphere] at hh
    exact hh
  let _ : GrpObj (HomotopyCategory.mk (overcategoryVertex P.evaluation)) :=
    grpObjOfEq (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P)
      (sliceProdGrpObj e P_cone)
  let grpP : GrpObj (HomotopyCategory.mk
      ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))) :=
    grpObjMapEquiv (categoricalEquivalences_of_trivialKanFibrations
      (triangleBoundaryProjection_trivialKanFibrations σ))
      (grpObjOfEq (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P)
        (sliceProdGrpObj e P_cone))
  have hGrpP_mul : ∀ {Z : (boundarySlice e).HomotopyCategory}
      (u v : Z ⟶ HomotopyCategory.mk (overcategoryVertex P.evaluation)),
      letI := grpObjOfEq (overcategoryVertex_evaluatedProductToSliceProdCone_ev₁ P)
        (sliceProdGrpObj e (evaluatedProductToSliceProdCone P))
      letI : GrpObj ((mapHomotopyCategory (triangleBoundaryProjection σ)).obj
          (HomotopyCategory.mk (overcategoryVertex P.evaluation))) := grpP
      (mapHomotopyCategory (triangleBoundaryProjection σ)).map (u * v) =
      (mapHomotopyCategory (triangleBoundaryProjection σ)).map u *
      (mapHomotopyCategory (triangleBoundaryProjection σ)).map v := by
    rw [← hGrpP_eq]
    exact grpObjMapEquiv_mul (categoricalEquivalences_of_trivialKanFibrations
      (triangleBoundaryProjection_trivialKanFibrations σ)) _
  have hCompMon : letI := grpP; letI := originalSourceEvalGrpObj hX (f := f) τ F hF
      IsMonHom (homMk B.comparison) :=
    isMonHom_originalCartesianSourceClass hX σ τ P hHc B hCart grpP hGrpP_mul
  have hOrigUnitMon : letI := originalSourceEvalGrpObj hX (f := f) τ F hF
      letI := originalSourceGrpObj hX hF B
      IsMonHom (homMk (originalSphereUnit τ (typedSlicePullback f F))) :=
    originalSphereUnit_isMonHom hX hF B
  have hSrcUnitMon : letI := grpP; letI := originalSourceGrpObj hX hF B
      IsMonHom (homMk B.sourceUnit) := by
    let : GrpObj (HomotopyCategory.mk
        ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))) := grpP
    let : GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))) :=
      originalSourceEvalGrpObj hX (f := f) τ F hF
    let : GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
        ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))) := originalSourceGrpObj hX hF B
    rw [← HomotopyCategory.homMk_comp_homMk B.sourceUnitTriangle]
    exact @instIsMonHomComp _ _ _ _ _ _ _ _ _ (homMk B.comparison)
      (homMk (originalSphereUnit τ (typedSlicePullback f F))) hCompMon hOrigUnitMon
  have hRightMon : letI := grpP; letI := canonicalTrianglePullGrpObj hX L
      IsMonHom ((productSourceIso P L).hom ≫ homMk (trianglePullTruncEdge σ L.seq 1) ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq 1).symm)) := by
    let grpProjP_cone := grpObjMapEquiv (categoricalEquivalences_iterSliceToSource e)
      (sliceProdGrpObj e P_cone)
    let grpRawZ := pullShapeRawGrpObj hXz e τ.cone_restrict τ.isLimit P_cone (L.seq.cones.pull 1)
    let : GrpObj (HomotopyCategory.mk ((iterSliceToSource e).app (op ⦋0⦌)
        (overcategoryVertex P_cone.ev₁))) := grpProjP_cone
    let : GrpObj (HomotopyCategory.mk (L.seq.cones.pullVertex 1)) := grpRawZ
    let : GrpObj (HomotopyCategory.mk (L.seq.pullObj 1).obj) := canonicalPullObjGrpObj hXz L.seq
    have heS : IsMonHom eS.inv := (existsUnique_grpObj_of_iso eS.symm).exists.choose_spec
    have hτZ_mon : letI := grpRawZ; letI := canonicalPullObjGrpObj hXz L.seq
        IsMonHom (homMk (L.seq.pullTrunc 1).truncEdge) :=
      canonicalPullObjGrpObj_isMonHom_trunc hXz L.seq τ.cone_restrict τ.isLimit P_cone
    have hm : IsMonHom (eS.inv ≫ homMk (L.seq.pullTrunc 1).truncEdge) :=
      instIsMonHomComp _ _
    exact grpObjMapEquiv_triangle_iso
      (categoricalEquivalences_of_trivialKanFibrations (triangleBoundaryProjection_trivialKanFibrations σ))
      (categoricalEquivalences_iterSliceToSource e) (categoricalEquivalences_triangleSliceEquiv h)
      hProj (boundarySliceToSource_eq_iterSliceToSource e)
      (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P) hObjP
      ((congrArg ((RelativeHomotopyDeltaComparison.boundarySliceToSource e).app (op ⦋0⦌))
        (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm).trans
        (boundarySliceToSource_eq_iterSliceToSource_app e _))
      (L.pullObj_obj_eq 1).symm (sliceProdGrpObj e P_cone) (canonicalPullObjGrpObj hXz L.seq) eS (L.seq.pullTrunc 1).truncEdge hm
  exact reflectedMon (isInfinityTopos_simplicialOvercategory hX x) (τ := B.sourceUnit) B.sourceIsLocalization
    grpP (originalSourceGrpObj hX hF B) (canonicalTrianglePullGrpObj hX L) (homMk s')
    _ hSrcUnitMon hRightMon hs'Sq

set_option maxHeartbeats 2400000 in
/-- **Reconciliation of the source sphere group law on the exact fixed pullback comparison
(HTT Remark 6.5.1.5, printed pp. 660–661):**
for any ∞-topos `X`, composable triangle `σ : Edge.CompStruct f g h`, degree-0 original triangle
boundary `B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)` using the fixed Cartesian
source comparison (`IsCartesianSourceComparison`), and any `L : RelativeHomotopyTriangleSequence σ`,
there exist comparison isomorphisms `(s, t, s', t', eId, sDisc, tDisc)` satisfying ALL boundary,
unit, and basepoint comparison equations of `OriginalTriangleBoundary.exists_compare_δMap` and
`exists_compare_δMap_disc`, AND simultaneously making BOTH `homMk s'` (in `ho(pointSlice X x)`)
and `homMk sDisc` (in `Disc(X_{/x})`) group object isomorphisms (`IsMonHom` — matching both
multiplication and unit) from the canonical pulled-back sphere `GrpObj` on the original source
object to the canonical `RelativeHomotopyDegreeZeroActionMult` `GrpObj` on `L.pullObj 1`. -/
theorem _root_.HigherToposTheory.RelativeHomotopyBoundary.OriginalTriangleBoundary.exists_reconcile_sourceGroup_and_δMap
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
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
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    letI := originalSourceGrpObj hX (hF := ⟨Hc, hHc⟩) B
    letI := canonicalTrianglePullGrpObj hX L
    letI := originalSourceGrpObjInDisc hX (hF := ⟨Hc, hHc⟩) B
    letI := canonicalTrianglePullGrpObjInDisc hX L
    ∃ (s : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
          (triangleRawPullVertex σ L.seq 1))
      (t : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation))
          (triangleRawRelVertex σ L.seq 0))
      (s' : Edge ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) (L.pullObj 1).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj 0).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
          HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (sDisc : Edge (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated)
          (discreteObj (L.isTruncatedObject_pull 1)))
      (tDisc : Edge (RelativeHomotopyBoundary.discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
          (discreteObj (L.isTruncatedObject_rel 0))),
      IsIso (homMk s) ∧ IsIso (homMk t) ∧
      IsIso (homMk s') ∧ IsIso (homMk t') ∧
      homMk B.sourceUnit ≫ homMk s' =
        homMk s ≫ homMk (trianglePullTruncEdge σ L.seq 1) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq 1).symm) ∧
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk t ≫ homMk (triangleRelTruncEdge σ L.seq 0) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq 0).symm) ∧
      homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap 0).edge ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj 0).point ∧
      Nonempty sDisc.InvStruct ∧ Nonempty tDisc.InvStruct ∧
      homMk B.discEdge ≫ homMk tDisc =
        homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap 0).edge
          (L.isTruncatedObject_pull 1) (L.isTruncatedObject_rel 0)) ∧
      IsMonHom (homMk s') ∧
      IsMonHom (homMk sDisc) ∧
      toUnit (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) ≫
          η[HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))] ≫ homMk s' =
        homMk (L.pullObj 1).point ∧
      toUnit (HomotopyCategory.mk (discreteObj
          (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))) :
            discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) ≫
          η[(HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
            discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] ≫ homMk sDisc =
        homMk (discreteEdgeOf (L.pullObj 1).point
          (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
          (L.isTruncatedObject_pull 1)) ∧
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
          (homMk sDisc) = homMk s' ∧
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
          (homMk tDisc) = homMk t' := by
  have hn := nativeBoundaryEdge_compare_rawδ_pullShape (triangleEdgeInSlice σ) L.seq.cones τ P υ
  have hr := compareRaw (σ := σ) (P := P) (υ := υ) L.seq
    (overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))) _ hn
  exact reflectProductComparison hX hHc B L (productSourceIso P L) hr
    (comparisonMon hX hHc B hCart L)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The two actions, their orbit maps and both incident maps use the same
comparison edges. The incident maps reflect the restrictions of the two
hemispheres along the given truncation units. -/
theorem _root_.HigherToposTheory.RelativeHomotopyBoundary.OriginalTriangleBoundary.exists_reconciled_degreeZeroGroupAction_with_incident
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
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
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (R : ReconciledOriginalGroupAction hX ⟨Hc, hHc⟩ B L)
      (RDisc : ReconciledOriginalGroupActionInDisc hX ⟨Hc, hHc⟩ B L)
      (C : RelativeHomotopyDeltaComparison.TriangleHemisphereCharts σ L.seq 0 P υ)
      (outgoing : Edge ((triangleBoundaryProjection σ).app _ υ.object) (L.compObj 0).obj)
      (incoming : Edge (L.compObj 1).obj ((typedSlicePullback f F).app _ ((sphereSliceProjection g).app _ τ.object))),
      let hS := B.sourceTruncated
      let hT := OriginalTriangleBoundary.targetTruncated σ υ
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
        (homMk RDisc.sDisc) = homMk R.s' ∧
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
        (homMk RDisc.tDisc) = homMk R.t' ∧
      homMk (discreteEdge outgoing hT (L.isTruncatedObject_comp 0)) =
        homMk RDisc.tDisc ≫ homMk (discreteEdge (L.iMap 0).edge
          (L.isTruncatedObject_rel 0) (L.isTruncatedObject_comp 0)) ∧
      homMk (discreteEdge incoming (L.isTruncatedObject_comp 1) hS) ≫ homMk RDisc.sDisc =
        homMk (discreteEdge (L.jMap 1).edge (L.isTruncatedObject_comp 1) (L.isTruncatedObject_pull 1)) ∧
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk outgoing =
        C.outgoing ≫ homMk (triangleCompTruncEdge σ L.seq 0) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq 0).symm) ∧
      (homMk (triangleCompTruncEdge σ L.seq 1) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq 1).symm)) ≫
        homMk incoming = C.incoming ≫ homMk B.sourceUnit := by
  let : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F :=
    ⟨Hc, hHc⟩
  obtain ⟨s, t, s', t', eId, sDisc, tDisc, hsIso, htIso, hs'Iso, ht'Iso, hsU, htU, hBdry, hTargetPt,
      hsDiscInv, htDiscInv, hDiscBdry, hs'Mon, hsDiscMon, _, _, hsDiscEq, htDiscEq⟩ :=
    B.exists_reconcile_sourceGroup_and_δMap hX hHc hCart L
  obtain ⟨R, RDisc, hs, ht, hsD, htD⟩ :=
    transport_degreeZeroGroupAction hX hF B L s' t' eId sDisc tDisc hs'Iso ht'Iso
      hBdry hTargetPt hsDiscInv htDiscInv hDiscBdry hs'Mon hsDiscMon
  have hsU' : homMk B.sourceUnit ≫ homMk s' = homMk s ≫ homMk (pullUnit L 1) := by
    simpa only [eqToHom_comp_homMk_ofEq] using hsU
  have htU' : homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
      homMk t ≫ homMk (relativeUnit L 0) := by
    simpa only [eqToHom_comp_homMk_ofEq] using htU
  obtain ⟨C, I, J, hI, hJ, hi, hj⟩ := reflectIncidentCharts B L s t s' t' hsU' htU'
  let U := mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι
  obtain ⟨ff⟩ : Nonempty U.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 _)).ordinary
  refine ⟨R, RDisc, C, I, J, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsD, hs]; exact hsDiscEq
  · rw [htD, ht]; exact htDiscEq
  · have he : homMk tDisc = homMk (discreteEdge t'
        (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_rel 0)) := by
      apply ff.map_injective
      rw [htDiscEq, mapHomotopyCategory_map_homMk]
      exact congrArg homMk (Edge.ext (discreteEdge_map t' _ _)).symm
    rw [htD, he]; exact hi
  · have he : homMk sDisc = homMk (discreteEdge s' B.sourceTruncated (L.isTruncatedObject_pull 1)) := by
      apply ff.map_injective
      rw [hsDiscEq, mapHomotopyCategory_map_homMk]
      exact congrArg homMk (Edge.ext (discreteEdge_map s' _ _)).symm
    rw [hsD, he]; exact hj
  · simpa only [compositeUnit, eqToHom_comp_homMk_ofEq] using hI
  · simpa only [compositeUnit, eqToHom_comp_homMk_ofEq] using hJ

set_option maxHeartbeats 900000 in
/-- **Transported degree-0 group action on fixed original triangle boundary data
(HTT Remark 6.5.1.5, printed pp. 660–661):**
given any `OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)` with the fixed Cartesian
source comparison (`IsCartesianSourceComparison`) and any `L : RelativeHomotopyTriangleSequence σ`,
produces the reconciled transported group actions `ReconciledOriginalGroupAction` (in
`ho(pointSlice X x)`) and `ReconciledOriginalGroupActionInDisc` (in `Disc(X_{/x})`) on the exact
same fixed comparison `(s', t')` / `(sDisc, tDisc)`. -/
theorem _root_.HigherToposTheory.RelativeHomotopyBoundary.OriginalTriangleBoundary.exists_reconciled_degreeZeroGroupAction
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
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
    (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    ∃ (R : ReconciledOriginalGroupAction hX ⟨Hc, hHc⟩ B L)
      (RDisc : ReconciledOriginalGroupActionInDisc hX ⟨Hc, hHc⟩ B L),
      letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
        (homMk RDisc.sDisc) = homMk R.s' ∧
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
        (homMk RDisc.tDisc) = homMk R.t' := by
  obtain ⟨R, RD, _, _, _, hs, ht, _⟩ :=
    B.exists_reconciled_degreeZeroGroupAction_with_incident hX hHc hCart L
  exact ⟨R, RD, hs, ht⟩

set_option maxHeartbeats 600000 in
/-- **Unconditional ∞-topos existence of the reconciled original-space degree-0 group action
(HTT Remark 6.5.1.5, printed pp. 660–661):**
for any ∞-topos `X`, any composable triangle `σ : Edge.CompStruct f g h`, and any
`L : RelativeHomotopyTriangleSequence σ`, there exist sphere truncations `τ`, `υ`, evaluated
source product `P`, associated slice pullback `(F, hF)` along `f`, an original triangle boundary
`B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)` with the fixed Cartesian source
comparison, and reconciled transported group actions `R` (in `ho(pointSlice X x)`) and `RDisc`
(in `Disc(X_{/x})`) on the same fixed pullback comparison. -/
theorem _root_.HigherToposTheory.IsInfinityTopos.exists_originalTriangleBoundary_reconciledGroupAction
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    ∃ (τ : SphereTruncation (overcategoryVertex g) 1)
      (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0)
      (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
      (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
      (R : ReconciledOriginalGroupAction hX hF B L)
      (RDisc : ReconciledOriginalGroupActionInDisc hX hF B L),
      letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
        (homMk RDisc.sDisc) = homMk R.s' ∧
      (mapHomotopyCategory (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x)).ι).map
        (homMk RDisc.tDisc) = homMk R.t' := by
  have hPres : IsIndPresentableQuasicategory.{u, u + 1} X :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} X).1
      hX.isPresentableQuasicategory_anyUniverse
  have hXz := isPresentable_pointSlice hPres z
  have hXzg := isPresentable_pointSlice hXz (overcategoryVertex g)
  obtain ⟨τ⟩ := exists_sphereTruncation hXz (overcategoryVertex g) 1
  obtain ⟨P⟩ := exists_evaluatedProduct hXzg (overcategoryVertex τ.evaluation)
    (overcategoryVertex (triangleEdgeInSlice σ))
  obtain ⟨υ⟩ := exists_sphereTruncation hXzg (overcategoryVertex (triangleEdgeInSlice σ)) 0
  obtain ⟨F, hF⟩ := exists_slicePullbackFunctor hX.connectivityAmbient.isCartesianFibration
    (SSet.yonedaEquiv.symm f.edge)
  obtain ⟨Hc, hHc⟩ := hF
  obtain ⟨B, hCart⟩ := exists_originalTriangleBoundary_isCartesianSourceComparison hX σ 0 τ P υ F Hc hHc
  obtain ⟨R, RDisc, hsEq, htEq⟩ := B.exists_reconciled_degreeZeroGroupAction hX hHc hCart L
  exact ⟨τ, P, υ, F, ⟨Hc, hHc⟩, B, R, RDisc, hsEq, htEq⟩

end RelativeHomotopyActionReconciliation

end

end

end HigherToposTheory
