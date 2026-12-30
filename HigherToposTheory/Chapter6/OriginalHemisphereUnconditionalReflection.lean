module

import all HigherToposTheory.Chapter6.OriginalHemisphereUnconditionalAssembly
import all HigherToposTheory.Chapter6.OriginalHemisphereBoundaryReflection

/-!
# Unconditional arbitrary-degree reflected boundary isomorphism in `Disc(spaces/x)`

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). Combines the
unconditional arbitrary-degree (`∀ i : ℕ`, no terminality) lower marked
restriction equality and boundary assembly
(`CommonKanTriangle.exists_originalHemisphereBoundaryAssembly`) with the
Cartesian-source mate uniqueness and `Disc(spaces/x)` reflection theorems
(`OriginalHemisphereCartesianMate`, `OriginalHemisphereBoundaryReflection`).

1. `CommonKanTriangle.exists_originalHemisphereReflectedBoundary`: for
   arbitrary degree `i : ℕ` without any terminality or equator-evaluation
   assumption, and for any `OriginalTriangleBoundary σ τ P υ Fy`, produces:
   - the intrinsic `0`-truncation localization units `(η₀, θ₀)` realizing
     `B.boundary` as the `0`-truncation of `(strictRestrictionEdge p q i).map CX`,
   - and for every choice of `0`-truncation localization units `(η_u, θ_u)` on
     the strict hemisphere source and target in `pointSlice spaces x`, an arrow
     isomorphism `Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫`
     in `HomotopyCategory (truncatedObjects 0 (pointSlice spaces x))`.
2. `CommonKanTriangle.exists_cartesianSource_originalHemisphereReflectedBoundary`:
   specializes to the canonical Cartesian-source boundary record `B.comparison = T.edge`
   for any pullback cylinder `(F_f, Hc_f, hHc_f)` along `f : Edge x y`, adding
   uniqueness of the coherent mate component `η` across all Cartesian-source
   records of `(F_f, Hc_f, hHc_f)` and the projected `B.boundary` unit equation.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

local notation "⟪" e "⟫" => HomotopyCategory.homMk e

set_option maxHeartbeats 1600000 in
/-- **Unconditional arbitrary-degree reflected boundary isomorphism in
`Disc(spaces/x)` (HTT Remark 6.5.1.5, printed p. 660, PDF p. 678).**
For arbitrary degree `i : ℕ` without any terminality or equator-evaluation
assumption, any `CommonKanTriangle R` with an associated pullback functor `F`
along `R.jX`, slice chart `J'`, and `OriginalTriangleBoundary` `B` admits:
- intrinsic `0`-truncation units `(η₀, θ₀)` realizing `B.boundary` as the
  `0`-truncation of `(strictRestrictionEdge p q i).map CX`, and
- an arrow isomorphism `Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫`
  in `Disc(spaces/x)` against every choice of `0`-truncation units `(η_u, θ_u)`
  on the strict hemisphere source and target. -/
theorem CommonKanTriangle.exists_originalHemisphereReflectedBoundary
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (hF : (slicePullbackCorrespondence (edgeMap R.jX)).IsAssociatedRight F)
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F)
    (M : letI := R.pFibration; letI := R.qFibration
      OriginalStrictHemisphereDiagram σ (modelMap R.p) (modelMap R.q) i J')
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    {Fy : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ Fy)
    (CY : nerve (modelObject R.Y) ⟶ pointSlice spaces.{u} y)
    (sphere : letI := R.qFibration
      HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere (modelMap R.q) i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let Qσ := triangleBoundaryProjection σ
    let CX := ambientSliceChart R.X ≫ typedSlicePullback R.jX F
    (∃ (s_src : Edge ((Qσ).app _ (overcategoryVertex P.evaluation))
          (strictChartVertex CX (strictHemisphereSource p q i)))
      (t_src : Edge ((Qσ).app _ (overcategoryVertex υ.evaluation))
          (strictChartVertex CX (strictHemisphereTarget p q i)))
      (η₀ : Edge (strictChartVertex CX (strictHemisphereSource p q i))
          (Fy.app _ ((sphereSliceProjection g).app _ τ.object)))
      (θ₀ : Edge (strictChartVertex CX (strictHemisphereTarget p q i))
          ((Qσ).app _ υ.object)),
      IsIso ⟪s_src⟫ ∧ IsIso ⟪t_src⟫ ∧
      IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
        (SSet.yonedaEquiv.symm η₀.edge) ∧
      IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
        (SSet.yonedaEquiv.symm θ₀.edge) ∧
      ⟪s_src⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ ∧
      ⟪t_src⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map Qσ⟫ ∧
      ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ₀⟫) ∧
    ∀ {A' B' : (pointSlice spaces.{u} x) _⦋0⦌}
      (η_u : Edge (strictChartVertex CX (strictHemisphereSource p q i)) A')
      (θ_u : Edge (strictChartVertex CX (strictHemisphereTarget p q i)) B')
      (hη_u : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
        (SSet.yonedaEquiv.symm η_u.edge))
      (hθ_u : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
        (SSet.yonedaEquiv.symm θ_u.edge)),
      let hA' : IsTruncatedObject 0 A' :=
        ((isLocalizationMorphism_iff_isIso_precompose_edge _ η_u).1 hη_u).1
      let hB' : IsTruncatedObject 0 B' :=
        ((isLocalizationMorphism_iff_isIso_precompose_edge _ θ_u).1 hθ_u).1
      ∃ (δ : Edge A' B')
        (s' : Edge (Fy.app _ ((sphereSliceProjection g).app _ τ.object)) A')
        (t' : Edge ((Qσ).app _ υ.object) B'),
        IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
        ⟪η_u⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ_u⟫ ∧
        ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ ∧
        Nonempty (Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫) := by
  intro hp hq p q Qσ CX
  let : Fibration p := hp
  let : Fibration q := hq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, W, _⟩ :=
    R.exists_originalHemisphereBoundaryAssembly σ i F hF J' hJ' M υ B CY sphere
  refine ⟨exists_intrinsicStrictTruncationUnits_of_hemisphereIdentityComparison σ p q i J' M B
      CX hJ' W, ?_⟩
  intro A' B' η_u θ_u hη_u hθ_u
  obtain ⟨_, _, δ, s', t', _, _, hs', ht', hδ, _, _, hBsq, hDisc⟩ :=
    exists_reflectedStrictBoundaryComparison_of_hemisphereIdentityComparison σ p q i J' M B
      CX hJ' W η_u θ_u hη_u hθ_u
  exact ⟨δ, s', t', hs', ht', hδ, hBsq, hDisc⟩

set_option maxHeartbeats 2400000 in
/-- **Unconditional arbitrary-degree Cartesian-source reflected boundary
isomorphism in `Disc(spaces/x)` (HTT Remark 6.5.1.5, printed p. 660, PDF p. 678).**
Combines `exists_originalTriangleBoundary_with_cartesianSource`,
`transportMateComponent_eq_of_cartesianSource`,
`CommonKanTriangle.exists_originalHemisphereBoundaryAssembly`, and
`OriginalHemisphereBoundaryReflection` for arbitrary degree `i : ℕ` with no
terminality, lower-marked-restriction, or equator-evaluation hypotheses. -/
theorem CommonKanTriangle.exists_cartesianSource_originalHemisphereReflectedBoundary
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (hF : (slicePullbackCorrespondence (edgeMap R.jX)).IsAssociatedRight F)
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F)
    (M : letI := R.pFibration; letI := R.qFibration
      OriginalStrictHemisphereDiagram σ (modelMap R.p) (modelMap R.q) i J')
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (Ff : pullbackRightFunctor f) (Hcf : pullbackRightCylinder f Ff)
    (hHcf : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hcf.hom))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f Ff)).edge))
    (CY : nerve (modelObject R.Y) ⟶ pointSlice spaces.{u} y)
    (sphere : letI := R.qFibration
      HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere (modelMap R.q) i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let eσ := triangleEdgeInSlice σ
    let Qσ := triangleBoundaryProjection σ
    let aσ := strictChartVertex J' (strictHemisphereSource p q i)
    let bσ := strictChartVertex J' (strictHemisphereTarget p q i)
    let CX := ambientSliceChart R.X ≫ typedSlicePullback R.jX F
    ∃ (T : OriginalCartesianSourceClass f Ff Hcf
        ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
        ((Qσ).app _ (overcategoryVertex P.evaluation))
        (originalProductCartesianSquare σ P))
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f Ff))
      (_hB : B.comparison = T.edge)
      (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
      (_hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
      (_hγ : IsIso (fixedSphereTransportClass σ p q i J' (P := P)
        M.product M.product_categorical s))
      (T_tgt : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      (∀ (T' : OriginalCartesianSourceClass f Ff Hcf
          ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
          ((Qσ).app _ (overcategoryVertex P.evaluation))
          (originalProductCartesianSquare σ P))
        (B' : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f Ff)),
        B'.comparison = T'.edge →
        transportMateComponent σ p q i B' CX CY J' hJ' sphere (asIso γ) = η) ∧
      projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ tAbs) ∧
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T_tgt) ≫ t) ≫
          ⟪υ.unit.map Qσ⟫ =
        projectedRepresentedClass Qσ M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory (typedSlicePullback f Ff)).map sphere.hom ≫
          ⟪originalSphereUnit τ (typedSlicePullback f Ff)⟫ ≫
          ⟪B.boundary⟫ ∧
      (∃ (s_src : Edge ((Qσ).app _ (overcategoryVertex P.evaluation))
            (strictChartVertex CX (strictHemisphereSource p q i)))
        (t_src : Edge ((Qσ).app _ (overcategoryVertex υ.evaluation))
            (strictChartVertex CX (strictHemisphereTarget p q i)))
        (η₀ : Edge (strictChartVertex CX (strictHemisphereSource p q i))
            ((typedSlicePullback f Ff).app _ ((sphereSliceProjection g).app _ τ.object)))
        (θ₀ : Edge (strictChartVertex CX (strictHemisphereTarget p q i))
            ((Qσ).app _ υ.object)),
        IsIso ⟪s_src⟫ ∧ IsIso ⟪t_src⟫ ∧
        IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
          (SSet.yonedaEquiv.symm η₀.edge) ∧
        IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
          (SSet.yonedaEquiv.symm θ₀.edge) ∧
        ⟪s_src⟫ ≫ ⟪η₀⟫ = ⟪B.sourceUnit⟫ ∧
        ⟪t_src⟫ ≫ ⟪θ₀⟫ = ⟪υ.unit.map Qσ⟫ ∧
        ⟪η₀⟫ ≫ ⟪B.boundary⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ₀⟫) ∧
      ∀ {A' B' : (pointSlice spaces.{u} x) _⦋0⦌}
        (η_u : Edge (strictChartVertex CX (strictHemisphereSource p q i)) A')
        (θ_u : Edge (strictChartVertex CX (strictHemisphereTarget p q i)) B')
        (hη_u : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
          (SSet.yonedaEquiv.symm η_u.edge))
        (hθ_u : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice spaces.{u} x))
          (SSet.yonedaEquiv.symm θ_u.edge)),
        let hA' : IsTruncatedObject 0 A' :=
          ((isLocalizationMorphism_iff_isIso_precompose_edge _ η_u).1 hη_u).1
        let hB' : IsTruncatedObject 0 B' :=
          ((isLocalizationMorphism_iff_isIso_precompose_edge _ θ_u).1 hθ_u).1
        ∃ (δ : Edge A' B')
          (s' : Edge ((typedSlicePullback f Ff).app _ ((sphereSliceProjection g).app _ τ.object)) A')
          (t' : Edge ((Qσ).app _ υ.object) B'),
          IsIso ⟪s'⟫ ∧ IsIso ⟪t'⟫ ∧
          ⟪η_u⟫ ≫ ⟪δ⟫ = ⟪(strictRestrictionEdge p q i).map CX⟫ ≫ ⟪θ_u⟫ ∧
          ⟪B.boundary⟫ ≫ ⟪t'⟫ = ⟪s'⟫ ≫ ⟪δ⟫ ∧
          Nonempty (Arrow.mk ⟪B.discEdge⟫ ≅ Arrow.mk ⟪discreteEdge δ hA' hB'⟫) := by
  intro hp hq p q eσ Qσ aσ bσ CX
  let : Fibration p := hp
  let : Fibration q := hq
  obtain ⟨T, B, hB⟩ := exists_originalTriangleBoundary_with_cartesianSource σ P
    spaces_arrowTarget_isCartesianFibration Ff Hcf hHcf hθ
  obtain ⟨s, hs, hγ, _, _, _, _, _, T_tgt, tAbs, t, _, W,
      _, _, _, _, _, _, _, _, hLower, hUnit, _, _, _, _⟩ :=
    R.exists_originalHemisphereBoundaryAssembly σ i F hF J' hJ' M υ B CY sphere
  refine ⟨T, B, hB, s, hs, hγ, T_tgt, tAbs, t, ?_, hLower, hUnit,
    exists_intrinsicStrictTruncationUnits_of_hemisphereIdentityComparison σ p q i J' M B
      CX hJ' W, ?_⟩
  · intro T' B' hB'
    exact transportMateComponent_eq_of_cartesianSource σ p q i J' Ff Hcf hHcf T' T B' B hB' hB
      CX CY hJ' sphere (asIso (fixedSphereTransportClass σ p q i J' (P := P)
        M.product M.product_categorical s))
  · intro A' B' η_u θ_u hη_u hθ_u
    obtain ⟨_, _, δ, s', t', _, _, hs', ht', hδ, _, _, hBsq, hDisc⟩ :=
      exists_reflectedStrictBoundaryComparison_of_hemisphereIdentityComparison σ p q i J' M B
        CX hJ' W η_u θ_u hη_u hθ_u
    exact ⟨δ, s', t', hs', ht', hδ, hBsq, hDisc⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
