module

import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.RelativeBandFunctor
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import Mathlib.Data.ZMod.Basic
import all Examples.BandedGerbeMappingSpaces
import all Examples.CohomologyProductFunctoriality
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Moving witness for `RelativeBandFunctor` and `BandedGerbeMappingEquivalence` (HTT 7.2.2.22–7.2.2.25)

Concrete moving (non-final, non-`0`-truncated) witnesses in the genuine `∞`-topos `spaces.{0}`
exercising both placed partial advances for HTT Lemma 7.2.2.25 together:

1. **Relative and fixed band categories on `spaces.{0}` with `A = ℤ/2` (`witness_fixedBand_spaces_Z2`)**:
   For the nontrivial abelian group object `discCommGrp (Multiplicative (ZMod 2))` over the final
   object `ptObj` of `spaces.{0}`, `fixedBandForget` is fibered in groupoids,
   `fixedBandToBase : Band_A(spaces.{0}) ⥤ h(spaces.{0})` is an equivalence of categories, and
   the non-final, non-`0`-truncated `1`-gerbe `xB2 = B(ℤ/2)` lifts to a banded object in
   `FixedBand`.
2. **Arrow-slice mapping diagram & strict vertex-fiber comparisons on `B(ℤ/2)`
   (`witness_B2_arrowSlice_strictFibers`)**:
   On the concrete moving `1`-gerbe `g_B2 : B(ℤ/2) ⟶ 1` and its lifted basepoint section
   `α_B2 : id_1 ⟶ g_B2` in `spaces.{0}_{/1}`, the arrow-slice square `θ' ≫ ψ = ψ' ≫ q`
   commutes strictly, `arrowMappingAmbientToLeftMapping`, `arrowMappingBaseToSourceMapping`, and
   `baseIdRestriction` are trivial Kan fibrations, `arrowTargetEvalAmbient` and
   `arrowTargetEvalBase` are Kan fibrations, and over the identity base vertex `b₀` the strict
   fiber isomorphisms `fiberAmbientIso` and `fiberBaseIso` commute with restriction while the
   triangle comparisons `sliceToTriangleCompositionMap` and `sliceToTrianglePointMap` possess
   simplicial homotopy inverses.
3. **Three-level summand separation & cross-module `Z''` bridge on `B(ℤ/2)`
   (`witness_B2_threeLevel_summand_bridge`)**:
   Viewing `g_B2 : B(ℤ/2) ⟶ 1` as a relative `1`-gerbe vertex `g_u` of `unbandedGerbes spaces.{0} 1`
   with nontrivial `ℤ/2` band category `B = SingleObj (ULift (Multiplicative (ZMod 2)))` and
   `φ = Over.forget c₀`, two distinct bandings `f_A` (`0 ∈ ℤ/2`) and `g_A'` (`1 ∈ ℤ/2`) on the
   same underlying `1`-gerbe strictly separate Level 2 from Level 3 via
   `isFixedBandComponent_over_iff` (honoring Hub `#3662`). Plugging
   `BandedGerbeMappingEquivalence.arrowMappingAmbientToLeftMapping` directly into
   `RelativeBandFunctor.bandedGerbesMappingSummandComparison` yields the commuting trivial Kan
   fibration and simplicial homotopy equivalence `Z'' ⟶ leftMappingSpace f_A f_A`.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory
  HigherToposTheory.BandedGerbeMappingEquivalence
  HigherToposTheory.BandedGerbeMappingSpaces
  HigherToposTheory.BandedGerbeSliceDescent
  HigherToposTheory.CohomologyProductFunctoriality
  HigherToposTheory.GerbeCohomologyClassification
  HigherToposTheory.LowDegreeNonabelianCohomologyDim
  HigherToposTheory.RelativeBandFunctor
  HigherToposTheory.ToposCohomologyGroups
  HigherToposTheory.UndercategoryMappingFiber
  Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint
    componentSubcomplex exists_edge_of_homotopyCategory_hom leftMappingSpace
    leftMappingSpaceMap)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.BandedGerbeMappingSpaces
open HigherToposTheory.Examples.CohomologyProductFunctoriality
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.RelativeBandMappingComparison

noncomputable section

/-! ### 1. Fixed band category `Band_{ℤ/2}(spaces.{0}) ≃ h(spaces.{0})` -/

/-- **Moving `FixedBand` witness in `spaces.{0}` for `A = ℤ/2`:**
`fixedBandForget` is fibered in groupoids, `fixedBandToBase` is an equivalence
`Band_{ℤ/2}(spaces.{0}) ≃ h(spaces.{0})`, and the non-final, non-`0`-truncated `1`-gerbe
`xB2 = B(ℤ/2)` lifts to an object of `FixedBand`. -/
theorem witness_fixedBand_spaces_Z2 :
    letI : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
      ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
    letI : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let A : CommGrp (discreteObjectsCategory spaces.{0}) :=
      discCommGrp (Multiplicative (ZMod 2))
    (finalBandObject isInfinityTopos_spaces.{0} isFinal_ptObj A).base = ptObj ∧
      FiberedInGroupoids (fixedBandForget isInfinityTopos_spaces.{0} isFinal_ptObj A) ∧
      (fixedBandToBase isInfinityTopos_spaces.{0} isFinal_ptObj A).IsEquivalence ∧
      ¬ IsFinal spaces.{0} xB2 ∧
      ¬ IsTruncatedObject 0 xB2 ∧
      IsGerbe 1 xB2 ∧
      ∃ b : FixedBand isInfinityTopos_spaces.{0} isFinal_ptObj A,
        Nonempty ((fixedBandToBase isInfinityTopos_spaces.{0} isFinal_ptObj A).obj b ≅
          HomotopyCategory.mk xB2) := by
  let : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory isInfinityTopos_spaces.{0}
  let : CartesianMonoidalCategory (discreteObjectsCategory spaces.{0}) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory spaces.{0}) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let A : CommGrp (discreteObjectsCategory spaces.{0}) :=
    discCommGrp (Multiplicative (ZMod 2))
  have hEq : (fixedBandToBase isInfinityTopos_spaces.{0} isFinal_ptObj A).IsEquivalence :=
    isEquivalence_fixedBandToBase isInfinityTopos_spaces.{0} isFinal_ptObj A
  refine ⟨finalBandObject_base isInfinityTopos_spaces.{0} isFinal_ptObj A,
    fiberedInGroupoids_fixedBandForget isInfinityTopos_spaces.{0} isFinal_ptObj A,
    hEq, not_isFinal_xB2, not_isTruncatedObject_zero_xB2, isGerbe_one_xB2,
    (fixedBandToBase isInfinityTopos_spaces.{0} isFinal_ptObj A).objPreimage
      (HomotopyCategory.mk xB2),
    ⟨(fixedBandToBase isInfinityTopos_spaces.{0} isFinal_ptObj A).objObjPreimageIso
      (HomotopyCategory.mk xB2)⟩⟩

/-! ### 2. Concrete moving `1`-gerbe `B(ℤ/2) ⟶ 1` and lifted basepoint section in `spaces.{0}_{/1}` -/

/-- The point object `pt` in `spaces.{0}` used by `spacesEdge basepoint` and `spacesEdge (toPt B2)`. -/
abbrev ptVert : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of pt)

/-- The concrete moving `1`-gerbe `B(ℤ/2) ⟶ 1` as a vertex of `spaces.{0}_{/1}`. -/
def gerbeSliceB2 :
    (simplicialOvercategory (SSet.const ptVert : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌ :=
  overcategoryVertex (spacesEdge (toPt B2))

/-- The underlying arrow vertex `B(ℤ/2) ⟶ 1` in `Fun(Δ¹, spaces.{0})`. -/
def gerbeArrowB2 : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) _⦋0⦌ :=
  (overcategoryArrow (SSet.const ptVert)).app (op ⦋0⦌) gerbeSliceB2

private theorem projection_overcategoryVertex {x z : spaces.{0} _⦋0⦌} (f : Edge x z) :
    (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).app
      (op ⦋0⦌) (overcategoryVertex f) = x := by
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (overcategoryArrow_source (SSet.const z : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (op ⦋0⦌)) (overcategoryVertex f)
  change (arrowEndpoint spaces.{0} 0).app (op ⦋0⦌)
      ((overcategoryArrow (SSet.const z)).app (op ⦋0⦌) (overcategoryVertex f)) =
    (simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) (overcategoryVertex f) at h1
  rw [← h1]
  have h2 := (arrowVertexEdge_overcategoryArrow (overcategoryVertex f)).trans
    (overVertexEdgeStruct_overcategoryVertex f)
  have h3 := congrArg (spaces.{0}.δ (1 : Fin 2)) h2
  exact ((arrowVertexEdge _).src_eq.symm.trans h3).trans f.src_eq

/-- Lift the basepoint edge `basepoint : 1 ⟶ B(ℤ/2)` to an explicit section arrow
`α_B2 : ArrowShape ⟶ spaces.{0}_{/1}` from `id_1` to `gerbeSliceB2`. -/
private theorem exists_sectionArrow_B2 :
    ∃ α : ArrowShape.{1} ⟶
        simplicialOvercategory (SSet.const ptVert : (Δ[0] : SSet.{1}) ⟶ spaces.{0}),
      sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id ptVert)) ∧
      targetPoint ≫ α = SSet.const gerbeSliceB2 := by
  let p := simplicialOvercategoryProjection (SSet.const ptVert : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
  let : (simplicialOvercategory (SSet.const ptVert : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (SSet.mapHomotopyCategory p).IsEquivalence :=
    (isCategoricalEquivalence_sliceProjection_of_isFinal isFinal_pt).isEquivalence_mapHomotopyCategory
  let x₀ := overcategoryVertex (Edge.id ptVert)
  have h0 : (SSet.mapHomotopyCategory p).obj (HomotopyCategory.mk x₀) =
      HomotopyCategory.mk ptVert :=
    congrArg HomotopyCategory.mk (projection_overcategoryVertex (Edge.id ptVert))
  have h1 : (SSet.mapHomotopyCategory p).obj (HomotopyCategory.mk gerbeSliceB2) =
      HomotopyCategory.mk xB2 :=
    congrArg HomotopyCategory.mk (projection_overcategoryVertex (spacesEdge (toPt B2)))
  let f : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk gerbeSliceB2 :=
    (SSet.mapHomotopyCategory p).preimage
      (eqToHom h0 ≫ homMk (spacesEdge basepoint) ≫ eqToHom h1.symm)
  obtain ⟨eLift, -⟩ := exists_edge_of_homotopyCategory_hom f
  refine ⟨arrowCone (SSet.yonedaEquiv.symm eLift.edge), ?_, ?_⟩
  · rw [arrowCone, ← Category.assoc, sourcePoint_arrowShapeIso]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact eLift.src_eq
  · rw [arrowCone, ← Category.assoc, targetPoint_arrowShapeIso]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact eLift.tgt_eq

/-- **Moving arrow-slice diagram & strict fiber comparison witness on `B(ℤ/2)` in `spaces.{0}`:**
Exercises `BandedGerbeMappingEquivalence` Sections 1 and 2 on the concrete non-final,
non-`0`-truncated `1`-gerbe `gerbeSliceB2 : B(ℤ/2) ⟶ 1` and lifted basepoint section
`α : id_1 ⟶ gerbeSliceB2`:
- strict commutativity of the arrow-slice square `θ' ≫ ψ = ψ' ≫ q`,
- trivial Kan fibrations `Z' ⟶ Map_{Fun(Δ¹, 𝒮)}(f, g)`, `Z ⟶ Map_𝒮(1, B(ℤ/2))`, and `B'' ⟶ B`,
- Kan fibrations `ψ' : Z' ⟶ B''` and `ψ : Z ⟶ B`,
- strict vertex-fiber isomorphisms `fiberAmbientIso` and `fiberBaseIso` commuting with restriction
  over an explicit base vertex `b₀ : Δ[0] ⟶ baseMappingAmbient ptVert ptVert`,
- simplicial homotopy equivalences `sliceToTriangleCompositionMap` and `sliceToTrianglePointMap`. -/
theorem witness_B2_arrowSlice_strictFibers :
    ¬ IsFinal spaces.{0} xB2 ∧
      ¬ IsTruncatedObject 0 xB2 ∧
      IsGerbe 1 xB2 ∧
      ∃ (α : ArrowShape.{1} ⟶
          simplicialOvercategory (SSet.const ptVert : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (hα₀ : sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id ptVert)))
        (_ : targetPoint ≫ α = SSet.const gerbeSliceB2)
        (b₀ : (Δ[0] : SSet.{1}) ⟶ baseMappingAmbient ptVert ptVert),
        let hg₁ : (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) gerbeArrowB2 = ptVert :=
          overcategoryArrow_app_arrowEndpoint_one ptVert gerbeSliceB2
        arrowPrecompositionMap α gerbeArrowB2 ≫ arrowTargetEvalBase α gerbeArrowB2 hg₁ =
          arrowTargetEvalAmbient α gerbeArrowB2 hg₁ ≫ baseIdRestriction ptVert ptVert ∧
        trivialKanFibrations (arrowMappingAmbientToLeftMapping α gerbeArrowB2) ∧
        trivialKanFibrations (arrowMappingBaseToSourceMapping α hα₀ gerbeArrowB2) ∧
        trivialKanFibrations (baseIdRestriction ptVert ptVert) ∧
        Fibration (arrowTargetEvalAmbient α gerbeArrowB2 hg₁) ∧
        Fibration (arrowTargetEvalBase α gerbeArrowB2 hg₁) ∧
        (fiberAmbientIso α gerbeArrowB2 hg₁ b₀).hom ≫
          simplicialUndercategoryFiberRestrict (sectionInTriangle α b₀) sourcePoint
            (targetInTriangle gerbeArrowB2 hg₁ b₀) =
          pullback.lift
            (pullback.fst (arrowTargetEvalAmbient α gerbeArrowB2 hg₁) b₀ ≫
              arrowPrecompositionMap α gerbeArrowB2)
            (pullback.snd (arrowTargetEvalAmbient α gerbeArrowB2 hg₁) b₀)
            (by
              rw [Category.assoc, arrowPrecompositionMap_comp_arrowTargetEvalBase,
                pullback.condition_assoc]) ≫
          (fiberBaseIso α gerbeArrowB2 hg₁ b₀).hom ∧
        HasSimplicialHomotopyInverse (sliceToTriangleCompositionMap α gerbeSliceB2 b₀) ∧
        HasSimplicialHomotopyInverse
          (sliceToTrianglePointMap α sourcePoint gerbeSliceB2 b₀) := by
  obtain ⟨α, hα₀, hα₁⟩ := exists_sectionArrow_B2
  -- Construct an explicit vertex `b₀ : Δ[0] ⟶ baseMappingAmbient ptVert ptVert` from the
  -- constant map `ArrowShape ⋆ Δ[0] ⟶ spaces.{0}` at `ptVert`.
  let b₀ : (Δ[0] : SSet.{1}) ⟶ baseMappingAmbient ptVert ptVert :=
    pullback.lift
      ((simplicialUndercategoryHomEquiv (SSet.const ptVert : ArrowShape.{1} ⟶ spaces.{0})
          (Δ[0] : SSet.{1})).symm
        ⟨SSet.const ptVert, SSet.comp_const _ _⟩)
      (𝟙 (Δ[0] : SSet.{1}))
      (by
        rw [Category.id_comp, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
          SSet.comp_const])
  let hg₁ : (arrowEndpoint spaces.{0} 1).app (op ⦋0⦌) gerbeArrowB2 = ptVert :=
    overcategoryArrow_app_arrowEndpoint_one ptVert gerbeSliceB2
  refine ⟨not_isFinal_xB2, not_isTruncatedObject_zero_xB2, isGerbe_one_xB2,
    α, hα₀, hα₁, b₀,
    arrowPrecompositionMap_comp_arrowTargetEvalBase α gerbeArrowB2 hg₁,
    trivialKanFibrations_arrowMappingAmbientToLeftMapping α gerbeArrowB2,
    trivialKanFibrations_arrowMappingBaseToSourceMapping α hα₀ gerbeArrowB2,
    trivialKanFibrations_baseIdRestriction ptVert ptVert,
    fibration_arrowTargetEvalAmbient α gerbeArrowB2 hg₁,
    fibration_arrowTargetEvalBase α gerbeArrowB2 hg₁,
    fiberAmbientIso_comp_restrict α gerbeArrowB2 hg₁ b₀,
    hasSimplicialHomotopyInverse_sliceToTriangleCompositionMap α gerbeSliceB2 b₀,
    hasSimplicialHomotopyInverse_sliceToTrianglePointMap α sourcePoint gerbeSliceB2 b₀⟩

/-! ### 3. Three-level summand separation & direct cross-module `Z''` bridge on `B(ℤ/2)` -/

/-- `gerbeArrowB2` (`B(ℤ/2) ⟶ 1`) is a relative `1`-gerbe arrow in `spaces.{0}`. -/
private theorem isRelativeNGerbe_gerbeArrowB2 :
    IsRelativeNGerbe 1 (arrowVertexEquiv spaces.{0} gerbeArrowB2) := by
  have hedge : (Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv spaces.{0} gerbeArrowB2))).edge =
      (spacesEdge (toPt B2)).edge := by
    have h1 := (arrowVertexEdge_overcategoryArrow gerbeSliceB2).trans
      (overVertexEdgeStruct_overcategoryVertex (spacesEdge (toPt B2)))
    exact (arrowVertexEdge_edge_eq gerbeArrowB2).symm.trans h1
  have h1conn : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (toPt B2)) :=
    (isNConnectiveObject_iff isFinal_pt (spacesEdge (toPt B2))).1
      (isConnectedObject_iff.1 isConnectedObject_xB2)
  have h1trunc : IsTruncatedMorphism (1 : ℤ) (spacesEdge (toPt B2)) :=
    isTruncatedMorphism_of_isTruncatedObject_succ (by omega)
      isGerbe_one_xB2.1 (((isTruncatedObject_neg_two_iff_isFinal ptVert).2 isFinal_pt).mono (by omega))
      (spacesEdge (toPt B2))
  have hconn' : ∀ {a b a' b' : spaces.{0} _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge a' b'),
      e₁.edge = e₂.edge →
      IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) e₂ →
      IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) e₁ := by
    intro a b a' b' e₁ e₂ h he₂
    have ha : a = a' := e₁.src_eq.symm.trans ((congrArg _ h).trans e₂.src_eq)
    have hb : b = b' := e₁.tgt_eq.symm.trans ((congrArg _ h).trans e₂.tgt_eq)
    subst ha; subst hb
    rwa [Edge.ext h]
  have htrunc' : ∀ {a b a' b' : spaces.{0} _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge a' b'),
      e₁.edge = e₂.edge →
      IsTruncatedMorphism (1 : ℤ) e₂ →
      IsTruncatedMorphism (1 : ℤ) e₁ := by
    intro a b a' b' e₁ e₂ h he₂
    have ha : a = a' := e₁.src_eq.symm.trans ((congrArg _ h).trans e₂.src_eq)
    have hb : b = b' := e₁.tgt_eq.symm.trans ((congrArg _ h).trans e₂.tgt_eq)
    subst ha; subst hb
    rwa [Edge.ext h]
  exact ⟨hconn' _ _ hedge h1conn, htrunc' _ _ hedge h1trunc⟩

/-- Concrete nontrivial band groupoid `B(ℤ/2)` in universe `1`. -/
inductive BandGroupoidZ2 : Type 1 where
  | star : BandGroupoidZ2

instance : Category.{1, 1} BandGroupoidZ2 where
  Hom _ _ := ULift.{1} (Multiplicative (ZMod 2))
  id _ := ULift.up 1
  comp f g := ULift.up (f.down * g.down)
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [mul_assoc]

/-- Constant band functor `Gerb_1(spaces.{0}) ⟶ N(B(ℤ/2))`. -/
def constBandFunctorZ2 : (unbandedGerbes spaces.{0} 1 : SSet.{1}) ⟶ nerve BandGroupoidZ2 :=
  SSet.const (ComposableArrows.mk₀ BandGroupoidZ2.star)

set_option backward.isDefEq.respectTransparency false in
/-- **Moving 3-level summand separation and cross-module `Z''` bridge on `B(ℤ/2)`:**
On the concrete relative `1`-gerbe `gerbeArrowB2 : B(ℤ/2) ⟶ 1` lifted to
`g_u : (unbandedGerbes spaces.{0} 1) _⦋0⦌`, with nontrivial band groupoid
`BandGroupoidZ2 = B(ℤ/2)`, `c₀ = BandGroupoidZ2.star`, `φ = Over.forget BandGroupoidZ2.star`,
and `χ = constBandFunctorZ2`:
1. Two bandings `f_A` (`0 ∈ ℤ/2`) and `g_A'` (`1 ∈ ℤ/2`) of the exact same moving `1`-gerbe `g_u`
   strictly separate Level 2 (`unbandedGerbes`) from Level 3 (`bandedGerbesPullback`) on the
   identity path component `c_id` via `isFixedBandComponent_over_iff` (Hub `#3662`).
2. Plugging `BandedGerbeMappingEquivalence.arrowMappingAmbientToLeftMapping` (on the lifted
   basepoint section `α : id_1 ⟶ gerbeSliceB2`) directly into
   `RelativeBandFunctor.bandedGerbesMappingSummandComparison` yields the commuting trivial Kan
   fibration and simplicial homotopy equivalence `Z'' ⟶ leftMappingSpace f_A f_A`. -/
theorem witness_B2_threeLevel_summand_bridge :
    ∃ (f_A g_A' : (bandedGerbesPullback 1 constBandFunctorZ2
        (Over.forget BandGroupoidZ2.star)) _⦋0⦌)
      (_ : (pullback.fst constBandFunctorZ2
        (nerveMap (Over.forget BandGroupoidZ2.star))).app (op ⦋0⦌) f_A =
        (pullback.fst constBandFunctorZ2
        (nerveMap (Over.forget BandGroupoidZ2.star))).app (op ⦋0⦌) g_A')
      (_ : (bandedGerbesIncl 1 constBandFunctorZ2
        (Over.forget BandGroupoidZ2.star)).app (op ⦋0⦌) f_A = gerbeArrowB2)
      (c_id : π₀ (leftMappingSpace
        ((pullback.fst constBandFunctorZ2
          (nerveMap (Over.forget BandGroupoidZ2.star))).app (op ⦋0⦌) f_A)
        ((pullback.fst constBandFunctorZ2
          (nerveMap (Over.forget BandGroupoidZ2.star))).app (op ⦋0⦌) f_A)))
      (c_id' : π₀ (leftMappingSpace
        ((pullback.fst constBandFunctorZ2
          (nerveMap (Over.forget BandGroupoidZ2.star))).app (op ⦋0⦌) f_A)
        ((pullback.fst constBandFunctorZ2
          (nerveMap (Over.forget BandGroupoidZ2.star))).app (op ⦋0⦌) g_A'))),
      isFixedBandComponent 1 constBandFunctorZ2 (Over.forget BandGroupoidZ2.star) f_A f_A c_id ∧
      ¬ isFixedBandComponent 1 constBandFunctorZ2 (Over.forget BandGroupoidZ2.star) f_A g_A' c_id' ∧
      ∃ (α : ArrowShape.{1} ⟶
          simplicialOvercategory (SSet.const ptVert : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (q : arrowMappingAmbient α gerbeArrowB2 ⟶
          leftMappingSpace
            ((bandedGerbesIncl 1 constBandFunctorZ2
              (Over.forget BandGroupoidZ2.star)).app (op ⦋0⦌) f_A)
            ((bandedGerbesIncl 1 constBandFunctorZ2
              (Over.forget BandGroupoidZ2.star)).app (op ⦋0⦌) f_A)),
        bandedGerbesMappingSummandComparison isInfinityTopos_spaces.{0} 1 constBandFunctorZ2
            (Over.forget BandGroupoidZ2.star) f_A f_A q ≫
            leftMappingSpaceMap (bandedGerbesIncl 1 constBandFunctorZ2
              (Over.forget BandGroupoidZ2.star)) f_A f_A =
          (LeanFormalizations.Quasicategories.componentSubcomplex
            (fun c : π₀ (arrowMappingAmbient α gerbeArrowB2) ↦
            isBandedPullbackSquareComponent 1 constBandFunctorZ2 (Over.forget BandGroupoidZ2.star)
              f_A f_A (mapπ₀ q c))).ι ≫ q ∧
        trivialKanFibrations
          (bandedGerbesMappingSummandComparison isInfinityTopos_spaces.{0} 1 constBandFunctorZ2
            (Over.forget BandGroupoidZ2.star) f_A f_A q) ∧
        HasSimplicialHomotopyInverse
          (bandedGerbesMappingSummandComparison isInfinityTopos_spaces.{0} 1 constBandFunctorZ2
            (Over.forget BandGroupoidZ2.star) f_A f_A q) := by
  let χ := constBandFunctorZ2
  let φ : Over BandGroupoidZ2.star ⥤ BandGroupoidZ2 := Over.forget BandGroupoidZ2.star
  -- Lift `gerbeArrowB2` to a vertex `g_u` of `unbandedGerbes spaces.{0} 1`.
  let g_full : (arrowClassFullSubcategory (relativeNGerbeArrows spaces.{0} 1) : SSet.{1}) _⦋0⦌ :=
    ⟨gerbeArrowB2, by
      rw [arrowClassFullSubcategory, mem_fullSubcategory_obj_zero]
      exact isRelativeNGerbe_gerbeArrowB2⟩
  let g_u : (unbandedGerbes spaces.{0} 1 : SSet.{1}) _⦋0⦌ :=
    ⟨g_full, mem_unbandedGerbes_zero 1 g_full⟩
  have hg_u_incl : (unbandedGerbesIncl spaces.{0} 1).app (op ⦋0⦌) g_u = gerbeArrowB2 := rfl
  -- Two distinct bandings on `g_u`: `0 ∈ ℤ/2` (`𝟙 BandGroupoidZ2.star`) and `1 ∈ ℤ/2` (`ofAdd 1`).
  let band₀ : Over BandGroupoidZ2.star := Over.mk (𝟙 BandGroupoidZ2.star)
  let band₁ : Over BandGroupoidZ2.star :=
    Over.mk (Y := BandGroupoidZ2.star)
      (ULift.up.{1} (Multiplicative.ofAdd (1 : ZMod 2)) :
        BandGroupoidZ2.star ⟶ BandGroupoidZ2.star)
  let f_A_map : (Δ[0] : SSet.{1}) ⟶ bandedGerbesPullback 1 χ φ :=
    pullback.lift (SSet.const g_u)
      (SSet.const (ComposableArrows.mk₀ band₀ : (nerve (Over BandGroupoidZ2.star)) _⦋0⦌)) (by
      rw [SSet.const_comp, SSet.const_comp]
      rfl)
  let g_A'_map : (Δ[0] : SSet.{1}) ⟶ bandedGerbesPullback 1 χ φ :=
    pullback.lift (SSet.const g_u)
      (SSet.const (ComposableArrows.mk₀ band₁ : (nerve (Over BandGroupoidZ2.star)) _⦋0⦌)) (by
      rw [SSet.const_comp, SSet.const_comp]
      rfl)
  let f_A : (bandedGerbesPullback 1 χ φ) _⦋0⦌ := SSet.yonedaEquiv f_A_map
  let g_A' : (bandedGerbesPullback 1 χ φ) _⦋0⦌ := SSet.yonedaEquiv g_A'_map
  have hf_fst : (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A = g_u := by
    change SSet.yonedaEquiv (f_A_map ≫ pullback.fst χ (nerveMap φ)) = g_u
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  have hg_fst : (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A' = g_u := by
    change SSet.yonedaEquiv (g_A'_map ≫ pullback.fst χ (nerveMap φ)) = g_u
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  have hf_snd : (pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) f_A = ComposableArrows.mk₀ band₀ := by
    change SSet.yonedaEquiv (f_A_map ≫ pullback.snd χ (nerveMap φ)) = ComposableArrows.mk₀ band₀
    rw [pullback.lift_snd, SSet.yonedaEquiv_const]
  have hg_snd : (pullback.snd χ (nerveMap φ)).app (op ⦋0⦌) g_A' = ComposableArrows.mk₀ band₁ := by
    change SSet.yonedaEquiv (g_A'_map ≫ pullback.snd χ (nerveMap φ)) = ComposableArrows.mk₀ band₁
    rw [pullback.lift_snd, SSet.yonedaEquiv_const]
  have hfu : (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A =
      (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A' :=
    hf_fst.trans hg_fst.symm
  have hfarr : (bandedGerbesIncl 1 χ φ).app (op ⦋0⦌) f_A = gerbeArrowB2 := by
    change (unbandedGerbesIncl spaces.{0} 1).app (op ⦋0⦌)
      ((pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A) = gerbeArrowB2
    rw [hf_fst, hg_u_incl]
  let : InnerFibration (unbandedGerbesTarget spaces.{0} 1) :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_unbandedGerbesTarget isInfinityTopos_spaces.{0} 1)).1.innerFibration
  let : (unbandedGerbes spaces.{0} 1 : SSet.{1}).Quasicategory :=
    quasicategory_of_innerFibration (unbandedGerbesTarget spaces.{0} 1)
  let u_f := (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) f_A
  let u_g := (pullback.fst χ (nerveMap φ)).app (op ⦋0⦌) g_A'
  let c_id : π₀ (leftMappingSpace u_f u_f) :=
    (leftMappingSpaceComponentsEquiv u_f u_f).symm (𝟙 (HomotopyCategory.mk u_f))
  let c_id' : π₀ (leftMappingSpace u_f u_g) :=
    (leftMappingSpaceComponentsEquiv u_f u_g).symm (eqToHom (congrArg HomotopyCategory.mk hfu))
  have hpos : isFixedBandComponent 1 χ φ f_A f_A c_id := by
    refine (isFixedBandComponent_over_iff isInfinityTopos_spaces.{0} 1 BandGroupoidZ2.star χ
      f_A f_A c_id).2 ?_
    dsimp only [c_id]
    rw [Equiv.apply_symm_apply, CategoryTheory.Functor.map_id, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hneg : ¬ isFixedBandComponent 1 χ φ f_A g_A' c_id' := by
    intro hfix
    have hEq := (isFixedBandComponent_over_iff isInfinityTopos_spaces.{0} 1 BandGroupoidZ2.star χ
      f_A g_A' c_id').1 hfix
    have hmap_id : (functorOfMapToNerve χ).map
        (leftMappingSpaceComponentsEquiv u_f u_g c_id') =
        eqToHom (congrArg (fun x ↦ (functorOfMapToNerve χ).obj (HomotopyCategory.mk x)) hfu) := by
      dsimp only [c_id']
      rw [Equiv.apply_symm_apply, eqToHom_map]
    dsimp only at hEq
    rw [hmap_id, eqToHom_trans_assoc, eqToHom_trans_assoc] at hEq
    have hband : ∀ (a b : (nerve (Over BandGroupoidZ2.star)) _⦋0⦌)
        (ha : a = ComposableArrows.mk₀ band₀)
        (hb : b = ComposableArrows.mk₀ band₁) (h : (a.obj 0).left = (b.obj 0).left),
        eqToHom h ≫ (b.obj 0).hom = (a.obj 0).hom → False := by
      rintro _ _ rfl rfl h heq
      have h1 : (ULift.up (Multiplicative.ofAdd (1 : ZMod 2)) :
          BandGroupoidZ2.star ⟶ BandGroupoidZ2.star) = 𝟙 BandGroupoidZ2.star := by
        rw [eqToHom_refl, Category.id_comp] at heq
        exact heq
      have h2 : (1 : ZMod 2) = 0 :=
        congrArg (fun z : ULift.{1} (Multiplicative (ZMod 2)) ↦ Multiplicative.toAdd z.down) h1
      exact absurd h2 (by decide)
    exact hband _ _ hf_snd hg_snd _ hEq
  obtain ⟨α, _, hα₁⟩ := exists_sectionArrow_B2
  have htarget : SSet.yonedaEquiv (targetPoint ≫ sectionArrow α) =
      (bandedGerbesIncl 1 χ φ).app (op ⦋0⦌) f_A := by
    rw [hfarr, sectionArrow, ← Category.assoc, hα₁, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  let q : arrowMappingAmbient α gerbeArrowB2 ⟶
      leftMappingSpace
        ((bandedGerbesIncl 1 χ φ).app (op ⦋0⦌) f_A)
        ((bandedGerbesIncl 1 χ φ).app (op ⦋0⦌) f_A) :=
    arrowMappingAmbientToLeftMapping α gerbeArrowB2 ≫
      (eqToIso (congrArg₂ leftMappingSpace htarget hfarr.symm)).hom
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_arrowMappingAmbientToLeftMapping α gerbeArrowB2)
      (trivialKanFibrations.of_isIso _)
  exact ⟨f_A, g_A', hfu, hfarr, c_id, c_id', hpos, hneg, α, q,
    bandedGerbesMappingSummandComparison_comm isInfinityTopos_spaces.{0} 1 χ φ f_A f_A q,
    trivialKanFibrations_bandedGerbesMappingSummandComparison isInfinityTopos_spaces.{0} 1 χ φ
      f_A f_A q hq,
    hasSimplicialHomotopyInverse_bandedGerbesMappingSummandComparison isInfinityTopos_spaces.{0} 1
      χ φ f_A f_A q hq⟩

end

end HigherToposTheory.Examples.RelativeBandMappingComparison
