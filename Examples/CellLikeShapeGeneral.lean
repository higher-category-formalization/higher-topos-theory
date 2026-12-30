module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.CellLikeANRGeometricProperness
import HigherToposTheory.Chapter7.CellLikeShapeGeneral
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape
import HigherToposTheory.Chapter7.ToposShape.PowerShape

/-!
# Concrete witnesses for HTT Remark 7.3.6.3 (`CellLikeShapeGeneral`)

Exercises the unconditional HTT Remark 7.3.6.3 theorems of
`HigherToposTheory.Chapter7.CellLikeShapeGeneral` on four concrete ∞-topos families:

1. **Positive witness 1 — literal cell-like geometric morphism (`Shv(I × I) ⟶ Shv(I)`)**:
   `squareProjectionMorphism : GeometricMorphism (Shv(ULift (I × I))) (Shv(ULift I))` is proved
   literally cell-like (`IsToposCellLike IsProperGeometricMorphism`, via
   `isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_t35Space`), so
   `cellLike_unit_and_shapeEquivalence` unconditionally certifies unit equivalence in
   `Fun(Shv(I), Shv(I))`, invertibility under `ToposShape.shapeFunctorRTop` and
   `ToposShape.intrinsicShapeMap` in `hPro(𝒮)`, and transfer of `ToposShape.HasTrivialShape`.
2. **Positive witness 2 — non-equivalence general ∞-topos morphism (`P(Δ[1]) ⟶ 𝒮`)**:
   `arrowEvalTopMorphism : ArrowSpaces ⟶ spaces.{0}` (evaluating presheaves on the walking arrow
   `0 ≤ 1` at `⊤`) has `HasFullyFaithfulInverseImage` (its inverse image is the constant diagram
   functor `arrowConst`) while failing `SSet.categoricalEquivalences`, so
   `hasFullyFaithfulInverseImage_unit_and_shapeEquivalence` certifies unit equivalence and
   invertibility under `shapeFunctorRTop` in `hPro(𝒮)` without requiring topological sheaves or
   properness.
3. **Negative control 1 — non-cell-like morphism (`𝒮 × 𝒮 ⟶ 𝒮`)**:
   `powerMorphism Two` fails `HasFullyFaithfulInverseImage` and `IsToposCellLike
   IsProperGeometricMorphism`; every unit transformation fails `IsIso (ToposShape.unitClass η)`
   and `IsEquivalenceCylinder η.h`; and `shapeFunctorRTop` does not map `powerMorphism Two` to an
   isomorphism in `hPro(𝒮)`.
4. **Negative control 2 — sharpness / failure of the converse (`𝒮 ⟶ P(Δ[1])`)**:
   The top-stalk point `arrowTopStalkMorphism : spaces.{0} ⟶ ArrowSpaces` IS an
   `IsRTopShapeEquivalence` (mapped to an isomorphism in `hPro(𝒮)` by `shapeFunctorRTop`), yet its
   inverse image `arrowEvalTop` is NOT fully faithful (`¬ HasFullyFaithfulInverseImage`), so
   `arrowTopStalkMorphism` is NOT cell-like and its adjunction unit is NOT an equivalence —
   certifying that HTT Remark 7.3.6.3 is strictly one-directional.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.CellLikeANRGeometricProperness
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeShapeGeneral
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ShapeFunctorRemark
open HigherToposTheory.SmallSetLocality
open HigherToposTheory.ToposShape
open scoped Simplicial unitInterval

namespace Examples.CellLikeShapeGeneral

noncomputable section

/-! ### 1. Positive witness 1: literal cell-like geometric morphism `Shv(I × I) ⟶ Shv(I)` -/

/-- The projection `I × I ⟶ I` of the unit square onto its first factor. -/
abbrev squareProj : C(I × I, I) := ContinuousMap.fst

/-- The geometric morphism `Shv(ULift (I × I)) ⟶ Shv(ULift I)` induced by `squareProj`. -/
abbrev squareProjectionMorphism :
    GeometricMorphism.{0, 1}
      (sheavesOfSpace (ULift.{1} (I × I)) spaces.{0} : SSet.{1})
      (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}) :=
  sheafGeometricMorphism (uliftContinuousMap.{0, 1} squareProj)

/-- `squareProjectionMorphism` is literally cell-like in the sense of HTT Definition 7.3.6.1
(`IsToposCellLike IsProperGeometricMorphism`). -/
theorem isToposCellLike_squareProjectionMorphism :
    IsToposCellLike IsProperGeometricMorphism squareProjectionMorphism :=
  (isToposCellLike_sheafGeometricMorphism_iff_isFullyFaithful_of_t35Space
    isProperMap_fst_of_compactSpace).2
    (isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_unitInterval
      hasTrivialSheafShape_unitInterval)

/-- Unconditional HTT Remark 7.3.6.3 applied to the literal cell-like geometric morphism
`squareProjectionMorphism`. -/
theorem remark_7_3_6_3_squareProjectionMorphism :
    (letI : (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1}).Quasicategory :=
        squareProjectionMorphism.leftExact.1
      ∀ (η : AdjunctionUnitTransformation squareProjectionMorphism.inverseImage
          squareProjectionMorphism.pushforward),
        η.IsUnit → IsIso (ToposShape.unitClass η) ∧ IsEquivalenceCylinder η.h) ∧
    AreHomotopic
      (squareProjectionMorphism.inverseImage ≫ squareProjectionMorphism.pushforward)
      (𝟙 (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1})) ∧
    IsRTopShapeEquivalence squareProjectionMorphism ∧
    IsIntrinsicShapeEquivalence squareProjectionMorphism ∧
    (∀ q : GeometricMorphism.{0, 1} (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1})
        spaces.{0}, ToposShape.IsShapeEquivalence squareProjectionMorphism q) ∧
    (ToposShape.HasTrivialShape (sheavesOfSpace (ULift.{1} (I × I)) spaces.{0} : SSet.{1}) ↔
      ToposShape.HasTrivialShape (sheavesOfSpace (ULift.{1} I) spaces.{0} : SSet.{1})) :=
  cellLike_unit_and_shapeEquivalence squareProjectionMorphism
    isToposCellLike_squareProjectionMorphism

/-- `ToposShape.shapeFunctorRTop` maps `squareProjectionMorphism` to an isomorphism in `hPro(𝒮)`. -/
theorem isIso_shapeFunctorRTop_squareProjectionMorphism :
    IsIso (shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge squareProjectionMorphism))) :=
  isIso_shapeFunctorRTop_map_of_isToposCellLike squareProjectionMorphism
    isToposCellLike_squareProjectionMorphism

/-- `ToposShape.HasTrivialShape` transfers from `Shv(ULift I)` to `Shv(ULift (I × I))` via
`hasTrivialShape_iff_of_isToposCellLike`. -/
theorem hasTrivialShape_unitSquare :
    ToposShape.HasTrivialShape (sheavesOfSpace (ULift.{1} (I × I)) spaces.{0} : SSet.{1}) :=
  (hasTrivialShape_iff_of_isToposCellLike squareProjectionMorphism
    isToposCellLike_squareProjectionMorphism).2
    ((hasTrivialShape_sheavesOfSpace_iff (ULift.{1} I)).2 hasTrivialSheafShape_unitInterval)

/-- Compatibility bridge: the legacy `CellLikeShapeEquivalence.IsShapeEquivalence` agrees with
`ShapeFunctorRemark.IsRTopShapeEquivalence` on `squareProjectionMorphism`. -/
example :
    CellLikeShapeEquivalence.IsShapeEquivalence squareProjectionMorphism
      (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism (ULift.{1} I)) :=
  (cellLikeShapeEquivalence_iff_isRTopShapeEquivalence squareProjectionMorphism
    (CellLikeShapeEquivalence.sheafGlobalSectionsGeometricMorphism (ULift.{1} I))).2
    (isRTopShapeEquivalence_of_isToposCellLike squareProjectionMorphism
      isToposCellLike_squareProjectionMorphism)

/-! ### 2. Positive witness 2: non-equivalence general ∞-topos morphism `P(Δ[1]) ⟶ 𝒮` -/

/-- The universe-lifted opposite poset nerve `N((ULift Bool)ᵒᵖ)` of `Bool` (`false ≤ true`). -/
abbrev ArrowIndex : SSet.{1} := nerve (ULift.{1, 0} Bool)ᵒᵖ

/-- The presheaf ∞-topos `Fun(N((ULift Bool)ᵒᵖ), 𝒮) ≃ P(Δ[1])`. -/
abbrev ArrowSpaces : SSet.{1} := (ihom ArrowIndex).obj spaces.{0}

private def arrowSourceIso :
    ArrowIndex ≅ (SSet.uliftFunctor.{1, 0}).obj (nerve Bool).op :=
  nerveOpLiftIso (ULift.orderIso : ULift.{1, 0} Bool ≃o Bool) ≪≫
    (SSet.uliftFunctor.{1, 0}).mapIso (nerveOpIso Bool)

private def arrowPresheavesIso : presheaves (nerve Bool) ≅ ArrowSpaces where
  hom := (pre arrowSourceIso.hom).app spaces.{0}
  inv := (pre arrowSourceIso.inv).app spaces.{0}
  hom_inv_id := by
    change (pre arrowSourceIso.hom).app spaces.{0} ≫ (pre arrowSourceIso.inv).app spaces.{0} =
      𝟙 ((ihom ((SSet.uliftFunctor.{1, 0}).obj (nerve Bool).op)).obj spaces.{0})
    rw [← NatTrans.comp_app, ← pre_map, arrowSourceIso.inv_hom_id, pre_id]
    rfl
  inv_hom_id := by
    change (pre arrowSourceIso.inv).app spaces.{0} ≫ (pre arrowSourceIso.hom).app spaces.{0} =
      𝟙 ArrowSpaces
    rw [← NatTrans.comp_app, ← pre_map, arrowSourceIso.hom_inv_id, pre_id]
    rfl

theorem isInfinityTopos_arrowSpaces : IsInfinityTopos.{0, 1} ArrowSpaces :=
  haveI : ArrowSpaces.Quasicategory := functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_iso_presheaves arrowPresheavesIso

private abbrev arrowTopVertex : ArrowIndex _⦋0⦌ := posetOpVertex (⊤ : ULift.{1, 0} Bool)
private abbrev arrowBotVertex : ArrowIndex _⦋0⦌ := posetOpVertex (⊥ : ULift.{1, 0} Bool)
private abbrev arrowConst : spaces.{0} ⟶ ArrowSpaces := constDiagramFunctor ArrowIndex spaces.{0}
private abbrev arrowEvalTop : ArrowSpaces ⟶ spaces.{0} := evalAtVertex arrowTopVertex spaces.{0}

/-- The top-evaluation geometric morphism `ArrowSpaces ⟶ spaces.{0}` with constant-diagram inverse
image `arrowConst` and top-evaluation pushforward `arrowEvalTop`. -/
def arrowEvalTopMorphism : GeometricMorphism.{0, 1} ArrowSpaces spaces.{0} where
  sourceTopos := isInfinityTopos_arrowSpaces
  targetTopos := isInfinityTopos_spaces
  pushforward := arrowEvalTop
  inverseImage := arrowConst
  adjunction := by
    have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
    exact FiniteAlexandrovSheafShape.constDiagramFunctor_isLeftAdjoint_evalAtVertex_top
      (P := ULift.{1, 0} Bool) spaces.{0}
  leftExact := by
    have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
    have : ArrowSpaces.Quasicategory := functorSimplicialSet_quasicategory _ _
    have hAdj :=
      FiniteAlexandrovSheafShape.constDiagramFunctor_isLeftAdjoint_evalAtVertex_top
        (P := ULift.{1, 0} Bool) spaces.{0}
    have hColim : PresheafAmbient.PreservesSmallColimits.{0} arrowConst :=
      fun {_} _ c hc ↦ hAdj.isColimitDiagram_comp c hc
    refine (isInfinityTopos_arrowSpaces.isLeftExact_from_spaces_iff_isFinal hColim).2 ?_
    refine SliceClassification.isFinal_functor_of_pointwise fun w ↦ ?_
    have hval : (evalAtVertex w spaces.{0}).app (op ⦋0⦌)
        (arrowConst.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{0})) =
        spaces.ofKan onePointSpace.{0} :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (constDiagramFunctor_evalAtVertex ArrowIndex spaces.{0} w) (op ⦋0⦌))
        (spaces.ofKan onePointSpace.{0})
    rw [hval]
    exact isFinal_onePointSpace

/-- `arrowEvalTopMorphism` has fully faithful inverse image (`arrowConst ≫ arrowEvalTop = 𝟙`). -/
theorem hasFullyFaithfulInverseImage_arrowEvalTopMorphism :
    HasFullyFaithfulInverseImage arrowEvalTopMorphism := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  refine (hasFullyFaithfulInverseImage_iff_areHomotopic_id arrowEvalTopMorphism).2 ?_
  change AreHomotopic (arrowConst ≫ arrowEvalTop) (𝟙 spaces.{0})
  rw [constDiagramFunctor_evalAtVertex ArrowIndex spaces.{0} arrowTopVertex]
  exact .refl _

/-- General ∞-topos Remark 7.3.6.3 (without properness) applied to `arrowEvalTopMorphism`. -/
theorem isIso_shapeFunctorRTop_arrowEvalTopMorphism :
    IsIso (shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge arrowEvalTopMorphism))) :=
  (hasFullyFaithfulInverseImage_unit_and_shapeEquivalence arrowEvalTopMorphism
    hasFullyFaithfulInverseImage_arrowEvalTopMorphism).2.2.1

/-- `arrowEvalTopMorphism` induces an isomorphism of intrinsic shapes in `hPro(𝒮)`. -/
theorem isIntrinsicShapeEquivalence_arrowEvalTopMorphism :
    IsIntrinsicShapeEquivalence arrowEvalTopMorphism :=
  isIntrinsicShapeEquivalence_of_hasFullyFaithfulInverseImage arrowEvalTopMorphism
    hasFullyFaithfulInverseImage_arrowEvalTopMorphism

/-! ### 3. Negative control 1: non-cell-like geometric morphism `𝒮 × 𝒮 ⟶ 𝒮` -/

/-- Two-point index type in `Type 1`. -/
abbrev Two : Type 1 := ULift.{1} Bool

/-- `powerMorphism Two : 𝒮 × 𝒮 ⟶ 𝒮` is NOT a shape equivalence under `shapeFunctorRTop`. -/
theorem not_isRTopShapeEquivalence_powerMorphism_two :
    ¬ IsRTopShapeEquivalence (powerMorphism Two) := by
  rw [isRTopShapeEquivalence_iff_isShapeEquivalence _
    (identityMorphism (powerMorphism Two).targetTopos)]
  exact not_isShapeEquivalence_powerMorphism Two

/-- `powerMorphism Two` does NOT have fully faithful inverse image (since Remark 7.3.6.3 would
otherwise force it to be an `IsRTopShapeEquivalence`). -/
theorem not_hasFullyFaithfulInverseImage_powerMorphism_two :
    ¬ HasFullyFaithfulInverseImage (powerMorphism Two) := fun hff ↦
  not_isRTopShapeEquivalence_powerMorphism_two
    (isIso_shapeFunctorRTop_map_of_hasFullyFaithfulInverseImage (powerMorphism Two) hff)

/-- `powerMorphism Two` is NOT cell-like (`¬ IsToposCellLike IsProperGeometricMorphism`). -/
theorem not_isToposCellLike_powerMorphism_two :
    ¬ IsToposCellLike IsProperGeometricMorphism (powerMorphism Two) := fun hcl ↦
  not_hasFullyFaithfulInverseImage_powerMorphism_two hcl.2

/-- Every unit transformation of `powerMorphism Two` fails to be an equivalence in `Fun(𝒮, 𝒮)`. -/
theorem not_isIso_unitClass_powerMorphism_two
    (η : AdjunctionUnitTransformation (powerMorphism Two).inverseImage
      (powerMorphism Two).pushforward)
    (hη : letI : spaces.{0}.Quasicategory := (powerMorphism Two).leftExact.1; η.IsUnit) :
    ¬ IsIso (ToposShape.unitClass η) := fun hIso ↦
  not_hasFullyFaithfulInverseImage_powerMorphism_two
    ((isIso_unitClass_iff_hasFullyFaithfulInverseImage (powerMorphism Two) η hη).1 hIso)

/-! ### 4. Negative control 2 (sharpness): shape equivalence whose inverse image is NOT fully faithful -/

private theorem arrowEvalTop_preservesSmallColimits :
    PresheafAmbient.PreservesSmallColimits.{0} arrowEvalTop := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  intro K _ c hc
  exact (isColimitDiagram_functorSimplicialSet_iff c
    (fun a ↦ admitsSmallColimits_spaces.{0} (K := K)
      ((simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex a spaces.{0}))).1 hc arrowTopVertex

private theorem arrowEvalTop_isLeftExact : IsLeftExact arrowEvalTop := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  have : ArrowSpaces.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFinLim : AdmitsFiniteColimits ArrowSpaces.op :=
    isInfinityTopos_arrowSpaces.admitsFiniteColimits_op
  have hSpacesLim :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      isInfinityTopos_spaces.{0}.admitsFiniteColimits_op
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hFinLim arrowEvalTop).2 fun K _ c hc ↦ ?_
  have hExists : ∀ a : ArrowIndex _⦋0⦌, ∃ c' : simplicialLeftCone K ⟶ spaces.{0},
      simplicialLeftConeDiagram.app K ≫ c' =
        (simplicialLeftConeDiagram.app K ≫ c) ≫ evalAtVertex a spaces.{0} ∧
      IsLimitDiagram c' := by
    intro a
    obtain ⟨v, hv⟩ := hSpacesLim K
      ((simplicialLeftConeDiagram.app K ≫ c) ≫ evalAtVertex a spaces.{0})
    exact ⟨(simplicialOvercategoryVertexEquiv _ v).val,
      (simplicialOvercategoryVertexEquiv _ v).property,
      (isInfinityLimit_iff_isLimitDiagram _ v).1 hv⟩
  exact (isLimitDiagram_functor_iff c hExists).1 hc arrowTopVertex

/-- The top-stalk geometric morphism `spaces.{0} ⟶ ArrowSpaces` with inverse image
`arrowEvalTop : ArrowSpaces ⟶ spaces.{0}`. -/
def arrowTopStalkMorphism : GeometricMorphism.{0, 1} spaces.{0} ArrowSpaces where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_arrowSpaces
  pushforward :=
    (isInfinityTopos_arrowSpaces.exists_rightAdjoint isInfinityTopos_spaces
      arrowEvalTop_preservesSmallColimits).choose
  inverseImage := arrowEvalTop
  adjunction :=
    (isInfinityTopos_arrowSpaces.exists_rightAdjoint isInfinityTopos_spaces
      arrowEvalTop_preservesSmallColimits).choose_spec
  leftExact := arrowEvalTop_isLeftExact

/-- `arrowTopStalkMorphism : 𝒮 ⟶ P(Δ[1])` IS a choice-free shape equivalence
(`IsRTopShapeEquivalence`). -/
theorem isRTopShapeEquivalence_arrowTopStalkMorphism :
    IsRTopShapeEquivalence arrowTopStalkMorphism := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  have hComp : IsRTopShapeEquivalence (arrowTopStalkMorphism.comp arrowEvalTopMorphism) := by
    refine (isRTopShapeEquivalence_congr_inverseImage
      (p₂ := identityMorphism isInfinityTopos_spaces.{0}) ?_).2
      (isRTopShapeEquivalence_identityMorphism isInfinityTopos_spaces.{0})
    change AreHomotopic (arrowConst ≫ arrowEvalTop) (𝟙 spaces.{0})
    rw [constDiagramFunctor_evalAtVertex ArrowIndex spaces.{0} arrowTopVertex]
    exact .refl _
  exact (isRTopShapeEquivalence_comp_iff_of_right arrowTopStalkMorphism
    isIso_shapeFunctorRTop_arrowEvalTopMorphism).1 hComp

private def arrowIndexToStdOne : ArrowIndex ⟶ (Δ[1] : SSet.{1}) where
  app n := TypeCat.ofHom fun s ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if (s.obj i).unop.down then 0 else 1, fun i j hij ↦ by
      dsimp only
      have hle0 : (s.obj j).unop ≤ (s.obj i).unop := leOfHom (s.map' i j hij).unop
      have hle : ((s.obj j).unop).down ≤ ((s.obj i).unop).down := hle0
      generalize ((s.obj i).unop).down = b₁ at hle ⊢
      generalize ((s.obj j).unop).down = b₂ at hle ⊢
      cases b₁ <;> cases b₂
      · exact le_rfl
      · exact absurd hle (by decide)
      · exact Fin.zero_le _
      · exact le_rfl⟩)
  naturality _ _ f := by
    ext s
    apply SSet.stdSimplex.ext
    intro i
    rfl

private theorem arrowIndexToStdOne_top :
    arrowIndexToStdOne.app (op ⦋0⦌) arrowTopVertex = stdSimplex.obj₀Equiv.symm 0 := by
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem arrowIndexToStdOne_bot :
    arrowIndexToStdOne.app (op ⦋0⦌) arrowBotVertex = stdSimplex.obj₀Equiv.symm 1 := by
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- **Sharpness witness (converse of HTT Remark 7.3.6.3 fails):** `arrowTopStalkMorphism` is a
shape equivalence, yet its inverse image `arrowEvalTop` is NOT fully faithful (the arrow `∅ ⟶ *`
and the constant arrow `∅ ⟶ ∅` both evaluate to `∅` at `⊤`, yet admit no map `(∅ ⟶ *) ⟶ (∅ ⟶ ∅)`
in `ArrowSpaces` because there is no map `* ⟶ ∅` at `⊥`). -/
theorem not_hasFullyFaithfulInverseImage_arrowTopStalkMorphism :
    ¬ HasFullyFaithfulInverseImage arrowTopStalkMorphism := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  have : ArrowSpaces.Quasicategory := functorSimplicialSet_quasicategory _ _
  intro hff
  obtain ⟨ff⟩ := hff.ordinary
  let vEmpty : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{1})
  let vPt : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}
  obtain ⟨uHom⟩ := nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_isFinal vEmpty isFinal_onePointSpace.{0})
  obtain ⟨eEP, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    uHom.default
  let G : ArrowIndex ⟶ spaces.{0} := arrowIndexToStdOne ≫ SSet.yonedaEquiv.symm eEP.edge
  let wArrow : ArrowSpaces _⦋0⦌ := functionSpaceVertexEquiv ArrowIndex spaces.{0} G
  let wConstEmpty : ArrowSpaces _⦋0⦌ := arrowConst.app (op ⦋0⦌) vEmpty
  have hwArrowTop : arrowEvalTop.app (op ⦋0⦌) wArrow = vEmpty := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    change (SSet.yonedaEquiv.symm eEP.edge).app (op ⦋0⦌)
      (arrowIndexToStdOne.app (op ⦋0⦌) arrowTopVertex) = vEmpty
    rw [arrowIndexToStdOne_top]
    have hδ1 : (SSet.yonedaEquiv.symm eEP.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        spaces.{0}.δ 1 eEP.edge := by
      have hδ : stdSimplex.objEquiv.{1} (stdSimplex.obj₀Equiv.{1}.symm (0 : Fin 2)) =
          SimplexCategory.δ (1 : Fin 2) := by
        ext k; fin_cases k; rfl
      change spaces.{0}.map (stdSimplex.objEquiv.{1} (stdSimplex.obj₀Equiv.{1}.symm 0)).op
          eEP.edge =
        spaces.{0}.map (SimplexCategory.δ (1 : Fin 2)).op eEP.edge
      rw [hδ]
    exact hδ1.trans eEP.src_eq
  have hwConstTop : arrowEvalTop.app (op ⦋0⦌) wConstEmpty = vEmpty :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (constDiagramFunctor_evalAtVertex ArrowIndex spaces.{0} arrowTopVertex)
        (op ⦋0⦌)) vEmpty
  have hwArrowBot : (evalAtVertex arrowBotVertex spaces.{0}).app (op ⦋0⦌) wArrow = vPt := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    change (SSet.yonedaEquiv.symm eEP.edge).app (op ⦋0⦌)
      (arrowIndexToStdOne.app (op ⦋0⦌) arrowBotVertex) = vPt
    rw [arrowIndexToStdOne_bot]
    have hδ0 : (SSet.yonedaEquiv.symm eEP.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        spaces.{0}.δ 0 eEP.edge := by
      have hδ : stdSimplex.objEquiv.{1} (stdSimplex.obj₀Equiv.{1}.symm (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by
        ext k; fin_cases k; rfl
      change spaces.{0}.map (stdSimplex.objEquiv.{1} (stdSimplex.obj₀Equiv.{1}.symm 1)).op
          eEP.edge =
        spaces.{0}.map (SimplexCategory.δ (0 : Fin 2)).op eEP.edge
      rw [hδ]
    exact hδ0.trans eEP.tgt_eq
  have hwConstBot : (evalAtVertex arrowBotVertex spaces.{0}).app (op ⦋0⦌) wConstEmpty = vEmpty :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (constDiagramFunctor_evalAtVertex ArrowIndex spaces.{0} arrowBotVertex)
        (op ⦋0⦌)) vEmpty
  have hTopEq : (mapHomotopyCategory arrowEvalTop).obj (HomotopyCategory.mk wArrow) =
      (mapHomotopyCategory arrowEvalTop).obj (HomotopyCategory.mk wConstEmpty) := by
    change HomotopyCategory.mk (arrowEvalTop.app (op ⦋0⦌) wArrow) =
      HomotopyCategory.mk (arrowEvalTop.app (op ⦋0⦌) wConstEmpty)
    rw [hwArrowTop, hwConstTop]
  let f : HomotopyCategory.mk wArrow ⟶ HomotopyCategory.mk wConstEmpty :=
    ff.preimage (eqToHom hTopEq)
  let evBot : ArrowSpaces.HomotopyCategory ⥤ Type 0 :=
    mapHomotopyCategory (evalAtVertex arrowBotVertex spaces.{0}) ⋙ spacesπ₀
  have hSrc : evBot.obj (HomotopyCategory.mk wArrow) = π₀ onePointSpace.{0}.obj := by
    change spacesπ₀.obj (HomotopyCategory.mk
      ((evalAtVertex arrowBotVertex spaces.{0}).app (op ⦋0⦌) wArrow)) = _
    rw [hwArrowBot, spacesπ₀_obj, spaces.vertexEquiv_ofKan]
  have hTgt : evBot.obj (HomotopyCategory.mk wConstEmpty) = π₀ (discreteKan PEmpty.{1}).obj := by
    change spacesπ₀.obj (HomotopyCategory.mk
      ((evalAtVertex arrowBotVertex spaces.{0}).app (op ⦋0⦌) wConstEmpty)) = _
    rw [hwConstBot, spacesπ₀_obj, spaces.vertexEquiv_ofKan]
  let g : π₀ onePointSpace.{0}.obj ⟶ π₀ (discreteKan PEmpty.{1}).obj :=
    eqToHom hSrc.symm ≫ evBot.map f ≫ eqToHom hTgt
  exact PEmpty.elim (π₀DiscreteKanEquiv PEmpty.{1} ((ConcreteCategory.hom g) (π₀.mk PUnit.unit)))

/-- `arrowTopStalkMorphism` is NOT cell-like, even though it is a shape equivalence. -/
theorem not_isToposCellLike_arrowTopStalkMorphism :
    ¬ IsToposCellLike IsProperGeometricMorphism arrowTopStalkMorphism := fun h ↦
  not_hasFullyFaithfulInverseImage_arrowTopStalkMorphism h.2

/-- Combined sharpness witness: there exists a geometric morphism of ∞-topoi which is a
choice-free shape equivalence (`IsRTopShapeEquivalence`) yet neither has fully faithful inverse
image nor is cell-like. -/
theorem exists_shapeEquivalence_not_cellLike :
    ∃ (X Y : SSet.{1}) (p : GeometricMorphism.{0, 1} X Y),
      IsRTopShapeEquivalence p ∧
        ¬ HasFullyFaithfulInverseImage p ∧
        ¬ IsToposCellLike IsProperGeometricMorphism p :=
  ⟨spaces.{0}, ArrowSpaces, arrowTopStalkMorphism,
    isRTopShapeEquivalence_arrowTopStalkMorphism,
    not_hasFullyFaithfulInverseImage_arrowTopStalkMorphism,
    not_isToposCellLike_arrowTopStalkMorphism⟩

end

end Examples.CellLikeShapeGeneral
