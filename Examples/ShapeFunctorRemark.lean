module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape
import HigherToposTheory.Chapter7.ShapeFunctorRemark
import HigherToposTheory.Chapter7.ToposShape.PowerShape

/-!
# Concrete witnesses for HTT Remark 7.1.6.5 (`ShapeFunctorRemark`)

Exercises the unconditional homotopy shape functor `ToposShape.shapeFunctorRTop`, the choice-free
shape equivalence predicate `ShapeFunctorRemark.IsRTopShapeEquivalence`, its 2-out-of-3 closure, and
the Hub `#3657` `Pro(𝒮)` variance guard on four concrete ∞-topos families:

1. **Non-equivalence positive witness (`ArrowSpaces ⟶ spaces`, i.e., `presheaves (nerve Bool)`)**:
   `arrowEvalTopMorphism : ArrowSpaces ⟶ spaces.{0}` (evaluating space-valued presheaves on the
   walking arrow `0 ≤ 1` at `⊤ = true`) satisfies `IsRTopShapeEquivalence` and maps to an
   isomorphism under `shapeFunctorRTop`, yet is **not** a categorical equivalence of ∞-topoi
   (`¬ SSet.categoricalEquivalences arrowEvalTopMorphism.pushforward` and
   `¬ IsIso (HomotopyCategory.homMk (geometricMorphismRTopEdge arrowEvalTopMorphism))`), showing
   that `shapeFunctorRTop` is strictly non-conservative on `hRTop`.
2. **Non-trivial composition & 2-out-of-3 witnesses (positive and negative sharpness)**:
   * *Positive 2-out-of-3*: the top-stalk point `arrowTopStalkMorphism : spaces.{0} ⟶ ArrowSpaces`
     (with inverse image `evalAtVertex ⊤`) composes with `arrowEvalTopMorphism` to a morphism whose
     inverse image is `𝟙 spaces.{0}`, so `isRTopShapeEquivalence_comp_iff_of_right` certifies
     `IsRTopShapeEquivalence arrowTopStalkMorphism` without computing its pushforward or unit, and
     composing in reverse order gives a non-equivalence idempotent shape equivalence
     `arrowIdempotentProjector : ArrowSpaces ⟶ ArrowSpaces`.
   * *Negative 2-out-of-3 sharpness*: the factor inclusion
     `twoFactorInclusion : spaces.{0} ⟶ spaces.{0} ^ Two` composes with `powerMorphism Two` to a
     shape equivalence (`inverseImage = 𝟙 spaces.{0}`), while neither factor is a shape equivalence.
3. **Negative witness (`spaces × spaces ⟶ spaces`)**:
   `powerMorphism Two` fails `IsRTopShapeEquivalence` and its image under `shapeFunctorRTop` is not
   an isomorphism in `hPro(𝒮)`.
4. **Variance guard witness (`Δ[0] ⟶ spaces`, Hub `#3657`)**:
   Instantiates both `Nonempty (Sh(Δ[0]) ⟶ Sh(spaces))` and `IsEmpty (Sh(spaces) ⟶ Sh(Δ[0]))` for
   `toposShape` and `shapeFunctorRTop`.
5. **Consolidated intrinsic-shape comparisons (Hub `#4489` / `#4659`)**:
   Exercises `isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence` and
   `shapeFunctorRTop_map_geometricMorphismRTopEdge_eq_intrinsicShapeMap` on concrete positive
   (`arrowEvalTopMorphism`, `arrowTopStalkMorphism`) and negative (`powerMorphism Two`,
   `degeneratePointMorphism`) witnesses.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ShapeFunctorRemark HigherToposTheory.SmallSetLocality
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace Examples.ShapeFunctorRemark

noncomputable section

/-! ### 1. Non-equivalence positive witness: the walking-arrow presheaf ∞-topos `P(Δ[1]) ⟶ 𝒮` -/

/-- The universe-lifted opposite poset nerve `N((ULift Bool)ᵒᵖ)` of `Bool` (`false ≤ true`),
isomorphic to `((Δ[1]).op)↑`. -/
abbrev ArrowIndex : SSet.{1} := nerve (ULift.{1, 0} Bool)ᵒᵖ

/-- The ∞-topos of space-valued presheaves on the walking arrow (`Fun(N((ULift Bool)ᵒᵖ), 𝒮)`). -/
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

/-- `ArrowSpaces` is an ∞-topos (`P(N(Bool)) ≃ P(Δ[1])`). -/
theorem isInfinityTopos_arrowSpaces : IsInfinityTopos.{0, 1} ArrowSpaces :=
  haveI : ArrowSpaces.Quasicategory := functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_iso_presheaves arrowPresheavesIso

private abbrev arrowTopVertex : ArrowIndex _⦋0⦌ :=
  posetOpVertex (⊤ : ULift.{1, 0} Bool)

private abbrev arrowBotVertex : ArrowIndex _⦋0⦌ :=
  posetOpVertex (⊥ : ULift.{1, 0} Bool)

private abbrev arrowConst : spaces.{0} ⟶ ArrowSpaces :=
  constDiagramFunctor ArrowIndex spaces.{0}

private abbrev arrowEvalTop : ArrowSpaces ⟶ spaces.{0} :=
  evalAtVertex arrowTopVertex spaces.{0}

/-- The global-sections / top-evaluation geometric morphism `ArrowSpaces ⟶ spaces.{0}` with
constant-diagram inverse image `arrowConst` and top-evaluation pushforward `arrowEvalTop`. -/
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

/-- `arrowEvalTopMorphism` has strictly identity shape endofunctor `arrowConst ≫ arrowEvalTop = 𝟙`. -/
theorem arrowEvalTopMorphism_shapeFunctor :
    arrowEvalTopMorphism.inverseImage ≫ arrowEvalTopMorphism.pushforward = 𝟙 spaces.{0} :=
  constDiagramFunctor_evalAtVertex ArrowIndex spaces.{0} arrowTopVertex

/-- `ArrowSpaces` has trivial shape (`ToposShape.HasTrivialShape ArrowSpaces`). -/
theorem hasTrivialShape_arrowSpaces : HasTrivialShape ArrowSpaces := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  refine ⟨arrowEvalTopMorphism, ?_⟩
  rw [arrowEvalTopMorphism_shapeFunctor]
  exact .refl _

/-- **Positive choice-free witness**: `arrowEvalTopMorphism : P(Δ[1]) ⟶ 𝒮` is an
`IsRTopShapeEquivalence`. -/
theorem isRTopShapeEquivalence_arrowEvalTopMorphism :
    IsRTopShapeEquivalence arrowEvalTopMorphism :=
  (isRTopShapeEquivalence_to_spaces_iff_hasTrivialShape arrowEvalTopMorphism).2
    hasTrivialShape_arrowSpaces

/-- `shapeFunctorRTop` maps `arrowEvalTopMorphism` to an isomorphism in `hPro(𝒮)`. -/
theorem isIso_shapeFunctorRTop_arrowEvalTopMorphism :
    IsIso (shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge arrowEvalTopMorphism))) :=
  isRTopShapeEquivalence_arrowEvalTopMorphism

/-- Simplicial map `ArrowIndex ⟶ Δ[1]` sending `op true ↦ 0` and `op false ↦ 1`. -/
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
    apply stdSimplex.ext
    intro i
    rfl

private theorem arrowIndexToStdOne_top :
    arrowIndexToStdOne.app (op ⦋0⦌) arrowTopVertex = stdSimplex.obj₀Equiv.symm 0 := by
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem arrowIndexToStdOne_bot :
    arrowIndexToStdOne.app (op ⦋0⦌) arrowBotVertex = stdSimplex.obj₀Equiv.symm 1 := by
  apply stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- **`arrowEvalTopMorphism` is NOT a categorical equivalence of ∞-topoi**: `arrowConst` is not
essentially surjective onto non-constant arrows such as `∅ ⟶ *`. -/
theorem not_categoricalEquivalences_arrowEvalTopMorphism_pushforward :
    ¬ SSet.categoricalEquivalences arrowEvalTopMorphism.pushforward := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  have : ArrowSpaces.Quasicategory := functorSimplicialSet_quasicategory _ _
  intro hEq
  have hId : SSet.categoricalEquivalences (arrowConst ≫ arrowEvalTop) := by
    rw [constDiagramFunctor_evalAtVertex]
    exact SSet.categoricalEquivalences.id_mem _
  have hConst : SSet.categoricalEquivalences arrowConst :=
    SSet.categoricalEquivalences.of_postcomp arrowConst arrowEvalTop hEq hId
  obtain ⟨invF, -, hInv⟩ := (categoricalEquivalences_iff_exists_inverse arrowConst).1 hConst
  have hHom : AreHomotopic (invF ≫ arrowConst) (𝟙 ArrowSpaces) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hInv
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hHom
  obtain ⟨isoId⟩ := hHom
  let vEmpty : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{1})
  let vPt : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}
  obtain ⟨uHom⟩ := nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_isFinal vEmpty isFinal_onePointSpace.{0})
  obtain ⟨eEP, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    uHom.default
  let G : ArrowIndex ⟶ spaces.{0} := arrowIndexToStdOne ≫ SSet.yonedaEquiv.symm eEP.edge
  let w : ArrowSpaces _⦋0⦌ := functionSpaceVertexEquiv ArrowIndex spaces.{0} G
  let K : spaces.{0} _⦋0⦌ := invF.app (op ⦋0⦌) w
  let isoW₀ := (mapHomotopyCategory (evalAtVertex w ArrowSpaces)).mapIso isoId
  have hSrcW : (evalAtVertex w ArrowSpaces).app (op ⦋0⦌)
      (functionSpaceVertexEquiv ArrowSpaces ArrowSpaces (invF ≫ arrowConst)) =
      arrowConst.app (op ⦋0⦌) K :=
    evalAtVertex_app_functionSpaceVertexEquiv (invF ≫ arrowConst) w
  have hTgtW : (evalAtVertex w ArrowSpaces).app (op ⦋0⦌)
      (functionSpaceVertexEquiv ArrowSpaces ArrowSpaces (𝟙 ArrowSpaces)) = w :=
    evalAtVertex_app_functionSpaceVertexEquiv (𝟙 ArrowSpaces) w
  let iso : HomotopyCategory.mk (arrowConst.app (op ⦋0⦌) K) ≅ HomotopyCategory.mk w :=
    eqToIso (congrArg HomotopyCategory.mk hSrcW).symm ≪≫ isoW₀ ≪≫
      eqToIso (congrArg HomotopyCategory.mk hTgtW)
  let isoTop := (mapHomotopyCategory arrowEvalTop ⋙ spacesπ₀).mapIso iso
  let isoBot :=
    (mapHomotopyCategory (evalAtVertex arrowBotVertex spaces.{0}) ⋙ spacesπ₀).mapIso iso
  have hKTop : (mapHomotopyCategory arrowEvalTop).obj
      (HomotopyCategory.mk (arrowConst.app (op ⦋0⦌) K)) = HomotopyCategory.mk K := by
    change HomotopyCategory.mk ((arrowConst ≫ arrowEvalTop).app (op ⦋0⦌) K) = _
    rw [constDiagramFunctor_evalAtVertex]
    rfl
  have hKBot : (mapHomotopyCategory (evalAtVertex arrowBotVertex spaces.{0})).obj
      (HomotopyCategory.mk (arrowConst.app (op ⦋0⦌) K)) = HomotopyCategory.mk K := by
    change HomotopyCategory.mk
      ((arrowConst ≫ evalAtVertex arrowBotVertex spaces.{0}).app (op ⦋0⦌) K) = _
    rw [constDiagramFunctor_evalAtVertex]
    rfl
  have hwTop : (evalAtVertex arrowTopVertex spaces.{0}).app (op ⦋0⦌) w = vEmpty := by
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
  have hwBot : (evalAtVertex arrowBotVertex spaces.{0}).app (op ⦋0⦌) w = vPt := by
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
  let eTop : spacesπ₀.obj (HomotopyCategory.mk K) ≅ π₀ (discreteKan PEmpty.{1}).obj :=
    eqToIso (congrArg spacesπ₀.obj hKTop).symm ≪≫ isoTop ≪≫
      eqToIso (congrArg spacesπ₀.obj (congrArg HomotopyCategory.mk hwTop))
  let eBot : spacesπ₀.obj (HomotopyCategory.mk K) ≅ π₀ onePointSpace.{0}.obj :=
    eqToIso (congrArg spacesπ₀.obj hKBot).symm ≪≫ isoBot ≪≫
      eqToIso (congrArg spacesπ₀.obj (congrArg HomotopyCategory.mk hwBot))
  let k₀ : spacesπ₀.obj (HomotopyCategory.mk K) :=
    (ConcreteCategory.hom eBot.inv) (π₀.mk PUnit.unit)
  exact PEmpty.elim (π₀DiscreteKanEquiv PEmpty.{1} ((ConcreteCategory.hom eTop.hom) k₀))

/-- `arrowEvalTopMorphism` is not an isomorphism in `rTop.{0}.HomotopyCategory`, even though
`shapeFunctorRTop` maps it to an isomorphism in `proSpaces.{0}.HomotopyCategory`. -/
theorem not_isIso_homMk_arrowEvalTopMorphism :
    ¬ IsIso (HomotopyCategory.homMk (geometricMorphismRTopEdge arrowEvalTopMorphism)) := by
  rw [isIso_homMk_geometricMorphismRTopEdge_iff]
  exact not_categoricalEquivalences_arrowEvalTopMorphism_pushforward

/-! ### 2. Non-trivial composition & 2-out-of-3 witnesses -/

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

/-- The top-stalk point geometric morphism `spaces.{0} ⟶ ArrowSpaces`, whose inverse image is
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

/-- The composite `arrowTopStalkMorphism.comp arrowEvalTopMorphism : spaces.{0} ⟶ spaces.{0}` has
strictly identity inverse image `arrowConst ≫ arrowEvalTop = 𝟙 spaces.{0}`. -/
theorem arrowTopStalk_comp_evalTop_inverseImage :
    (arrowTopStalkMorphism.comp arrowEvalTopMorphism).inverseImage = 𝟙 spaces.{0} :=
  constDiagramFunctor_evalAtVertex ArrowIndex spaces.{0} arrowTopVertex

/-- The composite `arrowTopStalkMorphism.comp arrowEvalTopMorphism` is a choice-free shape
equivalence. -/
theorem isRTopShapeEquivalence_arrowTopStalk_comp_evalTop :
    IsRTopShapeEquivalence (arrowTopStalkMorphism.comp arrowEvalTopMorphism) := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  refine (isRTopShapeEquivalence_congr_inverseImage
    (p₂ := identityMorphism isInfinityTopos_spaces.{0}) ?_).2
    (isRTopShapeEquivalence_identityMorphism isInfinityTopos_spaces.{0})
  rw [arrowTopStalk_comp_evalTop_inverseImage]
  exact .refl _

/-- **Positive 2-out-of-3 witness**: `arrowTopStalkMorphism : spaces.{0} ⟶ ArrowSpaces` is certified
as an `IsRTopShapeEquivalence` directly from `isRTopShapeEquivalence_comp_iff_of_right`, without
computing its right adjoint pushforward or adjunction unit. -/
theorem isRTopShapeEquivalence_arrowTopStalkMorphism :
    IsRTopShapeEquivalence arrowTopStalkMorphism :=
  (isRTopShapeEquivalence_comp_iff_of_right arrowTopStalkMorphism
    isRTopShapeEquivalence_arrowEvalTopMorphism).1
    isRTopShapeEquivalence_arrowTopStalk_comp_evalTop

/-- `arrowTopStalkMorphism` is also not a categorical equivalence of ∞-topoi. -/
theorem not_categoricalEquivalences_arrowTopStalkMorphism_pushforward :
    ¬ SSet.categoricalEquivalences arrowTopStalkMorphism.pushforward := by
  intro hStalk
  have : IsIso (HomotopyCategory.homMk
      (geometricMorphismRTopEdge arrowTopStalkMorphism)) :=
    (isIso_homMk_geometricMorphismRTopEdge_iff arrowTopStalkMorphism).2 hStalk
  have hCompEq : HomotopyCategory.homMk (geometricMorphismRTopEdge arrowTopStalkMorphism) ≫
      HomotopyCategory.homMk (geometricMorphismRTopEdge arrowEvalTopMorphism) =
      𝟙 (HomotopyCategory.mk (toposVertex isInfinityTopos_spaces.{0})) := by
    rw [← homMk_geometricMorphismRTopEdge_comp]
    have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
    have hHom : HomotopyCategory.homMk
        (geometricMorphismRTopEdge (arrowTopStalkMorphism.comp arrowEvalTopMorphism)) =
        HomotopyCategory.homMk
          (geometricMorphismRTopEdge (identityMorphism isInfinityTopos_spaces.{0})) :=
      (homMk_geometricMorphismRTopEdge_eq_iff_inverseImage _ _).2
        (by rw [arrowTopStalk_comp_evalTop_inverseImage]; exact .refl _)
    rw [hHom, homMk_geometricMorphismRTopEdge_identityMorphism]
  have : IsIso (HomotopyCategory.homMk (geometricMorphismRTopEdge arrowTopStalkMorphism) ≫
      HomotopyCategory.homMk (geometricMorphismRTopEdge arrowEvalTopMorphism)) :=
    hCompEq.symm ▸ inferInstance
  exact not_isIso_homMk_arrowEvalTopMorphism
    (IsIso.of_isIso_comp_left
      (HomotopyCategory.homMk (geometricMorphismRTopEdge arrowTopStalkMorphism)) _)

/-- Composing in the opposite order produces a non-equivalence idempotent geometric morphism
`ArrowSpaces ⟶ ArrowSpaces` which is a choice-free shape equivalence. -/
def arrowIdempotentProjector : GeometricMorphism.{0, 1} ArrowSpaces ArrowSpaces :=
  arrowEvalTopMorphism.comp arrowTopStalkMorphism

theorem isRTopShapeEquivalence_arrowIdempotentProjector :
    IsRTopShapeEquivalence arrowIdempotentProjector :=
  isRTopShapeEquivalence_arrowEvalTopMorphism.comp isRTopShapeEquivalence_arrowTopStalkMorphism

/-! ### 3. Negative witness (`𝒮 × 𝒮 ⟶ 𝒮`) and negative 2-out-of-3 sharpness -/

/-- Two-point index type in `Type 1`. -/
abbrev Two : Type 1 := ULift.{1} Bool

/-- **Negative witness**: `powerMorphism Two : 𝒮 × 𝒮 ⟶ 𝒮` is not a choice-free shape equivalence. -/
theorem not_isRTopShapeEquivalence_powerMorphism_two :
    ¬ IsRTopShapeEquivalence (powerMorphism Two) := by
  rw [isRTopShapeEquivalence_iff_isShapeEquivalence _
    (identityMorphism (powerMorphism Two).targetTopos)]
  exact not_isShapeEquivalence_powerMorphism Two

/-- `shapeFunctorRTop` does not map `powerMorphism Two` to an isomorphism in `hPro(𝒮)`. -/
theorem not_isIso_shapeFunctorRTop_powerMorphism_two :
    ¬ IsIso (shapeFunctorRTop.map
      (HomotopyCategory.homMk (geometricMorphismRTopEdge (powerMorphism Two)))) :=
  not_isRTopShapeEquivalence_powerMorphism_two

/-- Inclusion of the `false` factor `spaces.{0} ⟶ ∏ᶜ fun _ : Two ↦ spaces.{0}`. -/
def twoFactorInclusion :
    GeometricMorphism.{0, 1} spaces.{0} (∏ᶜ fun _ : Two ↦ spaces.{0}) :=
  productGeometricMorphism (fun _ : Two ↦ isInfinityTopos_spaces.{0})
    (fun _ : Two ↦ isFinal_onePointSpace.{0}) ⟨false⟩

/-- The composite `twoFactorInclusion.comp (powerMorphism Two) : 𝒮 ⟶ 𝒮` is a shape equivalence. -/
theorem isRTopShapeEquivalence_twoFactorInclusion_comp_powerMorphism :
    IsRTopShapeEquivalence (twoFactorInclusion.comp (powerMorphism Two)) := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  refine (isRTopShapeEquivalence_congr_inverseImage
    (p₂ := identityMorphism isInfinityTopos_spaces.{0}) ?_).2
    (isRTopShapeEquivalence_identityMorphism isInfinityTopos_spaces.{0})
  change AreHomotopic
    ((powerMorphism Two).inverseImage ≫ twoFactorInclusion.inverseImage) (𝟙 spaces.{0})
  rw [powerMorphism_inverseImage, twoFactorInclusion, productGeometricMorphism_inverseImage,
    diagonal_π]
  exact .refl _

/-- **Negative 2-out-of-3 sharpness**: although `twoFactorInclusion.comp (powerMorphism Two)` is a
shape equivalence, `twoFactorInclusion : 𝒮 ⟶ 𝒮 × 𝒮` is not a shape equivalence (if it were,
`isRTopShapeEquivalence_comp_iff_of_left` would force `powerMorphism Two` to be one). -/
theorem not_isRTopShapeEquivalence_twoFactorInclusion :
    ¬ IsRTopShapeEquivalence twoFactorInclusion := fun hIncl ↦
  not_isRTopShapeEquivalence_powerMorphism_two
    ((isRTopShapeEquivalence_comp_iff_of_left (powerMorphism Two) hIncl).1
      isRTopShapeEquivalence_twoFactorInclusion_comp_powerMorphism)

/-! ### 4. Variance guard witness (`Δ[0] ⟶ 𝒮`, Hub `#3657`) -/

/-- Explicit covariant shape morphism `shapeFunctorRTop.obj [Δ[0]] ⟶ shapeFunctorRTop.obj [𝒮]`
induced by `degeneratePointMorphism.{0} : Δ[0] ⟶ spaces.{0}`. -/
def covariantDegenerateShapeHom :
    shapeFunctorRTop.{0}.obj
        (HomotopyCategory.mk (toposVertex degeneratePointMorphism.{0}.sourceTopos)) ⟶
      shapeFunctorRTop.{0}.obj
        (HomotopyCategory.mk (toposVertex degeneratePointMorphism.{0}.targetTopos)) :=
  shapeFunctorRTop.{0}.map
    (HomotopyCategory.homMk (geometricMorphismRTopEdge degeneratePointMorphism.{0}))

/-- Concrete universe-`0` witnesses of the Hub `#3657` `Pro(𝒮)` variance asymmetry: the covariant
direction `Sh(Δ[0]) ⟶ Sh(𝒮)` is inhabited while the reversed direction `Sh(𝒮) ⟶ Sh(Δ[0])` is
empty, for both `toposShape` and `shapeFunctorRTop`. -/
theorem nonempty_covariant_degeneratePoint_toposShape_zero :
    Nonempty (HomotopyCategory.mk (toposShape degeneratePointMorphism.{0}) ⟶
      HomotopyCategory.mk (toposShape (identityMorphism isInfinityTopos_spaces.{0}))) :=
  nonempty_covariant_degeneratePoint_toposShape_hom.{0}

theorem isEmpty_contravariant_degeneratePoint_toposShape_zero :
    IsEmpty (HomotopyCategory.mk (toposShape (identityMorphism isInfinityTopos_spaces.{0})) ⟶
      HomotopyCategory.mk (toposShape degeneratePointMorphism.{0})) :=
  isEmpty_contravariant_degeneratePoint_toposShape_hom.{0}

theorem nonempty_covariant_degeneratePoint_shapeFunctorRTop_zero :
    Nonempty (shapeFunctorRTop.{0}.obj
        (HomotopyCategory.mk (toposVertex degeneratePointMorphism.{0}.sourceTopos)) ⟶
      shapeFunctorRTop.{0}.obj (HomotopyCategory.mk spacesRTopVertex.{0})) :=
  nonempty_covariant_degeneratePoint_shapeFunctorRTop_hom.{0}

theorem isEmpty_contravariant_degeneratePoint_shapeFunctorRTop_zero :
    IsEmpty (shapeFunctorRTop.{0}.obj (HomotopyCategory.mk spacesRTopVertex.{0}) ⟶
      shapeFunctorRTop.{0}.obj
        (HomotopyCategory.mk (toposVertex degeneratePointMorphism.{0}.sourceTopos))) :=
  isEmpty_contravariant_degeneratePoint_shapeFunctorRTop_hom.{0}

/-! ### 5. Consolidated intrinsic-shape comparisons (`IsIntrinsicShapeEquivalence` & `intrinsicShapeMap`) -/

/-- `arrowEvalTopMorphism` satisfies `ToposShape.IsIntrinsicShapeEquivalence` directly via the
consolidated comparison `isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence`. -/
theorem isIntrinsicShapeEquivalence_arrowEvalTopMorphism :
    IsIntrinsicShapeEquivalence arrowEvalTopMorphism :=
  (isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence arrowEvalTopMorphism).1
    isRTopShapeEquivalence_arrowEvalTopMorphism

/-- 2-out-of-3 transfer onto `ToposShape.IsIntrinsicShapeEquivalence`: `arrowTopStalkMorphism` is
an intrinsic shape equivalence without computing its right adjoint or unit. -/
theorem isIntrinsicShapeEquivalence_arrowTopStalkMorphism :
    IsIntrinsicShapeEquivalence arrowTopStalkMorphism :=
  (isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence arrowTopStalkMorphism).1
    isRTopShapeEquivalence_arrowTopStalkMorphism

/-- Morphism-level comparison on `arrowEvalTopMorphism` identifying `shapeFunctorRTop.map` with
`ToposShape.intrinsicShapeMap` up to `shapeFunctorRTopObjIsoIntrinsic`. -/
theorem shapeFunctorRTop_arrowEvalTopMorphism_eq_intrinsicShapeMap :
    shapeFunctorRTop.map (HomotopyCategory.homMk (geometricMorphismRTopEdge arrowEvalTopMorphism)) =
      (shapeFunctorRTopObjIsoIntrinsic arrowEvalTopMorphism.sourceTopos).hom ≫
        intrinsicShapeMap arrowEvalTopMorphism.sourceTopos arrowEvalTopMorphism.targetTopos
          arrowEvalTopMorphism ≫
        (shapeFunctorRTopObjIsoIntrinsic arrowEvalTopMorphism.targetTopos).inv :=
  shapeFunctorRTop_map_geometricMorphismRTopEdge_eq_intrinsicShapeMap arrowEvalTopMorphism

/-- Negative intrinsic-shape control: `powerMorphism Two : 𝒮 × 𝒮 ⟶ 𝒮` fails
`ToposShape.IsIntrinsicShapeEquivalence`. -/
theorem not_isIntrinsicShapeEquivalence_powerMorphism_two :
    ¬ IsIntrinsicShapeEquivalence (powerMorphism Two) :=
  (isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence (powerMorphism Two)).not.1
    not_isRTopShapeEquivalence_powerMorphism_two

/-- Negative intrinsic-shape control: `degeneratePointMorphism.{0} : Δ[0] ⟶ 𝒮` fails
`ToposShape.IsIntrinsicShapeEquivalence`. -/
theorem not_isIntrinsicShapeEquivalence_degeneratePointMorphism :
    ¬ IsIntrinsicShapeEquivalence degeneratePointMorphism.{0} :=
  (isRTopShapeEquivalence_iff_isIntrinsicShapeEquivalence degeneratePointMorphism.{0}).not.1
    not_isRTopShapeEquivalence_degeneratePointMorphism.{0}

end

end Examples.ShapeFunctorRemark
