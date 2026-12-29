module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Squares
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Group
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.Compatibility
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.LocalSystem
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.DiscreteSlice
import all HigherToposTheory.Chapter5.StrictDiagramEvaluation
import all HigherToposTheory.Chapter1.NerveEdgeLocalization
import all HigherToposTheory.Chapter2.CartesianFibrations
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter5.IndOrdinaryCategories
import all HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import all HigherToposTheory.Chapter1.SpacesComponents
import Mathlib.Algebra.Category.Grp.CartesianMonoidal

/-!
# Bands on the point and on the sign local system
-/

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem HigherToposTheory.RelativeBandFunctor
open SignSquares
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace SignObstruction
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev vEdge := (nerveEdgeOfHom signVertical).map evaluateArrow
abbrev pEdge := (nerveEdgeOfHom positiveRepresentative).map evaluateArrow
theorem v_nontrivial : homMk vEdge ≠ 𝟙 _ := by
  intro he
  have hh := congrArg (SSet.mapHomotopyCategory (arrowEndpoint spaces.{0} 0)).map he
  rw [SSet.mapHomotopyCategory_map_homMk, CategoryTheory.Functor.map_id] at hh
  exact negation_not_id (verticalEndpoint 0) (Iso.refl _) (by
    simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id]
    exact vertical_source) hh

theorem v_fixes_p : homMk vEdge ≫ homMk pEdge = homMk pEdge := by
  obtain ⟨p, _, hp, _, bp, _, _, _, eq, _⟩ := signVertical_prism
  have ep : p = positiveRepresentative := by
    apply InducedCategory.hom_ext
    apply NatTrans.ext
    funext i
    fin_cases i
    · exact hp
    · exact bp
  rw [ep] at eq
  exact eq
abbrev ambient := SSet.mapHomotopyCategory (discreteArrowCartIncl spaces.{0})
abbrev target := SSet.mapHomotopyCategory (arrowEndpoint spaces.{0} 1)
theorem vertical_base : target.map (homMk vEdge) = 𝟙 _ := by
  rw [target, SSet.mapHomotopyCategory_map_homMk]
  change homMk (verticalEndpoint 1) = _
  rw [vertical_target, HomotopyCategory.homMk_id]
  rfl

theorem actual_base (hX : IsInfinityTopos.{0,1} spaces.{0}) (a : RelativeBand hX)
    (v : a ⟶ a) (hv : target.map (ambient.map v.hom) = 𝟙 _) :
    (relativeBandToBase hX).map v = 𝟙 _ := by
  change eqToHom a.mapTarget_obj_arrowVertex.symm ≫
      (SSet.mapHomotopyCategory (discreteArrowCartTarget spaces.{0})).map v.hom ≫
      eqToHom a.mapTarget_obj_arrowVertex = 𝟙 _
  have t : (SSet.mapHomotopyCategory (discreteArrowCartTarget spaces.{0})).map v.hom = 𝟙 _ := by
    rw [discreteArrowCartTarget_eq]
    have e : SSet.mapHomotopyCategory (discreteArrowCartIncl spaces.{0} ≫ arrowEndpoint spaces.{0} 1) =
        ambient ⋙ target := congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
    rw [e]
    exact hv
  rw [t, Category.id_comp, eqToHom_trans, eqToHom_refl]
abbrev zObj := HomotopyCategory.mk (evaluateArrow.app (op ⦋0⦌)
  ((simplicialNerveVertexEquiv SignSquares.D).symm Zdiagram))
abbrev eObj := HomotopyCategory.mk (evaluateArrow.app (op ⦋0⦌)
  ((simplicialNerveVertexEquiv SignSquares.D).symm Ediagram))
abbrev underlying {hX : IsInfinityTopos.{0,1} spaces.{0}} (a : RelativeBand hX) :=
  ambient.obj (HomotopyCategory.mk a.arrowVertex)
def targetIso (hX : IsInfinityTopos.{0,1} spaces.{0}) :
    eObj ≅ underlying (signBand hX) :=
  eqToIso (congrArg HomotopyCategory.mk evaluateArrow_target)

theorem actual_sign_obstruction (hX : IsInfinityTopos.{0,1} spaces.{0})
    (a : RelativeBand hX) (i : underlying a ≅ zObj)
    (v : a ⟶ a) (w : a ⟶ signBand hX)
    (hv : ambient.map v.hom ≫ i.hom = i.hom ≫ homMk vEdge)
    (hw : ambient.map w.hom = i.hom ≫ homMk pEdge ≫ (targetIso hX).hom) :
    ¬ (relativeBandToBase hX).IsPreFibered := by
  have hn : v ≠ 𝟙 a := by
    intro h
    subst v
    change ambient.map (𝟙 _) ≫ i.hom = _ at hv
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hv
    apply v_nontrivial
    apply (cancel_epi i.hom).mp
    rw [Category.comp_id]
    exact hv.symm
  have hb := congrArg target.map hv
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    vertical_base, Category.comp_id] at hb
  refine checkOrdinaryProjection hX w v hn (actual_base hX a v ?_) ?_
  · apply (cancel_mono (target.map i.hom)).mp
    rw [Category.id_comp]
    exact hb
  · apply PrismPath.band_eq_of_ambient
    change ambient.map (v.hom ≫ w.hom) = ambient.map w.hom
    rw [CategoryTheory.Functor.map_comp, hw, ← Category.assoc, hv,
      Category.assoc, ← Category.assoc (homMk vEdge), v_fixes_p]
end
end SignObstruction

end

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem HigherToposTheory.RelativeBandFunctor
open SignSquares
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace SignObstruction
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
theorem signVertical_invol : signVertical ≫ signVertical = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext i
  change signVertical.hom.app i ≫ signVertical.hom.app i = 𝟙 _
  fin_cases i
  · change nerveMap verticalNeg ≫ nerveMap verticalNeg = 𝟙 _
    rw [nerveMap_comp]
    have h : verticalNeg ⋙ verticalNeg = 𝟭 (Discrete ℤ) := by
      refine CategoryTheory.Functor.ext ?_ ?_
      · intro x
        apply Discrete.ext
        change - -x.as = x.as
        rw [neg_neg]
      · intros
        exact Subsingleton.elim _ _
    rw [h, nerveMap_id]
  · exact Category.id_comp (𝟙 SignLocalSystem.pt)

theorem vinvol : homMk vEdge ≫ homMk vEdge = 𝟙 _ := by
  have h := HomotopyCategory.homMk_comp_homMk
    ((simplicialNerveCompStruct signVertical signVertical).map evaluateArrow)
  rw [signVertical_invol, nerveEdgeOfHom_id, Edge.map_id, HomotopyCategory.homMk_id] at h
  exact h

theorem vCartesian : HigherToposTheory.IsCartesianEdge (arrowEndpoint spaces.{0} 1)
    (SSet.yonedaEquiv.symm vEdge.edge) := by
  have hCocart : HigherToposTheory.IsCocartesianFibration (arrowEndpoint spaces.{0} 1) :=
    LeftExtensionCylinder.isCartesianFibration_op_arrowEndpoint
  let : InnerFibration (arrowEndpoint spaces.{0} 1) :=
    ⟨((isCocartesianFibration_iff_shared _).1 hCocart).1⟩
  have h : IsIso (homMk vEdge) := ⟨homMk vEdge, vinvol, vinvol⟩
  exact ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map _ vEdge).mp h).1
end
end SignObstruction

end

section
open CategoryTheory Limits Opposite SSet HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeBandFunctor
open SignLocalSystem SignSquares
open scoped Simplicial SSet.modelCategoryQuillen

namespace SignObstruction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
private local instance sourceKan : topZ.KanComplex := kanComplex_nerve_of_isGroupoid _
private local instance pointKan : pt.KanComplex := kanComplex_nerve_of_isGroupoid _

private def pointTerminal : IsTerminal SignLocalSystem.pt :=
  SSet.stdSimplex.isTerminalObj₀.ofIso signPointIso

private theorem sourceFibration : Fibration r :=
  (isFibrant_iff_of_isTerminal r pointTerminal).1 inferInstance

private theorem sourceFiber (v : (Δ[0] : SSet.{0}) ⟶ pt) :
    IsHomotopyTruncated 0 (pullback r v) := by
  have hv : v = signPointIso.hom := pointTerminal.hom_ext _ _
  subst v
  let e := asIso (pullback.fst r signPointIso.hom) ≪≫
    asIso (HigherToposTheory.RelativeNerve.discreteNerveToConstant ℤ)
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e.hom) 0).2
      (isHomotopyTruncated_zero_const ℤ)

private theorem sourceSlice : IsTruncatedObject 0 (overcategoryVertex (spacesEdge r)) := by
  let := sourceFibration
  exact truncatedSliceVertex r sourceFiber

set_option quotPrecheck false
local notation "P₀" => spaces.ofKan (KanCat.of pt)
local notation "T" => sliceAt spaces.{0} P₀
private local instance pointSliceQuasi : (T).Quasicategory := quasicategory_simplicialOvercategory _

private def sourceDisc : discreteObjectsCategory (T) :=
  HomotopyCategory.mk (X := (truncatedObjects 0 (T) : SSet.{1}))
    ⟨overcategoryVertex (spacesEdge r), (mem_fullSubcategory_obj_zero _ _).2 sourceSlice⟩

variable (hX : IsInfinityTopos.{0,1} spaces.{0})
local notation "SourceGroup" => (letI := discSliceCart hX P₀
                                 letI := discSliceBraided hX P₀
                                 CommGrpObj sourceDisc)

private def sourceBand (G : SourceGroup) : RelativeBand hX := by
  letI := discSliceCart hX P₀
  letI := discSliceBraided hX P₀
  letI := G
  exact ⟨P₀, CommGrp.mk sourceDisc⟩

private def sourceIso (G : SourceGroup) : underlying (sourceBand hX G) ≅ zObj :=
  (eqToIso (congrArg HomotopyCategory.mk evaluateArrow_source)).symm

open SSet.HomotopyCategory (homMk)

private theorem sourceBand_vertex (G : SourceGroup) :
    (sourceBand hX G).sliceVertex = overcategoryVertex (spacesEdge r) := rfl

private theorem obstructionWithSource (G : SourceGroup)
    (v : sourceBand hX G ⟶ sourceBand hX G) (w : sourceBand hX G ⟶ signBand hX)
    (hv : ambient.map v.hom ≫ (sourceIso hX G).hom = (sourceIso hX G).hom ≫ homMk vEdge)
    (hw : ambient.map w.hom = (sourceIso hX G).hom ≫ homMk pEdge ≫ (targetIso hX).hom) :
    ¬ (relativeBandToBase hX).IsPreFibered :=
  actual_sign_obstruction hX (sourceBand hX G) (sourceIso hX G) v w hv hw

end
end SignObstruction

end

section
open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace SignObstruction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Restrict the given Cartesian square without changing its ambient edge. -/
private theorem liftCartesianSquare {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} (a b : RelativeBand hX)
    (eArr : Edge ((discreteArrowCartIncl X).app (op ⦋0⦌) a.arrowVertex)
      ((discreteArrowCartIncl X).app (op ⦋0⦌) b.arrowVertex))
    (hc : HigherToposTheory.IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm eArr.edge)) :
    ∃ s : Edge a.arrowVertex b.arrowVertex, s.map (discreteArrowCartIncl X) = eArr := by
  have heCart := (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hc
  -- Endpoint and interval checks from RelativeBandFunctor.lean, lines 1802–1862.
  have hMemFull : eArr.edge ∈ (truncatedArrowFullSubcategory X 2).obj (op ⦋1⦌) := by
    change eArr.edge ∈ (fullSubcategory _ _).obj (op ⦋1⦌)
    rw [mem_fullSubcategory_obj]
    intro v
    have hv : v = SimplexCategory.δ (0 : Fin 2) ∨ v = SimplexCategory.δ (1 : Fin 2) := by
      by_cases h0 : v.toOrderHom 0 = 0
      · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ h0)
      · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ (Fin.eq_one_of_ne_zero _ h0))
    rcases hv with rfl | rfl
    · have htgt : ((ihom Δ[1]).obj X).map (SimplexCategory.δ (0 : Fin 2)).op eArr.edge =
          (discreteArrowCartIncl X).app (op ⦋0⦌) b.arrowVertex := eArr.tgt_eq
      rw [htgt]
      exact (mem_fullSubcategory_obj_zero _ _).1 b.arrowVertex.val.property
    · have hsrc : ((ihom Δ[1]).obj X).map (SimplexCategory.δ (1 : Fin 2)).op eArr.edge =
          (discreteArrowCartIncl X).app (op ⦋0⦌) a.arrowVertex := eArr.src_eq
      rw [hsrc]
      exact (mem_fullSubcategory_obj_zero _ _).1 a.arrowVertex.val.property
  have hMemCart : (⟨eArr.edge, hMemFull⟩ : (truncatedArrowFullSubcategory X 2 : SSet.{u + 1}) _⦋1⦌) ∈
      (truncatedArrowPullbackSubcategory X 2).obj (op ⦋1⦌) := by
    rw [mem_truncatedArrowPullbackSubcategory_iff 2 (fun p ↦ by
      obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩)]
    intro a1
    let fa : Fin 2 →o Fin 2 := stdSimplex.asOrderHom (SSet.yonedaEquiv a1)
    have hconst_of (c₀ : Fin 2) (h0 : fa 0 = c₀) (h1 : fa 1 = c₀) :
        a1 = SSet.const (stdSimplex.obj₀Equiv.symm c₀) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro k
      fin_cases k
      · exact h0
      · exact h1
    have hmono : fa 0 ≤ fa 1 := fa.monotone (show (0 : Fin 2) ≤ 1 by decide)
    match h0 : fa 0, h1 : fa 1 with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      rw [hconst_of 0 h0 h1, SSet.const_comp, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
      exact isPCartesianEdge_const (arrowEndpoint X 1) _
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hid : a1 = 𝟙 Δ[1] := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext
        intro k
        fin_cases k
        · exact h0
        · exact h1
      rw [hid, Category.id_comp]
      exact heCart
    | ⟨1, _⟩, ⟨0, _⟩ =>
      exfalso
      have : (1 : ℕ) ≤ 0 := by simpa [h0, h1] using Fin.le_iff_val_le_val.1 hmono
      omega
    | ⟨1, _⟩, ⟨1, _⟩ =>
      rw [hconst_of 1 h0 h1, SSet.const_comp, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
      exact isPCartesianEdge_const (arrowEndpoint X 1) _
  let sEdge : Edge a.arrowVertex b.arrowVertex :=
    Edge.mk ⟨⟨eArr.edge, hMemFull⟩, hMemCart⟩
      (Subtype.ext (Subtype.ext eArr.src_eq))
      (Subtype.ext (Subtype.ext eArr.tgt_eq))
  exact ⟨sEdge, Edge.ext rfl⟩

private theorem transportHom {C : SSet.{u}} {x y x' y' : C _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') :
    homMk (e.ofEq hx hy) = eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
      homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst x' y'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

open SignSquares HigherToposTheory.StrictDiagram SignLocalSystem
open LeanFormalizations.Quasicategories
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

local instance : topZ.KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : pt.KanComplex := kanComplex_nerve_of_isGroupoid _

/-- The positive sign square, retaining both the representative and the equation
needed by actual_sign_obstruction. Only the source band remains to be identified. -/
private theorem liftPositive (hX : IsInfinityTopos.{0,1} spaces.{0}) (a : RelativeBand hX)
    (ha : (discreteArrowCartIncl spaces.{0}).app (op ⦋0⦌) a.arrowVertex =
      (overcategoryArrow (SSet.const (spaces.ofKan (KanCat.of pt)))).app (op ⦋0⦌)
        (overcategoryVertex (spacesEdge r))) :
    let hs := ha.trans evaluateArrow_source.symm
    ∃ s : Edge a.arrowVertex (signBand hX).arrowVertex,
      (s.map (discreteArrowCartIncl spaces.{0})).edge = pEdge.edge ∧
      ambient.map (homMk s) = (eqToIso (congrArg HomotopyCategory.mk hs)).hom ≫
        homMk pEdge ≫ (targetIso hX).hom := by
  intro hsrc
  have hb : evaluateArrow.app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv SignSquares.D).symm Ediagram) =
      (discreteArrowCartIncl spaces.{0}).app (op ⦋0⦌) (signBand hX).arrowVertex :=
    evaluateArrow_target
  obtain ⟨s, hs⟩ := liftCartesianSquare a (signBand hX) (pEdge.ofEq hsrc.symm hb)
    positiveRepresentative_cartesian
  refine ⟨s, ?_, ?_⟩
  · rw [hs]
    rfl
  unfold ambient
  rw [SSet.mapHomotopyCategory_map_homMk, hs, transportHom]
  rfl

end
end SignObstruction

end

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem HigherToposTheory.RelativeBandFunctor
open SignSquares
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace SignObstruction
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (hX : IsInfinityTopos.{0,1} spaces.{0})
attribute [local instance] pointKan sourceKan pointSliceQuasi
set_option quotPrecheck false
local notation "P₀" => spaces.ofKan (KanCat.of SignLocalSystem.pt)
local notation "SG" => (letI := discSliceCart hX P₀
                        letI := discSliceBraided hX P₀
                        CommGrpObj sourceDisc)

theorem concreteSquares (G : SG) :
    let a := sourceBand hX G
    ∃ (s : Edge a.arrowVertex a.arrowVertex) (t : Edge a.arrowVertex (signBand hX).arrowVertex),
      (s.map (discreteArrowCartIncl spaces.{0})).edge = vEdge.edge ∧
      (t.map (discreteArrowCartIncl spaces.{0})).edge = pEdge.edge ∧
      (IsGroupPullbackHom hX a a (homMk s) →
        IsGroupPullbackHom hX a (signBand hX) (homMk t) →
        ¬ (relativeBandToBase hX).IsPreFibered) := by
  intro a
  have ha : evaluateArrow.app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv SignSquares.D).symm Zdiagram) =
      (discreteArrowCartIncl spaces.{0}).app (op ⦋0⦌) a.arrowVertex := evaluateArrow_source
  obtain ⟨s, hs⟩ := liftCartesianSquare a a (vEdge.ofEq ha ha) vCartesian
  obtain ⟨t, ht, hw⟩ := liftPositive hX a rfl
  refine ⟨s, t, ?_, ht, fun h₁ h₂ ↦ ?_⟩
  · rw [hs]
    rfl
  · let v : a ⟶ a := ⟨homMk s, h₁⟩
    let w : a ⟶ signBand hX := ⟨homMk t, h₂⟩
    refine actual_sign_obstruction hX a (sourceIso hX G) v w ?_ hw
    change ambient.map (homMk s) ≫ _ = _
    unfold ambient
    rw [SSet.mapHomotopyCategory_map_homMk, hs, transportHom]
    change ((sourceIso hX G).hom ≫ homMk vEdge ≫ (sourceIso hX G).inv) ≫
      (sourceIso hX G).hom = _
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
end
end SignObstruction

end

section
open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open SignLocalSystem HigherToposTheory.RelativeBandFunctor
open SignSquares
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
namespace SignObstruction
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory.Limits SimplicialMap
attribute [local instance] pointKan sourceKan pointSliceQuasi
set_option quotPrecheck false
local notation "P₀" => spaces.ofKan (KanCat.of SignLocalSystem.pt)
local notation "T" => sliceAt spaces.{0} P₀
local notation "π" => ((simplicialOvercategoryProjection (SSet.const P₀)) : (T) ⟶ spaces.{0})
private theorem ptFinal : IsFinal spaces.{0} P₀ := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  intro x
  rw [← spaces.ofKan_vertexEquiv x]
  let X := spaces.vertexEquiv x
  let K := SignLocalSystem.pt
  let L := SSet.uliftFunctor.{1,0}
  let sing := rightMappingSingular.{1} coherentRealizationObjectsIso
  let hK : IsTerminal K := pointTerminal
  let hHom := hK.isTerminalObj (ihom X.obj)
  let hL : IsTerminal onePointSpace.{0}.obj := Functor.isTerminalConst _
    ((Types.isTerminalEquivUnique PUnit.{1}).symm inferInstance)
  let hLift : IsTerminal (L.obj onePointSpace.{0}.obj) := Functor.isTerminalConst _
    ((Types.isTerminalEquivUnique (ULift.{1} PUnit.{1})).symm inferInstance)
  let e := spacesRightMappingIso X (KanCat.of K) ≪≫
    sing.mapIso (L.mapIso (hHom.uniqueUpToIso hL))
  let := (rightMappingAdjunction coherentRealizationObjectsIso).isRightAdjoint
  let h := (hLift.isTerminalObj sing).ofIso e.symm
  have := isIso_of_isTerminal h terminalIsTerminal (terminal.from _)
  exact trivialKanFibrations.of_isIso _
private theorem ptEquiv : categoricalEquivalences (π) := by
  apply categoricalEquivalence_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ptFinal
private def Fpt := discreteObjectsInclusion (T) ⋙ mapHomotopyCategory (π) ⋙ spacesπ₀
private def chartInt : Fpt.obj sourceDisc ≃ Multiplicative ℤ := by
  change π₀ (spaces.vertexEquiv (((π).app (op ⦋0⦌)) (overcategoryVertex (spacesEdge r)))).obj ≃ _
  rw [simplicialOvercategoryProjection_overcategoryVertex, spaces.vertexEquiv_ofKan]
  exact (π₀Functor.mapIso (asIso (RelativeNerve.discreteNerveToConstant ℤ))).toEquiv.trans
    ((π₀DiscreteKanEquiv ℤ).trans Multiplicative.ofAdd)
private def mapsInt (Z : discreteObjectsCategory (T)) :
    (Z ⟶ sourceDisc) ≃ (Fpt.obj Z → Multiplicative ℤ) := by
  let I := discreteObjectsInclusion (T)
  let J := mapHomotopyCategory (π)
  have h : SimplicialMap.IsCategoricalEquivalence (π) := .of_categoricalEquivalences _ ptEquiv
  letI : J.IsEquivalence := h.isEquivalence_mapHomotopyCategory
  let fi : I.FullyFaithful := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 (T))).ordinary.some
  let fj := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful J
  have ht := (isTruncatedObject_iff_of_categoricalEquivalence ptEquiv _).2 sourceSlice
  let e := Equiv.ofBijective _ (bijective_spacesπ₀_map_of_isTruncatedObject
    (x := (π).app (op ⦋0⦌) (HomotopyCategory.objEquiv (I.obj Z))) ht)
  exact fi.homEquiv.trans (fj.homEquiv.trans (e.trans
    ((TypeCat.homEquiv).trans (Equiv.arrowCongr (Equiv.refl _) chartInt))))
private def intGroups : (discreteObjectsCategory (T))ᵒᵖ ⥤ CommGrpCat.{0} where
  obj Z := CommGrpCat.of (Fpt.obj Z.unop → Multiplicative ℤ)
  map f := CommGrpCat.ofHom {
    toFun := fun a t => a (Fpt.map f.unop t)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  map_id Z := by
    ext a t
    change a (Fpt.map (𝟙 Z.unop) t) = a t
    rw [Fpt.map_id]
    rfl
  map_comp {X Y Z} f g := by
    ext a t
    change a (Fpt.map (g.unop ≫ f.unop) t) = a (Fpt.map f.unop (Fpt.map g.unop t))
    rw [Fpt.map_comp]
    rfl
private def intChart : (intGroups ⋙ forget _).RepresentableBy sourceDisc where
  homEquiv {Z} := mapsInt Z
  homEquiv_comp f g := by
    funext t
    change chartInt (Fpt.map (f ≫ g) t) = chartInt (Fpt.map g (Fpt.map f t))
    rw [Fpt.map_comp]
    rfl
@[instance_reducible]
private def pointGroup (hX : IsInfinityTopos.{0,1} spaces.{0}) :
    letI := discSliceCart hX P₀
    letI := discSliceBraided hX P₀
    CommGrpObj sourceDisc := by
  letI := discSliceCart hX P₀
  letI := discSliceBraided hX P₀
  exact CommGrpObj.ofRepresentableBy sourceDisc _ intChart
variable (hX : IsInfinityTopos.{0,1} spaces.{0})
theorem integerSquares :
    let a := sourceBand hX (pointGroup hX)
    ∃ (s : Edge a.arrowVertex a.arrowVertex) (t : Edge a.arrowVertex (signBand hX).arrowVertex),
      (s.map (discreteArrowCartIncl spaces.{0})).edge = vEdge.edge ∧
      (t.map (discreteArrowCartIncl spaces.{0})).edge = pEdge.edge ∧
      (IsGroupPullbackHom hX a a (homMk s) →
        IsGroupPullbackHom hX a (signBand hX) (homMk t) →
        ¬ (relativeBandToBase hX).IsPreFibered) := by
  exact concreteSquares hX (pointGroup hX)
end
end SignObstruction

end
