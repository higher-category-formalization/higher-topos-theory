module

import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf

open CategoryTheory EnrichedCategory Opposite HigherToposTheory SSet
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev T : SSet.{0} := Δ[2]
private abbrev edge01 : I ⟶ T := stdSimplex.δ (2 : Fin 3)
private abbrev transition : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev F : Fin 2 ⥤ MarkedSSet.{0} :=
  ComposableArrows.mk₁ (MarkedSSet.sharp.map edge01)
private abbrev G : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase (Fin 2)) :=
  ordinaryOppositeMarkedPresheaf F

private abbrev g : I ⟶ @EnrichedCategory.Hom SSet.{0} _ _ (OrdinaryOppositeBase (Fin 2)) _
    (op (1 : Fin 2)) (op (0 : Fin 2)) := SSet.yonedaEquiv.symm transition.op

private abbrev e : I ⟶ I.op := opEdgeMap (𝟙 I)

-- The enriched action uses the nonidentity arrow 0 → 1 of the nonconstant diagram.
-- The original reversed edge of Δ¹ is sent to the reversed 0 → 1 edge of Δ².
set_option backward.isDefEq.respectTransparency false in
example : ∃ t : I ⟶ T.op,
    t = G.diagram.presheaf.translateSimplex g e ∧
    t ∈ G.marked (op (1 : Fin 2)) ∧
    MarkedSSet.unopEdge t = edge01 ∧
    t ∉ Set.range (SSet.const (X := I) (Y := T.op)) := by
  have h : G.diagram.presheaf.translateSimplex g e = opEdgeMap edge01 := by
    change (ordinaryOppositePresheaf (F ⋙ MarkedSSet.forget)).translateSimplex g e = _
    rw [ordinaryOppositePresheaf_translate (F ⋙ MarkedSSet.forget) (a := 1) (b := 0)]
    rw [Equiv.apply_symm_apply]
    change opEdgeMap (𝟙 I) ≫ SSet.opFunctor.map edge01 = opEdgeMap edge01
    unfold opEdgeMap
    simp
  refine ⟨opEdgeMap edge01, h.symm, ?_, MarkedSSet.unopEdge_opEdgeMap edge01, ?_⟩
  · rw [← h]
    exact G.action_mem g (show e ∈ G.marked (op (0 : Fin 2)) from trivial)
  · rintro ⟨v, hv⟩
    have he := congrArg MarkedSSet.unopEdge hv
    rw [MarkedSSet.unopEdge_const, MarkedSSet.unopEdge_opEdgeMap] at he
    have h0 := congrArg (fun k : I ⟶ T ↦ SSet.yonedaEquiv k 0) he
    have h1 := congrArg (fun k : I ⟶ T ↦ SSet.yonedaEquiv k 1) he
    have hconst : (SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv v) : I ⟶ T)) 0 =
        (SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv v) : I ⟶ T)) 1 := rfl
    have hbad : (0 : Fin 3) = 1 := h0.symm.trans (hconst.trans h1)
    exact (by decide : (0 : Fin 3) ≠ 1) hbad

private abbrev constant : Fin 2 ⥤ MarkedSSet.{0} :=
  ComposableArrows.mk₁ (𝟙 (MarkedSSet.sharp.obj T))

private def η : F ⟶ constant :=
  ComposableArrows.homMk₁ (MarkedSSet.sharp.map edge01) (𝟙 _) (by
    change MarkedSSet.sharp.map edge01 ≫ 𝟙 _ = MarkedSSet.sharp.map edge01 ≫ 𝟙 _
    rfl)

-- A nonidentity component of the natural transformation sends the same marked edge
-- to the original reversed face of the two-simplex.
example : e ≫ (MarkedSimplicialPresheafDiagram.component
    ((ordinaryOppositeMarkedPresheafFunctor (Fin 2)).map η) (op (0 : Fin 2))).hom =
      opEdgeMap edge01 := by
  change e ≫ (MarkedSimplicialPresheafDiagram.component
    (ordinaryOppositeMarkedPresheafMap η) (op (0 : Fin 2))).hom = _
  rw [ordinaryOppositeMarkedPresheafMap_component]
  change opEdgeMap (𝟙 I) ≫ SSet.opFunctor.map edge01 = _
  unfold opEdgeMap
  simp
