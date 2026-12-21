import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransport
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
The unique moving edge in Δ[1] distinguishes saturation with that edge
as the generator from saturation with no generators.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.StronglySaturatedLocalEquivalences

noncomputable section

private abbrev C := (Δ[1] : SSet.{1})
private local instance : C.Quasicategory := quasicategory_stdSimplex 1

private abbrev step : (Δ[1] : SSet.{1}) ⟶ C := 𝟙 C

private theorem hasColimits (K : SSet.{1}) (_ : FunctorToTypes.Small.{0} K) (p : K ⟶ C) :
    ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q := by
  let e := stdSimplex.isoNerve.{1} 1
  have hc := (hasSmallColimits_nerve_iff (U := ULift.{1} (Fin 2))).2 (fun s ↦ by
    by_cases hs : ULift.up (1 : Fin 2) ∈ s
    · exact ⟨ULift.up 1, fun _ _ ↦ Fin.le_last _, fun _ h ↦ h hs⟩
    · refine ⟨ULift.up 0, fun x hx ↦ ?_, fun _ _ ↦ Fin.zero_le _⟩
      have he : x.down = 0 := by
        revert hx
        obtain ⟨i⟩ := x
        fin_cases i
        · exact fun _ ↦ rfl
        · exact fun hm ↦ (hs hm).elim
      exact he.le)
  obtain ⟨q, hq, hColim⟩ := hc K (p ≫ e.hom)
  refine ⟨q ≫ e.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) q).2 hColim⟩
  change simplicialJoinInl K Δ[0] ≫ q ≫ e.inv = p
  rw [← Category.assoc, hq, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem step_not_equivalence : ¬ IsEquivalenceEdge step := by
  intro h
  let a := SSet.Edge.mk' (SSet.yonedaEquiv step)
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct a).1 h
  have hs : C.δ 1 (SSet.yonedaEquiv step) = stdSimplex.obj₀Equiv.symm 0 := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, Category.comp_id,
      SSet.yonedaEquiv_const]
  have ht : C.δ 0 (SSet.yonedaEquiv step) = stdSimplex.obj₀Equiv.symm 1 := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, Category.comp_id,
      SSet.yonedaEquiv_const]
  have h₀ : i.inv.edge.down.toOrderHom 0 = (1 : Fin 2) :=
    (congrArg stdSimplex.obj₀Equiv (i.inv.src_eq.trans ht)).trans (Equiv.apply_symm_apply _ _)
  have h₁ : i.inv.edge.down.toOrderHom 1 = (0 : Fin 2) :=
    (congrArg stdSimplex.obj₀Equiv (i.inv.tgt_eq.trans hs)).trans (Equiv.apply_symm_apply _ _)
  have hOrder := i.inv.edge.down.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h₀, h₁] at hOrder
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hOrder

theorem moving_arrow_distinguishes_generators :
    IsLocalEquivalence {step} step ∧ ¬ IsLocalEquivalence ∅ step := by
  refine ⟨fun z h ↦ h step rfl, fun h ↦ ?_⟩
  exact step_not_equivalence (isEquivalenceEdge_of_isLocalEquivalence_empty h)

theorem moving_arrow_saturation :
    IsStronglySaturated.{1, 0} (Set.ofPred (IsLocalEquivalence {step})) :=
  isStronglySaturated_isLocalEquivalence hasColimits {step}

private abbrev vertex (i : Fin 2) : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private abbrev sliceProjection (z : C _⦋0⦌) :=
  leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)

private theorem stepFiber_eq (z : C _⦋0⦌) (i : Fin 2) :
    pullback (sliceProjection z) (stdSimplex.δ i ≫ step) =
      LeanFormalizations.Quasicategories.rightMappingSpace (vertex i.rev) z := by
  fin_cases i
  · exact congrArg (fun a : (Δ[0] : SSet.{1}) ⟶ C ↦ pullback (sliceProjection z) a)
      ((Category.comp_id _).trans stdSimplex.δ_zero_eq_const)
  · exact congrArg (fun a : (Δ[0] : SSet.{1}) ⟶ C ↦ pullback (sliceProjection z) a)
      ((Category.comp_id _).trans stdSimplex.δ_one_eq_const)

/-- Precomposition by the moving edge into its target has two terminal fibers. -/
theorem nativePrecomposition_into_target : IsIso (nativePrecomposition (vertex 1) step) := by
  let p := sliceProjection (vertex 1)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const (X := Δ[0]) (vertex 1))
  obtain ⟨s, hs, -⟩ := exists_rightFibrationEdgeFiberTransportHomotopy p hp step
  rw [nativePrecomposition, reverseEdgeTransport_eq_of_terminalSection p hp step s hs]
  let h₀ := isTerminal_rightMappingSpace_stdSimplex.{1} (le_rfl : (1 : Fin 2) ≤ 1)
  let h₁ := isTerminal_rightMappingSpace_stdSimplex.{1} (by decide : (0 : Fin 2) ≤ 1)
  have h : IsIso (s ≫ edgeSectionEvaluation p step 1) :=
    isIso_of_isTerminal (h₀.ofIso (eqToIso (stepFiber_eq (vertex 1) 0).symm))
      (h₁.ofIso (eqToIso (stepFiber_eq (vertex 1) 1).symm)) _
  let A := rightVertexFiber p hp (stdSimplex.δ 0 ≫ step)
  let B := rightVertexFiber p hp (stdSimplex.δ 1 ≫ step)
  exact @isIso_kanHomotopyClass_of_isIso A B (s ≫ edgeSectionEvaluation p step 1) h

/-- Into the source, the same edge gives a map from an empty to an inhabited fiber. -/
theorem nativePrecomposition_into_source : ¬ IsIso (nativePrecomposition (vertex 0) step) := by
  let p := sliceProjection (vertex 0)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const (X := Δ[0]) (vertex 0))
  obtain ⟨s, hs, -⟩ := exists_rightFibrationEdgeFiberTransportHomotopy p hp step
  rw [nativePrecomposition, reverseEdgeTransport_eq_of_terminalSection p hp step s hs]
  intro h
  obtain ⟨g, -, -⟩ := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 h
  let a := (rightMappingSpaceVertexEquiv (vertex 0) (vertex 0)).symm (Edge.id (vertex 0))
  let b := ((eqToHom (stepFiber_eq (vertex 0) 1).symm ≫ g ≫
    eqToHom (stepFiber_eq (vertex 0) 0)).app (op ⦋0⦌)) a
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    ((nonempty_rightMappingSpace_stdSimplex_vertices_iff.{1} (1 : Fin 2) 0).1 ⟨b⟩)

/-- The represented test on the moving edge agrees with both actual mapping tests. -/
theorem representedEdge_into_target_and_source :
    IsEquivalenceEdge (representedEdge (vertex 1) step) ∧
      ¬ IsEquivalenceEdge (representedEdge (vertex 0) step) :=
  ⟨(isIso_nativePrecomposition_iff_representedEdge _ _).1 nativePrecomposition_into_target,
    fun h ↦ nativePrecomposition_into_source ((isIso_nativePrecomposition_iff_representedEdge _ _).2 h)⟩

end

end HigherToposTheory.Examples.StronglySaturatedLocalEquivalences
