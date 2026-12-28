module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismConstantSides
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismTetrahedronWhiskerEvaluation
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

/-! Evaluate the common prism mapping complex at the chosen point and
keep the resulting path squares in the original Kan complex. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}
private abbrev D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}

private def KanPathSquare.down {Y : SSet.{u}} (P : KanPathSquare (L.obj Y)) : KanPathSquare Y where
  a := P.a.down
  b := P.b.down
  c := P.c.down
  d := P.d.down
  f := edgeULiftDown P.f
  g := edgeULiftDown P.g
  h := edgeULiftDown P.h
  k := edgeULiftDown P.k
  comm := by
    have h := congrArg (homotopyCategoryULiftDown Y).map P.comm
    simpa only [Functor.map_comp, homotopyCategoryULiftDown_map] using h

private abbrev nativePrismEndpointEvaluation
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D)
    (p : (nativeTetVertex (prismTetraBoundary H 2) 0).obj _⦋0⦌) :
    endpointHom (prismTetraBoundary H 2) ⟶ L.obj (nativeTetVertex (prismTetraBoundary H 2) 3).obj :=
  L.map (evalAtVertex p (nativeTetVertex (prismTetraBoundary H 2) 3).obj)

private theorem prismNativeHom_kan (x y : D) : (x ⟶[SSet.{u + 1}] y).KanComplex :=
  (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x y)

private abbrev nativeEvaluatedPrismSquare
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D) (k : Fin 3)
    (p : (nativeTetVertex (prismTetraBoundary H 2) 0).obj _⦋0⦌) :
    KanPathSquare (nativeTetVertex (prismTetraBoundary H 2) 3).obj :=
  (evaluatedPrismSquare H k prismNativeHom_kan (nativePrismEndpointEvaluation H p)).down

private theorem nativeEvaluatedPrismSquare_sides
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D) (k : Fin 3)
    (p : (nativeTetVertex (prismTetraBoundary H 2) 0).obj _⦋0⦌) :
    let P := nativeEvaluatedPrismSquare H k p
    let E := nativePrismEndpointEvaluation H p
    P.f.edge = (SSet.yonedaEquiv (prismEndpointSide H k 1 0 ≫ E)).down ∧
    P.g.edge = (SSet.yonedaEquiv (prismEndpointSide H k 0 1 ≫ E)).down ∧
    P.h.edge = (SSet.yonedaEquiv (prismEndpointSide H k 0 0 ≫ E)).down ∧
    P.k.edge = (SSet.yonedaEquiv (prismEndpointSide H k 1 1 ≫ E)).down := by
  obtain ⟨hf, hg, hh, hk⟩ := evaluatedPrismSquare_sides H k prismNativeHom_kan
    (nativePrismEndpointEvaluation H p)
  exact ⟨congrArg ULift.down hf, congrArg ULift.down hg, congrArg ULift.down hh, congrArg ULift.down hk⟩

private theorem nativeEvaluatedPrismSquare_shared
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D)
    (p : (nativeTetVertex (prismTetraBoundary H 2) 0).obj _⦋0⦌) :
    (nativeEvaluatedPrismSquare H 2 p).f.edge = (nativeEvaluatedPrismSquare H 1 p).f.edge ∧
    (nativeEvaluatedPrismSquare H 1 p).h.edge = (nativeEvaluatedPrismSquare H 0 p).h.edge := by
  obtain ⟨h₂, h₁⟩ := evaluatedPrismSquare_shared H prismNativeHom_kan (nativePrismEndpointEvaluation H p)
  exact ⟨congrArg ULift.down h₂, congrArg ULift.down h₁⟩

private theorem nativeEvaluatedPrismSide_eq_id
    (H : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ simplicialNerveFunctor.obj D) (k : Fin 3)
    (p : (nativeTetVertex (prismTetraBoundary H 2) 0).obj _⦋0⦌) (i j : Fin 2)
    (h : ∃ v, prismEndpointSide H k i j = SSet.const v)
    {x y : (nativeTetVertex (prismTetraBoundary H 2) 3).obj _⦋0⦌} (e : Edge x y)
    (he : e.edge = (SSet.yonedaEquiv (prismEndpointSide H k i j ≫
      nativePrismEndpointEvaluation H p)).down) :
    e.edge = (Edge.id x).edge := by
  apply edge_eq_id_of_constant_interval
  obtain ⟨v, hv⟩ := h
  let E := nativePrismEndpointEvaluation H p
  have hf : e.edge = (Edge.id (E.app (op ⦋0⦌) v).down).edge := by
    rw [he, hv, SSet.const_comp, yonedaEquiv_const_path]
    rfl
  refine ⟨(E.app (op ⦋0⦌) v).down, ?_⟩
  rw [hf, ← yonedaEquiv_const_path, Equiv.symm_apply_apply]

end

end HigherToposTheory.HoyoisEquivalenceRecognition
