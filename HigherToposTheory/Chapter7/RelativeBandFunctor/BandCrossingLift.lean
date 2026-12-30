module

import HigherToposTheory.Chapter2.CartesianMorphisms
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandEdgeFactoring
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence

/-! # Coherent representatives of relative band morphisms

An isomorphism after a specified slice pullback gives an actual coherent band square.
-/

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private def bandEdgeOfCrossing
    {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
    {a b : RelativeBand hX} (e : Edge a.base b.base)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base) (SSet.yonedaEquiv.symm e.edge))
    (w : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a.sliceVertex)
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b.sliceVertex))
    (hw : IsIso (P.factorOverEdge (homMk w))) :
    {s : Edge a.arrowVertex b.arrowVertex //
      (s.map (discreteArrowCartIncl X)).edge = (w.map (ArrowsOver.toArrow e)).edge} := by
  let R := ArrowsOver.toArrow e
  let F := ArrowsOver.ofSource e
  let eArr : Edge ((discreteArrowCartIncl X).app (op ⦋0⦌) a.arrowVertex)
      ((discreteArrowCartIncl X).app (op ⦋0⦌) b.arrowVertex) :=
    (w.map R).ofEq
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_toArrow e) (op ⦋0⦌))
        a.sliceVertex)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow e) (op ⦋0⦌))
        b.sliceVertex)
  have heCart : IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm eArr.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    change IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm (w.map R).edge)
    have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    apply (cartesianMorphisms_homMk_iff (p := arrowEndpoint X 1) (w.map R)).1
    rw [← homotopyCategoryMap_homMk, ← P.factorOverEdge_spec (homMk w),
      homotopyCategoryMap_comp, homotopyCategoryMap_homMk]
    have hP : cartesianMorphisms (arrowEndpoint X 1) (homMk ((P.overEdge b.sliceVertex).map R)) := by
      apply (cartesianMorphisms_homMk_iff (p := arrowEndpoint X 1) ((P.overEdge b.sliceVertex).map R)).2
      dsimp only [R]
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, P.yonedaEquiv_symm_overEdge,
        Category.assoc, SlicePullback.overMap, pullback.lift_fst]
      exact P.isCartesianEdge_square b.sliceVertex
    apply (cartesianMorphisms_comp_iff hP).2
    have : IsIso (homotopyCategoryMap F (P.factorOverEdge (homMk w))) :=
      (SSet.mapHomotopyCategory F).map_isIso _
    have : IsIso (homotopyCategoryMap R (homotopyCategoryMap F (P.factorOverEdge (homMk w)))) :=
      (SSet.mapHomotopyCategory R).map_isIso _
    exact cartesianMorphisms_of_isIso _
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
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> assumption
    have hmono : (fa 0).val ≤ (fa 1).val := fa.monotone (show (0 : Fin 2) ≤ 1 by decide)
    match h0 : fa 0, h1 : fa 1 with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      rw [hconst_of 0 h0 h1, SSet.const_comp, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
      exact isPCartesianEdge_const (arrowEndpoint X 1) _
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hid : a1 = 𝟙 Δ[1] := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k
        · exact h0
        · exact h1
      rw [hid, Category.id_comp]
      have heq : SSet.yonedaEquiv.symm (⟨eArr.edge, hMemFull⟩ :
          (truncatedArrowFullSubcategory X 2 : SSet.{u + 1}) _⦋1⦌) ≫
          (truncatedArrowFullSubcategory X 2).ι = SSet.yonedaEquiv.symm eArr.edge := by
        rw [SSet.yonedaEquiv_symm_comp]; rfl
      rwa [heq]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      rw [hconst_of 1 h0 h1, SSet.const_comp, ← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
      exact isPCartesianEdge_const (arrowEndpoint X 1) _
    | ⟨1, _⟩, ⟨0, _⟩ =>
      rw [h0, h1] at hmono; exact False.elim (Nat.not_succ_le_zero 0 hmono)
  exact ⟨Edge.mk ⟨⟨eArr.edge, hMemFull⟩, hMemCart⟩
    (Subtype.ext (Subtype.ext eArr.src_eq))
    (Subtype.ext (Subtype.ext eArr.tgt_eq)), rfl⟩

private theorem bandEdge_target_eq_of_crossing
    {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
    {a b : RelativeBand hX} (e : Edge a.base b.base)
    (s : Edge a.arrowVertex b.arrowVertex)
    (w : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a.sliceVertex)
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b.sliceVertex))
    (hs : (s.map (discreteArrowCartIncl X)).edge = (w.map (ArrowsOver.toArrow e)).edge) :
    ((s.map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex) = e := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (s.map (discreteArrowCartTarget X)).edge = _
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, discreteArrowCartTarget_eq, ← Category.assoc]
  rw [SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, hs, Edge.map_edge,
    ← SSet.yonedaEquiv_symm_comp, Category.assoc, pullback.condition,
    ← Category.assoc, crossingEdge_toInterval e w, Category.id_comp]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_bandEdge_of_sliceIso
    {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
    {a b : RelativeBand hX} (e : Edge a.base b.base)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base) (SSet.yonedaEquiv.symm e.edge))
    (φ : HomotopyCategory.mk a.sliceVertex ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) b.sliceVertex)) (hφ : IsIso φ) :
    ∃ (s : Edge a.arrowVertex b.arrowVertex) (he : ((s.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex) = e),
      HEq (sliceMapOfEdge s (he.symm ▸ P)) φ := by
  let F := ArrowsOver.ofSource e
  let ψ := homotopyCategoryMap F φ ≫ homMk (P.overEdge b.sliceVertex)
  obtain ⟨w, hw⟩ := exists_edge_of_homMk_target ψ
  have hFactor : P.factorOverEdge (homMk w) = φ := (P.eq_factorOverEdge _ hw.symm).symm
  obtain ⟨s, hs⟩ := bandEdgeOfCrossing e P w (hFactor.symm ▸ hφ)
  let he := bandEdge_target_eq_of_crossing e s w hs
  exact ⟨s, he, (heq_sliceMapOfEdge_of_crossingEdge s e he P w hs.symm).trans (heq_of_eq hFactor)⟩

end

end HigherToposTheory.RelativeBandFunctor
