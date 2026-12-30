module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
public import HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.RelativeBandFunctor
public import HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import HigherToposTheory.Chapter7.RelativeBandFunctor.CrossingEdges

/-! # Coherent representatives of pullback squares of gerbes -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A pullback square between the underlying arrows of two gerbes is an actual
edge of the unbanded-gerbe simplicial set. -/
public def unbandedGerbeEdgeOfCartesianSquare {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌}
    (eArr : Edge ((unbandedGerbesIncl X n).app (op ⦋0⦌) f) ((unbandedGerbesIncl X n).app (op ⦋0⦌) g))
    (heCart : IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm eArr.edge))) :
    {s : Edge f g // (s.map (unbandedGerbesIncl X n)).edge = eArr.edge} := by
  have hMemFull : eArr.edge ∈ (arrowClassFullSubcategory (relativeNGerbeArrows X n)).obj (op ⦋1⦌) := by
    change eArr.edge ∈ (fullSubcategory _ _).obj (op ⦋1⦌)
    rw [mem_fullSubcategory_obj]
    intro v
    have hv : v = SimplexCategory.δ (0 : Fin 2) ∨ v = SimplexCategory.δ (1 : Fin 2) := by
      by_cases h0 : v.toOrderHom 0 = 0
      · exact Or.inr (SimplexCategory.Hom.ext_zero_left _ _ h0)
      · exact Or.inl (SimplexCategory.Hom.ext_zero_left _ _ (Fin.eq_one_of_ne_zero _ h0))
    rcases hv with rfl | rfl
    · have htgt : ((ihom Δ[1]).obj X).map (SimplexCategory.δ (0 : Fin 2)).op eArr.edge =
          (unbandedGerbesIncl X n).app (op ⦋0⦌) g := eArr.tgt_eq
      rw [htgt]
      exact (mem_fullSubcategory_obj_zero _ _).1 g.val.property
    · have hsrc : ((ihom Δ[1]).obj X).map (SimplexCategory.δ (1 : Fin 2)).op eArr.edge =
          (unbandedGerbesIncl X n).app (op ⦋0⦌) f := eArr.src_eq
      rw [hsrc]
      exact (mem_fullSubcategory_obj_zero _ _).1 f.val.property
  have hMemCart : (⟨eArr.edge, hMemFull⟩ : (arrowClassFullSubcategory (relativeNGerbeArrows X n) : SSet.{u + 1}) _⦋1⦌) ∈
      (unbandedGerbes X n).obj (op ⦋1⦌) := by
    rw [mem_unbandedGerbes_iff hX n]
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
          (arrowClassFullSubcategory (relativeNGerbeArrows X n) : SSet.{u + 1}) _⦋1⦌) ≫
          (arrowClassFullSubcategory (relativeNGerbeArrows X n)).ι = SSet.yonedaEquiv.symm eArr.edge := by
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

/-- The slice vertex of a gerbe projects to its underlying arrow. -/
public theorem overcategoryArrow_unbandedGerbeSliceVertex {X : SSet.{u + 1}} [X.Quasicategory]
    {n : ℕ} (f : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌) :
    (overcategoryArrow (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) f))).app (op ⦋0⦌)
      (unbandedGerbeSliceVertex f) = (unbandedGerbesIncl X n).app (op ⦋0⦌) f := by
  apply (arrowVertexEquiv X).injective
  apply SSet.yonedaEquiv.injective
  change (arrowVertexEdge ((overcategoryArrow _).app (op ⦋0⦌) (unbandedGerbeSliceVertex f))).edge =
    (arrowVertexEdge ((unbandedGerbesIncl X n).app (op ⦋0⦌) f)).edge
  rw [arrowVertexEdge_overcategoryArrow, unbandedGerbeSliceVertex]
  exact overVertexEdgeStruct_overcategoryVertex
    (arrowVertexEdge ((unbandedGerbesIncl X n).app (op ⦋0⦌) f))

private theorem gerbeEdgeToArrowsOver_map_toArrow {X : SSet.{u + 1}} [X.Quasicategory]
    {n : ℕ} {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    ((gerbeEdgeToArrowsOver s).map (ArrowsOver.toArrow (s.map (unbandedGerbesTarget X n)))).edge =
      (s.map (unbandedGerbesIncl X n)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ _ = _
  rw [Equiv.symm_apply_apply, pullback.lift_fst, Edge.map_edge, SSet.yonedaEquiv_symm_comp]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A slice isomorphism determines an actual gerbe edge with the prescribed
base edge and with that isomorphism as its slice factor. -/
public theorem exists_gerbeEdge_of_sliceIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ}
    {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌}
    (e : Edge ((unbandedGerbesTarget X n).app (op ⦋0⦌) f)
      ((unbandedGerbesTarget X n).app (op ⦋0⦌) g))
    (P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm e.edge))
    (φ : HomotopyCategory.mk (unbandedGerbeSliceVertex f) ⟶
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (unbandedGerbeSliceVertex g)))
    (hφ : IsIso φ) :
    ∃ (s : Edge f g) (he : s.map (unbandedGerbesTarget X n) = e),
      HEq (gerbeEdgeSliceMap s (he.symm ▸ P)) φ := by
  let u := unbandedGerbeSliceVertex f
  let v := unbandedGerbeSliceVertex g
  let F := ArrowsOver.ofSource e
  let R := ArrowsOver.toArrow e
  let ψ := homotopyCategoryMap F φ ≫ homMk (P.overEdge v)
  obtain ⟨w, hw⟩ := exists_edge_of_homMk_target ψ
  let eArr := (w.map R).ofEq
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_toArrow e) (op ⦋0⦌)) u).trans
      (overcategoryArrow_unbandedGerbeSliceVertex f))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_toArrow e) (op ⦋0⦌)) v).trans
      (overcategoryArrow_unbandedGerbeSliceVertex g))
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have hCart : IsLimitDiagram (arrowCoherentSquare (SSet.yonedaEquiv.symm eArr.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    change IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm (w.map R).edge)
    apply (cartesianMorphisms_homMk_iff (p := arrowEndpoint X 1) (w.map R)).1
    rw [← homotopyCategoryMap_homMk, hw, homotopyCategoryMap_comp, homotopyCategoryMap_homMk]
    have hP : cartesianMorphisms (arrowEndpoint X 1) (homMk ((P.overEdge v).map R)) := by
      apply (cartesianMorphisms_homMk_iff (p := arrowEndpoint X 1) ((P.overEdge v).map R)).2
      dsimp only [R]
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, P.yonedaEquiv_symm_overEdge,
        Category.assoc, SlicePullback.overMap, pullback.lift_fst]
      exact P.isCartesianEdge_square v
    apply (cartesianMorphisms_comp_iff hP).2
    have : IsIso φ := hφ
    have : IsIso (homotopyCategoryMap F φ) := (SSet.mapHomotopyCategory F).map_isIso _
    have : IsIso (homotopyCategoryMap R (homotopyCategoryMap F φ)) :=
      (SSet.mapHomotopyCategory R).map_isIso _
    exact cartesianMorphisms_of_isIso _
  obtain ⟨s, hs⟩ := unbandedGerbeEdgeOfCartesianSquare hX eArr hCart
  have hSquare : (s.map (unbandedGerbesIncl X n)).edge = (w.map R).edge := hs
  have he : s.map (unbandedGerbesTarget X n) = e := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    have h1 : SSet.yonedaEquiv.symm (s.map (unbandedGerbesTarget X n)).edge =
        SSet.yonedaEquiv.symm (s.map (unbandedGerbesIncl X n)).edge ≫ arrowEndpoint X 1 := by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm s.edge ≫
        (unbandedGerbesIncl X n ≫ arrowEndpoint X 1) = _
      rfl
    rw [h1, hSquare, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
    change SSet.yonedaEquiv.symm w.edge ≫
      (ArrowsOver.toArrow e ≫ arrowEndpoint X 1) = _
    rw [pullback.condition, ← Category.assoc, crossingEdge_toInterval e w, Category.id_comp]
  refine ⟨s, he, ?_⟩
  have hKey : ∀ (e' : Edge ((unbandedGerbesTarget X n).app (op ⦋0⦌) f)
        ((unbandedGerbesTarget X n).app (op ⦋0⦌) g)) (he' : e' = e)
      (z : Edge ((ArrowsOver.ofSource e').app (op ⦋0⦌) u)
        ((ArrowsOver.ofTarget e').app (op ⦋0⦌) v)),
      (z.map (ArrowsOver.toArrow e')).edge = (w.map R).edge →
      HEq ((he'.symm ▸ P : SlicePullback (SSet.const _) (SSet.const _)
        (SSet.yonedaEquiv.symm e'.edge)).factorOverEdge (homMk z)) φ := by
    intro e' he' z hz
    subst e'
    have hz' : z = w := crossingEdge_ext e hz
    apply heq_of_eq
    rw [hz']
    symm
    exact P.eq_factorOverEdge _ hw.symm
  exact hKey _ he (gerbeEdgeToArrowsOver s)
    ((gerbeEdgeToArrowsOver_map_toArrow s).trans hSquare)

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient homotopy class of a coherent gerbe square is its slice factor
followed by the specified cartesian lift of the base edge. -/
public theorem homMk_unbandedGerbeSquare_eq_sliceFactor_comp_cartesian
    {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f g) :
    let e := s.map (unbandedGerbesTarget X n)
    ∀ (P : SlicePullback (SSet.const _) (SSet.const _) (SSet.yonedaEquiv.symm e.edge)),
      homMk (s.map (unbandedGerbesIncl X n)) =
        eqToHom (congrArg HomotopyCategory.mk (overcategoryArrow_unbandedGerbeSliceVertex f).symm) ≫
          homotopyCategoryMap (overcategoryArrow (SSet.const ((unbandedGerbesTarget X n).app (op ⦋0⦌) f)))
            (gerbeEdgeSliceMap s P) ≫
          ArrowsOver.arrowMap e (homMk (P.overEdge (unbandedGerbeSliceVertex g))) ≫
          eqToHom (congrArg HomotopyCategory.mk (overcategoryArrow_unbandedGerbeSliceVertex g)) := by
  intro e P
  let u := unbandedGerbeSliceVertex f
  let v := unbandedGerbeSliceVertex g
  let w := gerbeEdgeToArrowsOver s
  let h₀ := overcategoryArrow_unbandedGerbeSliceVertex f
  let h₁ := overcategoryArrow_unbandedGerbeSliceVertex g
  have hEdge : s.map (unbandedGerbesIncl X n) = (w.map (ArrowsOver.toArrow e)).ofEq
      ((ArrowsOver.ofSource_toArrow_app e u).trans h₀)
      ((ArrowsOver.ofTarget_toArrow_app e v).trans h₁) :=
    Edge.ext (gerbeEdgeToArrowsOver_map_toArrow s).symm
  calc
    _ = eqToHom (congrArg HomotopyCategory.mk h₀.symm) ≫
        ArrowsOver.arrowMap e (homMk w) ≫ eqToHom (congrArg HomotopyCategory.mk h₁) := by
      rw [hEdge, homMk_ofEq_aux, ← homotopyCategoryMap_homMk]
      dsimp only [ArrowsOver.arrowMap]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    _ = _ := by
      have hfactor : homotopyCategoryMap (ArrowsOver.ofSource e) (gerbeEdgeSliceMap s P) ≫
          homMk (P.overEdge v) = homMk w := P.factorOverEdge_spec (homMk w)
      rw [← hfactor, ArrowsOver.arrowMap_comp_ofSource, Category.assoc]

end

end HigherToposTheory.RelativeBandFunctor
