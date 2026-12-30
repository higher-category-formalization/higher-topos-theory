module

import HigherToposTheory.Chapter7.ProductBoundaryErratum

/-!
Concrete witnesses and negative controls for **Hub `#3732`** (HTT Lemmas 7.3.3.4–7.3.3.5,
`HigherToposTheory.Chapter7.ProductBoundaryErratum`):

1. **Positive moving instance of `@Yonoha`'s 3-step repair (`#3732#issuecomment-8045217902`):**
   On `C = D = finSetNerve.{0}` (small quasicategory admitting all finite limits) at the
   non-boundary vertex `(2, 2) ∉ K`, the literal comma `T = K_{(2, 2)/}` is proved **not** to be a
   quasicategory (`not_quasicategory_boundaryComma_finSetNerve_two_two`), so HTT Theorem 4.1.3.1
   cannot be applied to `T`. Yet `isCofinal_opFunctor_map_cospanToBoundaryComma` proves that
   `wᵒᵖ : (Λ[2, 2])ᵒᵖ ⟶ Tᵒᵖ` is cofinal via pushout gluing.
2. **Non-monic collapse control (`@Yonoha`, `#3732#issuecomment-8045217902`):**
   On `C = D = Δ[0]`, the cospan map `w : Λ[2, 2] ⟶ T` collapses both arms and is proved
   `¬ Mono w`, yet `isCofinal_opFunctor_map_cospanToBoundaryComma` still applies unconditionally.
3. **Non-fullness and non-initiality witnesses on `finSetNerve.{0}` (`@ochachacha`, `#3732`;
   `@Yonoha`, `#3732#issuecomment-7974588259`):**
   Two distinct mixed edges `finSetMixedEdgeZero ≠ finSetMixedEdgeOne : (1, 2) ⟶ (2, 1)` have
   both endpoints in `K = productFinalBoundary finSetNerve finSetNerve` yet neither lies in `K`;
   `K` is neither a full subcategory of `finSetNerve ⊗ finSetNerve` nor a quasicategory; and at
   `(1, 2) ∈ K`, `id_{(1, 2)}` is not initial in `K_{(1, 2)/}`.
4. **Negative contrast on `Δ[1]` (`@Yonoha`, `#3732#issuecomment-7974588259`):**
   On the poset nerve `Δ[1]` (whose top `1` has no non-identity outgoing morphisms), the simplicial
   union `K = productFinalBoundary Δ[1] Δ[1]` *is* literally equal to the full subcategory of
   `Δ[1] ⊗ Δ[1]` on vertices with at least one coordinate equal to `1`. Thus a poset with top
   cannot exhibit the non-fullness phenomenon of `#3732`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.ProductBoundaryErratum
open LeanFormalizations.Quasicategories (IsFinal IsInitial IsLeftCofinal)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.ProductBoundaryErratum

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Positive moving instance on `finSetNerve`: `wᵒᵖ` is cofinal even though `T` is not a quasicategory -/

private theorem finSetEdgeBangTwo_target_isFinal :
    IsFinal finSetNerve.{0}
      (finSetEdgeBangTwo.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have h : finSetEdgeBangTwo.{0}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = finSetVertex 1 := by
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ finSetEdgeBangTwo.{0} =
        SSet.yonedaEquiv.symm (finSetEdgeBangTwo.{0}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      congr 1; apply stdSimplex.obj₀Equiv.injective; rfl
    have h1 := congrArg SSet.yonedaEquiv h0
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (by apply ComposableArrows.ext₀; rfl)
  rw [h]
  exact isFinal_finSetNerve_one

/-- On `finSetNerve ⊗ finSetNerve` (which admits all finite limits) at `(2, 2) ∉ K`, the comma `T`
is not a quasicategory, yet `@Yonoha`'s 3-step repair proves `wᵒᵖ : (Λ[2, 2])ᵒᵖ ⟶ Tᵒᵖ` is cofinal
and recovers the pointwise pullback/product criterion for any functor `F : finSetNerve ⊗ finSetNerve ⟶ E`. -/
example (E : SSet.{0}) [E.Quasicategory] (F : finSetNerve.{0} ⊗ finSetNerve.{0} ⟶ E)
    (hFinE : IsFinal E (((finSetEdgeBangTwo.{0} ⊗ₘ finSetEdgeBangTwo.{0}) ≫ F).app (op ⦋0⦌)
      (squareShapeVertex 1 1))) :
    AdmitsFiniteColimits finSetNerve.{0}.op ∧
    ¬ (PointwiseKanExtension.relativeCoLink
        (productFinalBoundary finSetNerve.{0} finSetNerve.{0}).ι
        (SSet.yonedaEquiv.symm ((finSetVertex 2, finSetVertex 2) :
          (finSetNerve.{0} ⊗ finSetNerve.{0}) _⦋0⦌))).Quasicategory ∧
    IsCofinal (opFunctor.map
      (cospanToBoundaryComma finSetEdgeBangTwo.{0} finSetEdgeBangTwo.{0}
        finSetEdgeBangTwo_target_isFinal finSetEdgeBangTwo_target_isFinal)) ∧
    (IsLimitDiagram (productSpanOfSquare ((finSetEdgeBangTwo.{0} ⊗ₘ finSetEdgeBangTwo.{0}) ≫ F)) ↔
      IsLimitDiagram (PointwiseKanExtension.coLinkEvaluation
        (productFinalBoundary finSetNerve.{0} finSetNerve.{0}).ι
        (SSet.yonedaEquiv.symm
          ((finSetEdgeBangTwo.{0} ⊗ₘ finSetEdgeBangTwo.{0}).app (op ⦋0⦌) (squareShapeVertex 0 0))) ≫ F)) :=
  ⟨admitsFiniteColimits_op_finSetNerve,
    not_quasicategory_boundaryComma_finSetNerve_two_two,
    isCofinal_opFunctor_map_cospanToBoundaryComma _ _ _ _,
    isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryComma F
      finSetEdgeBangTwo.{0} finSetEdgeBangTwo.{0}
      finSetEdgeBangTwo_target_isFinal finSetEdgeBangTwo_target_isFinal hFinE⟩

/-! ### 2. Non-monic collapse control on `C = D = Δ[0]` -/

private theorem isFinal_deltaZero (v : (Δ[0] : SSet.{0}) _⦋0⦌) : IsFinal (Δ[0] : SSet.{0}) v := by
  intro n f _
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- `@Yonoha`'s control (`#3732#issuecomment-8045217902`): for `C = D = Δ[0]`, the cospan map
`w : Λ[2, 2] ⟶ T` is **not** a monomorphism (it collapses vertices `0` and `1` of `Λ[2, 2]` to
the unique vertex of `T`), yet `wᵒᵖ` is still cofinal by pushout gluing. -/
example :
    let u : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
    let w := cospanToBoundaryComma u u (isFinal_deltaZero _) (isFinal_deltaZero _)
    ¬ Mono w ∧ IsCofinal (opFunctor.map w) := by
  intro u w
  refine ⟨?_, isCofinal_opFunctor_map_cospanToBoundaryComma u u _ _⟩
  intro hMono
  let v0 : (Δ[0] : SSet.{0}) ⟶ (horn 2 (2 : Fin 3) : SSet.{0}) :=
    stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂
  let v1 : (Δ[0] : SSet.{0}) ⟶ (horn 2 (2 : Fin 3) : SSet.{0}) :=
    stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂
  have hSub : Subsingleton ((Δ[0] : SSet.{0}) ⟶
      PointwiseKanExtension.relativeCoLink (productFinalBoundary (Δ[0] : SSet.{0}) Δ[0]).ι
        (SSet.yonedaEquiv.symm ((u ⊗ₘ u).app (op ⦋0⦌) (squareShapeVertex 0 0)))) := by
    refine ⟨fun a b ↦ ?_⟩
    apply pullback.hom_ext
    · apply (simplicialUndercategoryHomEquiv _ _).injective
      apply Subtype.ext
      apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply (cancel_mono (productFinalBoundary (Δ[0] : SSet.{0}) Δ[0]).ι).1
      apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have heq : v0 = v1 := (cancel_mono w).1 (Subsingleton.elim (v0 ≫ w) (v1 ≫ w))
  have h01 := congrArg (fun m : (Δ[0] : SSet.{0}) ⟶ (horn 2 (2 : Fin 3) : SSet.{0}) ↦
    stdSimplex.asOrderHom (SSet.yonedaEquiv (m ≫ (horn 2 (2 : Fin 3)).ι)) 0) heq
  change (0 : Fin 3) = 1 at h01
  exact absurd h01 (by decide)

/-! ### 3. Non-fullness, distinct mixed edges, non-quasicategory, and non-initiality on `finSetNerve` -/

/-- Direct invocation of the concrete `FinSetSkel` erratum witnesses matching `#3732`, including
non-initiality of the literal identity vertex `boundaryCommaIdVertex` at `(1, 2) ∈ K` (whose
ambient projection in `(finSetNerve ⊗ finSetNerve)_{(1, 2)/}` is `simplicialUndercategoryIdVertex`). -/
example :
    finSetMixedEdgeZero.{0} ≠ finSetMixedEdgeOne.{0} ∧
    SSet.yonedaEquiv finSetMixedEdgeZero.{0} ∉
      (productFinalBoundary finSetNerve.{0} finSetNerve.{0}).obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv finSetMixedEdgeOne.{0} ∉
      (productFinalBoundary finSetNerve.{0} finSetNerve.{0}).obj (op ⦋1⦌) ∧
    (∀ P : ObjectProperty (finSetNerve.{0} ⊗ finSetNerve.{0}).HomotopyCategory,
      productFinalBoundary finSetNerve.{0} finSetNerve.{0} ≠
        fullSubcategory (finSetNerve.{0} ⊗ finSetNerve.{0}) P) ∧
    ¬ (productFinalBoundary finSetNerve.{0} finSetNerve.{0} : SSet.{0}).Quasicategory ∧
    ¬ IsInitial
      (PointwiseKanExtension.relativeCoLink
        (productFinalBoundary finSetNerve.{0} finSetNerve.{0}).ι
        (SSet.yonedaEquiv.symm ((finSetVertex 1, finSetVertex 2) :
          (finSetNerve.{0} ⊗ finSetNerve.{0}) _⦋0⦌)))
      (boundaryCommaIdVertex finSetVertex_one_two_mem_productFinalBoundary) ∧
    (pullback.fst
        (simplicialUndercategoryProjection
          (SSet.yonedaEquiv.symm ((finSetVertex 1, finSetVertex 2) :
            (finSetNerve.{0} ⊗ finSetNerve.{0}) _⦋0⦌)))
        (productFinalBoundary finSetNerve.{0} finSetNerve.{0}).ι).app (op ⦋0⦌)
      (boundaryCommaIdVertex finSetVertex_one_two_mem_productFinalBoundary) =
      eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const (X := finSetNerve.{0} ⊗ finSetNerve.{0})
          ((finSetVertex 1, finSetVertex 2) :
            (finSetNerve.{0} ⊗ finSetNerve.{0}) _⦋0⦌)).symm)
        (simplicialUndercategoryIdVertex
          (D := finSetNerve.{0} ⊗ finSetNerve.{0})
          ((finSetVertex 1, finSetVertex 2) :
            (finSetNerve.{0} ⊗ finSetNerve.{0}) _⦋0⦌)) :=
  ⟨finSetMixedEdgeZero_ne_finSetMixedEdgeOne,
    finSetMixedEdges_endpoints_mem_and_not_mem_productFinalBoundary.2.1,
    finSetMixedEdges_endpoints_mem_and_not_mem_productFinalBoundary.2.2,
    productFinalBoundary_finSetNerve_ne_fullSubcategory,
    not_quasicategory_productFinalBoundary_finSetNerve,
    not_isInitial_idVertex_boundaryComma_finSetNerve_one_two,
    boundaryCommaIdVertex_fst finSetVertex_one_two_mem_productFinalBoundary⟩

/-! ### 4. Negative contrast: on the poset nerve `Δ[1]`, `productFinalBoundary Δ[1] Δ[1]` IS full -/

private theorem isFinal_deltaOne_iff (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    IsFinal (Δ[1] : SSet.{0}) v ↔ stdSimplex.obj₀Equiv v = 1 := by
  constructor
  · intro hfin
    by_contra hne
    have h0 : stdSimplex.obj₀Equiv v = 0 := by
      rcases h : stdSimplex.obj₀Equiv v with ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => exact False.elim (hne h)
      | n + 2, hlt => exact absurd hlt (by omega)
    let f : (SSet.boundary 1 : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) :=
      { app := fun d ↦ TypeCat.ofHom fun s ↦
          if stdSimplex.asOrderHom s.1 0 = 0 then
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app d s.1
          else
            (SSet.const v : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app d s.1
        naturality := fun d₁ d₂ g ↦ by
          ext ⟨s, hs⟩
          have hconst : ∀ i j : Fin (d₁.unop.len + 1),
              stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s j := by
            intro i j
            obtain ⟨a, ha⟩ := (SSet.mem_boundary_iff_notMem_range s).1 hs
            by_contra hneq
            apply ha
            generalize hsi : stdSimplex.asOrderHom s i = vi at hneq ⊢
            generalize hsj : stdSimplex.asOrderHom s j = vj at hneq ⊢
            fin_cases a <;> fin_cases vi <;> fin_cases vj
            · exact ⟨i, hsi⟩
            · exact ⟨i, hsi⟩
            · exact ⟨j, hsj⟩
            · exact False.elim (hneq rfl)
            · exact False.elim (hneq rfl)
            · exact ⟨j, hsj⟩
            · exact ⟨i, hsi⟩
            · exact ⟨i, hsi⟩
          have hmap : stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map g s) 0 =
              stdSimplex.asOrderHom s 0 := hconst (g.unop.toOrderHom 0) 0
          change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map g s) 0 = 0 then _ else _) =
            (Δ[1] : SSet.{0}).map g (if stdSimplex.asOrderHom s 0 = 0 then _ else _)
          rw [hmap]
          split_ifs
          · exact ConcreteCategory.congr_hom ((SSet.const _ : (Δ[1] : SSet.{0}) ⟶ Δ[1]).naturality g) s
          · exact ConcreteCategory.congr_hom ((SSet.const _ : (Δ[1] : SSet.{0}) ⟶ Δ[1]).naturality g) s }
    have hf1 : f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex 0) = v := by
      change (if stdSimplex.asOrderHom
          (LeanFormalizations.Quasicategories.boundaryLastVertex.{0} 0).1 0 = 0 then
          (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.boundaryLastVertex.{0} 0).1
        else
          (SSet.const v : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.boundaryLastVertex.{0} 0).1) = v
      have hne0 : stdSimplex.asOrderHom
          (LeanFormalizations.Quasicategories.boundaryLastVertex.{0} 0).1 0 ≠ 0 := by decide
      simp only [hne0, ↓reduceIte]
      exact (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ ↦ (Δ[1] : SSet.{0}).map k.op v)
        (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (by rw [op_id, (Δ[1] : SSet.{0}).map_id]; rfl)
    obtain ⟨g, hg⟩ := hfin 0 f hf1
    have hmono := (stdSimplex.asOrderHom (SSet.yonedaEquiv g)).monotone (show (0 : Fin 2) ≤ 1 by decide)
    have hg0 : stdSimplex.asOrderHom (SSet.yonedaEquiv g) 0 = 1 := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌))
        (LeanFormalizations.Quasicategories.boundaryFirstVertex 0)
      change g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryFirstVertex 0) at h1
      have h2 : f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryFirstVertex 0) =
          stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        change (if stdSimplex.asOrderHom
            (LeanFormalizations.Quasicategories.boundaryFirstVertex.{0} 0).1 0 = 0 then
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (LeanFormalizations.Quasicategories.boundaryFirstVertex.{0} 0).1
          else
            (SSet.const v : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌)
              (LeanFormalizations.Quasicategories.boundaryFirstVertex.{0} 0).1) =
          stdSimplex.obj₀Equiv.symm (1 : Fin 2)
        have h0' : stdSimplex.asOrderHom
            (LeanFormalizations.Quasicategories.boundaryFirstVertex.{0} 0).1 0 = 0 := by decide
        simp only [h0', ↓reduceIte]
        exact (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ ↦ (Δ[1] : SSet.{0}).map k.op (stdSimplex.obj₀Equiv.symm 1))
          (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (by rw [op_id, (Δ[1] : SSet.{0}).map_id]; rfl)
      have h3 : stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          stdSimplex.asOrderHom (SSet.yonedaEquiv g) 0 := by
        have := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (1 : Fin 2)).op)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
        change g.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
          (SSet.yonedaEquiv (𝟙 Δ[1]))) = _ at this
        have hv0 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hv0] at this; rw [this]; rfl
      rw [← h3, h1, h2, Equiv.apply_symm_apply]
    have hg1 : stdSimplex.asOrderHom (SSet.yonedaEquiv g) 1 = 0 := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌))
        (LeanFormalizations.Quasicategories.boundaryLastVertex 0)
      change g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex 0) at h1
      have h3 : stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
          stdSimplex.asOrderHom (SSet.yonedaEquiv g) 1 := by
        have := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (0 : Fin 2)).op)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
        change g.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
          (SSet.yonedaEquiv (𝟙 Δ[1]))) = _ at this
        have hv1 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = stdSimplex.obj₀Equiv.symm 1 := by
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hv1] at this; rw [this]; rfl
      rw [← h3, h1, hf1, h0]
    rw [hg0, hg1] at hmono
    exact absurd hmono (by decide)
  · intro h1
    have hv : v = stdSimplex.obj₀Equiv.symm 1 :=
      stdSimplex.obj₀Equiv.injective (h1.trans (Equiv.apply_symm_apply (stdSimplex.obj₀Equiv.{0} (n := 1)) 1).symm)
    subst hv
    intro n f hf
    let memB (k : Fin (n + 2)) :
        stdSimplex.obj₀Equiv.symm k ∈
          (SSet.boundary (n + 1) : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      rw [SSet.boundary_obj_eq_univ 0 (n + 1) (by omega)]; exact Set.mem_univ _
    let gMap : Fin (n + 2) →o Fin 2 :=
      ⟨fun i ↦ stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, memB i⟩),
        fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · by_cases hj : j = Fin.last (n + 1)
          · subst hj
            have hlast : f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)),
                memB (Fin.last (n + 1))⟩ = stdSimplex.obj₀Equiv.symm 1 := hf
            dsimp only
            rw [hlast, Equiv.apply_symm_apply]
            exact Fin.le_last _
          · cases n with
            | zero =>
              exfalso; apply hj; fin_cases i <;> fin_cases j <;> simp_all [Fin.last]
            | succ m =>
              let e : (Δ[1] : SSet.{0}) ⟶ (SSet.boundary (m + 2) : SSet.{0}) :=
                (SSet.boundary (m + 2)).lift
                  (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun k : Fin 2 ↦ if k = 0 then i else j,
                    fun a b hab ↦ by
                      fin_cases a <;> fin_cases b
                      · exact le_rfl
                      · exact le_of_lt hlt
                      · exact absurd hab (by decide)
                      · exact le_rfl⟩)) (by
                    rintro d' _ ⟨s, rfl⟩
                    rw [SSet.mem_boundary_iff_notMem_range]
                    refine ⟨Fin.last (m + 2), ?_⟩
                    rintro ⟨a, ha⟩
                    change (if stdSimplex.asOrderHom s a = 0 then i else j) = Fin.last (m + 2) at ha
                    split_ifs at ha
                    · exact absurd (lt_of_lt_of_le hlt (by rw [ha]; exact Fin.le_last _)) (lt_irrefl _)
                    · exact hj ha)
              have hm := (stdSimplex.asOrderHom (SSet.yonedaEquiv (e ≫ f))).monotone
                (show (0 : Fin 2) ≤ 1 by decide)
              have he0 : stdSimplex.asOrderHom (SSet.yonedaEquiv (e ≫ f)) 0 =
                  stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, memB i⟩) := by
                have := ConcreteCategory.congr_hom ((e ≫ f).naturality (SimplexCategory.δ (1 : Fin 2)).op)
                  (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
                change f.app (op ⦋0⦌) (e.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map
                  (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (𝟙 Δ[1])))) = _ at this
                have hpt : e.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
                    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))) = ⟨stdSimplex.obj₀Equiv.symm i, memB i⟩ := by
                  apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
                rw [hpt] at this; rw [this]; rfl
              have he1 : stdSimplex.asOrderHom (SSet.yonedaEquiv (e ≫ f)) 1 =
                  stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, memB j⟩) := by
                have := ConcreteCategory.congr_hom ((e ≫ f).naturality (SimplexCategory.δ (0 : Fin 2)).op)
                  (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
                change f.app (op ⦋0⦌) (e.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map
                  (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv (𝟙 Δ[1])))) = _ at this
                have hpt : e.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
                    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))) = ⟨stdSimplex.obj₀Equiv.symm j, memB j⟩ := by
                  apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
                rw [hpt] at this; rw [this]; rfl
              rwa [he0, he1] at hm⟩
    refine ⟨stdSimplex.map (SimplexCategory.Hom.mk gMap), ?_⟩
    apply SSet.hom_ext
    intro ⟨m⟩
    induction m using SimplexCategory.rec with | _ m
    apply ConcreteCategory.hom_ext
    intro ⟨s, hs⟩
    apply stdSimplex.ext
    intro k
    have hnat := ConcreteCategory.congr_hom (f.naturality (⦋0⦌.const ⦋m⦌ k).op) ⟨s, hs⟩
    change f.app (op ⦋0⦌) ((SSet.boundary (n + 1) : SSet.{0}).map (⦋0⦌.const ⦋m⦌ k).op ⟨s, hs⟩) =
      (Δ[1] : SSet.{0}).map (⦋0⦌.const ⦋m⦌ k).op (f.app (op ⦋m⦌) ⟨s, hs⟩) at hnat
    have hpt : (SSet.boundary (n + 1) : SSet.{0}).map (⦋0⦌.const ⦋m⦌ k).op ⟨s, hs⟩ =
        ⟨stdSimplex.obj₀Equiv.symm (stdSimplex.asOrderHom s k), by
          rw [SSet.boundary_obj_eq_univ 0 (n + 1) (by omega)]; exact Set.mem_univ _⟩ := by
      apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hpt] at hnat
    have hval := congrArg stdSimplex.obj₀Equiv hnat
    exact hval

/-- **Negative contrast (`@Yonoha`, `#3732#issuecomment-7974588259`):**
On `C = D = Δ[1]` (nerve of the poset `0 ≤ 1`, whose top `1` has no non-identity outgoing arrows),
`productFinalBoundary Δ[1] Δ[1]` *is* a full subcategory of `Δ[1] ⊗ Δ[1]`. -/
example :
    ∃ P : ObjectProperty ((Δ[1] : SSet.{0}) ⊗ Δ[1]).HomotopyCategory,
      productFinalBoundary (Δ[1] : SSet.{0}) Δ[1] =
        fullSubcategory ((Δ[1] : SSet.{0}) ⊗ Δ[1]) P := by
  let P : ObjectProperty ((Δ[1] : SSet.{0}) ⊗ Δ[1]).HomotopyCategory :=
    fun x ↦ stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x).1 = 1 ∨
      stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x).2 = 1
  refine ⟨P, ?_⟩
  ext d ⟨s₁, s₂⟩
  change (s₁, s₂) ∈ (SSet.Subcomplex.range ((finalObjectsSubcategory (Δ[1] : SSet.{0})).ι ⊗ₘ 𝟙 Δ[1])).obj d ∨
      (s₁, s₂) ∈ (SSet.Subcomplex.range (𝟙 (Δ[1] : SSet.{0}) ⊗ₘ (finalObjectsSubcategory Δ[1]).ι)).obj d ↔
    ∀ v : ⦋0⦌ ⟶ d.unop, P (SSet.HomotopyCategory.mk (((Δ[1] : SSet.{0}) ⊗ Δ[1]).map v.op (s₁, s₂)))
  simp only [Subfunctor.range_obj]
  constructor
  · rintro (⟨⟨c₀, d₁⟩, h⟩ | ⟨⟨c₁, d₀⟩, h⟩) v
    · left
      have hc : c₀.1 = s₁ := congrArg Prod.fst h
      have hfin := (mem_fullSubcategory_obj _ _).1 (hc ▸ c₀.2) v
      rw [stronglyFinal_iff_isFinal, isFinal_deltaOne_iff] at hfin
      exact hfin
    · right
      have hd : d₀.1 = s₂ := congrArg Prod.snd h
      have hfin := (mem_fullSubcategory_obj _ _).1 (hd ▸ d₀.2) v
      rw [stronglyFinal_iff_isFinal, isFinal_deltaOne_iff] at hfin
      exact hfin
  · intro hall
    rcases hall (SimplexCategory.const ⦋0⦌ d.unop 0) with h1 | h2
    · left
      have hs₁ : s₁ ∈ (finalObjectsSubcategory (Δ[1] : SSet.{0})).obj d := by
        rw [mem_fullSubcategory_obj]
        intro v
        rw [stronglyFinal_iff_isFinal, isFinal_deltaOne_iff]
        have hmono := (stdSimplex.asOrderHom s₁).monotone (Fin.zero_le (v.toOrderHom 0))
        change stdSimplex.asOrderHom s₁ 0 = 1 at h1
        change stdSimplex.asOrderHom s₁ (v.toOrderHom 0) = 1
        rw [h1] at hmono
        exact le_antisymm (Fin.le_last _) hmono
      exact ⟨(⟨s₁, hs₁⟩, s₂), rfl⟩
    · right
      have hs₂ : s₂ ∈ (finalObjectsSubcategory (Δ[1] : SSet.{0})).obj d := by
        rw [mem_fullSubcategory_obj]
        intro v
        rw [stronglyFinal_iff_isFinal, isFinal_deltaOne_iff]
        have hmono := (stdSimplex.asOrderHom s₂).monotone (Fin.zero_le (v.toOrderHom 0))
        change stdSimplex.asOrderHom s₂ 0 = 1 at h2
        change stdSimplex.asOrderHom s₂ (v.toOrderHom 0) = 1
        rw [h2] at hmono
        exact le_antisymm (Fin.le_last _) hmono
      exact ⟨(s₁, ⟨s₂, hs₂⟩), rfl⟩

end

end HigherToposTheory.Examples.ProductBoundaryErratum
