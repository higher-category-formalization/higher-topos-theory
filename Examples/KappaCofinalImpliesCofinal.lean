import HigherToposTheory.Chapter5.KappaCofinalImpliesCofinal

/-! The projection from the undercategory of the last vertex of `Δ[1]` is
cofinal by HTT Lemma 5.4.5.12, although the first vertex has no preimage. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u v

private abbrev lastVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)

private theorem isKappaFiltered_stdSimplexOne {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaFiltered (Δ[1] : SSet.{u}) κ :=
  (isKappaFiltered_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne hκ)

example {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsCofinal (simplicialUndercategoryProjection lastVertex.{u}) ∧
      ¬ ∃ x : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory lastVertex.{u},
        x ≫ simplicialUndercategoryProjection lastVertex.{u} = stdSimplex.δ (1 : Fin 2) := by
  have hJ : IsFiltered (Δ[1] : SSet.{u}) := isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0
  have hI := (hJ.undercategoryProjection_kappaCofinal
    (hasCardinalLT_of_finite (Δ[0] : SSet.{u}).N Cardinal.aleph0.{u} le_rfl) lastVertex.{u}).1
  have hf := ((isKappaFiltered_stdSimplexOne hκ).undercategoryProjection_kappaCofinal
    (hasCardinalLT_of_finite (Δ[0] : SSet.{u}).N κ hκ.aleph0_le) lastVertex.{u}).2
  refine ⟨hf.isCofinal hκ hI hJ, ?_⟩
  rintro ⟨x, hx⟩
  let q := simplicialUndercategoryHomEquiv lastVertex.{u} (Δ[0] : SSet.{u}) x
  let e := simplicialJoinStdIso.{u} 0 0
  let s := stdSimplex.objEquiv (SSet.yonedaEquiv (e.inv ≫ q.val))
  have hleft : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ e.hom = stdSimplex.δ (1 : Fin 2) := by
    dsimp only [e]
    rw [simplicialJoinStdIso_inl]
    congr 1
    decide
  have hright : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ e.hom = stdSimplex.δ (0 : Fin 2) := by
    dsimp only [e]
    rw [simplicialJoinStdIso_inr]
    congr 1
    decide
  have hl : stdSimplex.δ (1 : Fin 2) ≫ e.inv ≫ q.val = lastVertex.{u} := by
    rw [← hleft, Category.assoc, e.hom_inv_id_assoc]
    exact q.property
  have hr : stdSimplex.δ (0 : Fin 2) ≫ e.inv ≫ q.val = stdSimplex.δ (1 : Fin 2) := by
    rw [← hright, Category.assoc, e.hom_inv_id_assoc,
      ← simplicialUndercategoryProjection_homEquiv lastVertex x]
    exact hx
  have hs (i : Fin 2) :
      stdSimplex.δ i ≫ e.inv ≫ q.val = SSet.stdSimplex.map (SimplexCategory.δ i ≫ s) := by
    have h : SSet.stdSimplex.map s = e.inv ≫ q.val := by
      apply SSet.yonedaEquiv.injective
      exact (SSet.yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _)
    rw [Functor.map_comp, h]
    rfl
  rw [hs] at hl hr
  have h₀ : s.toOrderHom 0 = 1 :=
    congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ ↦ a.toOrderHom 0) (stdSimplex.map_injective hl)
  have h₁ : s.toOrderHom 1 = 0 :=
    congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ ↦ a.toOrderHom 0) (stdSimplex.map_injective hr)
  have h := s.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [h₀, h₁] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h
