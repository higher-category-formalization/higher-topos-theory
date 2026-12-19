import HigherToposTheory.Chapter4.PointedYonedaTransport

/-! The nondegenerate arrow of the walking interval gives a prism with
distinct source and target and lifts through the identity left fibration. -/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftFibrations)
open scoped Simplicial MonoidalCategory

noncomputable section

private def source : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private def target : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev p : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.const target

private def arrow : (Δ[0] : SSet.{0}) ⟶ simplicialOvercategory p :=
  (simplicialOvercategoryHomEquiv p Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom, by
      rw [simplicialJoinStdIso_inr]
      have h : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
        apply SimplexCategory.Hom.ext_zero_left
        rfl
      exact congrArg SSet.stdSimplex.map h |>.trans stdSimplex.δ_zero_eq_const⟩

private theorem arrow_projection :
    arrow ≫ simplicialOvercategoryProjection p = SSet.const source := by
  rw [simplicialOvercategoryProjection_homEquiv, arrow, Equiv.apply_symm_apply, simplicialJoinStdIso_inl]
  have h : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext_zero_left
    rfl
  exact congrArg SSet.stdSimplex.map h |>.trans stdSimplex.δ_one_eq_const

private def family : (Δ[0] : SSet.{0}) ⟶ pointOvercategoryTotal (𝟙 (Δ[1] : SSet.{0})) target :=
  pullback.lift arrow (SSet.const source) (by rw [arrow_projection, Category.comp_id])

example : ∃ L : PointOvercategoryPrismLift family,
    SSet.ι₀ ≫ L.arrow = SSet.const source ∧ SSet.ι₁ ≫ L.arrow = SSet.const target := by
  obtain ⟨L⟩ := nonempty_pointOvercategoryPrismLift (leftFibrations.of_isIso _) family
  refine ⟨L, L.source.trans (pullback.lift_snd _ _ _), ?_⟩
  have h := congrArg (SSet.ι₁ ≫ ·) L.over
  rw [Category.comp_id, SSet.ι₁_comp_assoc, pointOvercategoryArrowPrism_one, SSet.comp_const] at h
  exact h
