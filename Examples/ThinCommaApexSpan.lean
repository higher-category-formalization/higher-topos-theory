module

import HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleOverEdge

/-! The two strict apex restrictions of the nonidentity walking arrow. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories hiding simplicialJoinStdIso
  simplicialJoinStdIso_inl simplicialJoinStdIso_inr simplicialJoinInl simplicialJoinInr
open scoped Simplicial

namespace Examples.ThinCommaApexSpan

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev F : P ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev p : P ⟶ I := stdSimplex.δ (0 : Fin 2)

private theorem inr_chart :
    simplicialJoinInr P P ≫ (simplicialJoinStdIso 0 0).hom = p := by
  rw [simplicialJoinStdIso_inr, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr

private theorem inl_chart :
    simplicialJoinInl P P ≫ (simplicialJoinStdIso 0 0).hom = F := by
  rw [simplicialJoinStdIso_inl, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl

private def c : (leftJoinExtensions p) _⦋0⦌ :=
  (leftJoinExtensionsSimplexEquiv p ⦋0⦌).symm ⟨(simplicialJoinStdIso 0 0).hom, inr_chart⟩

private abbrev X := pullback (leftJoinExtensionsProjection p) F
private abbrev r : X ⟶ leftJoinExtensions p := pullback.fst _ _
private abbrev s : X ⟶ P := pullback.snd _ _

private def w : P ⟶ X :=
  pullback.lift (SSet.const c) (𝟙 P) (by
    rw [SSet.const_comp, Category.id_comp]
    have hc : (leftJoinExtensionsProjection p).app (op ⦋0⦌) c = SSet.yonedaEquiv F :=
      congrArg SSet.yonedaEquiv inl_chart
    rw [hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply])

private def z : X _⦋0⦌ := SSet.yonedaEquiv w
private abbrev x : P _⦋0⦌ := SSet.yonedaEquiv (𝟙 P)
private abbrev y : I _⦋0⦌ := F.app (op ⦋0⦌) x
private abbrev v : P ⟶ X := SSet.const z
private abbrev a : P ⟶ P := v ≫ s
private abbrev e : I ⟶ I :=
  (simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p (r.app (op ⦋0⦌) z)

private theorem literal_walking_edge : e = 𝟙 I := by
  have hr : r.app (op ⦋0⦌) z = c := by
    change r.app (op ⦋0⦌) (SSet.yonedaEquiv w) = c
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst _ _) = c
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  change (simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p (r.app (op ⦋0⦌) z) = _
  rw [hr, overcategoryConeDiagram_eq_right]
  exact Iso.inv_hom_id _

/-- The original edge is the walking arrow and both legs restrict that same edge chart. -/
theorem walkingArrow_thinCommaApexSpan :
    e = 𝟙 I ∧ edgeEndpointPoint e 0 ≠ edgeEndpointPoint e 1 ∧
    ∃ (h₁ : p = edgeEndpointPoint e 1) (h₀ : a ≫ F = edgeEndpointPoint e 0)
      (k : pullback (leftJoinExtensionsProjection v ≫ s) (SSet.const x) ⟶
        simplicialOvercategoryFiber e (SSet.const y)),
      k ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
        ((edgeEndpointPoint_zero e).symm.trans h₀.symm) (SSet.const y) =
        (rightFibrationSlicePostcompFiberMap s z x ≫
          (simplicialOvercategoryPullbackIsoShared a (SSet.const x)).inv) ≫
          overcategoryApexFiberChange a x (𝟙 P) F (Category.id_comp (a ≫ F)) ∧
      k ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
        ((edgeEndpointPoint_one e).symm.trans h₁.symm) (SSet.const y) =
        (rightFibrationSliceFiberMap s z x ≫ (pullbackLeftPullbackSndIso
          (leftJoinExtensionsProjection p) F (SSet.const x)).hom ≫
          (pullback.congrHom rfl (SSet.const_comp x F)).hom) ≫
          (simplicialOvercategoryPullbackIsoShared p (SSet.const y)).inv := by
  refine ⟨literal_walking_edge, ?_, ?_⟩
  · rw [literal_walking_edge]
    intro h
    change (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : P ⟶ I) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) at h
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (by
      simpa only [SSet.yonedaEquiv_const]
        using congrArg SSet.yonedaEquiv h))
  · exact exists_thinCommaEdgeApexSpan F p x z

end

end Examples.ThinCommaApexSpan
