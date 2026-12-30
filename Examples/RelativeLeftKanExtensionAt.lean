module

import HigherToposTheory.Chapter4.RelativeLeftKanExtensionAt
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
Take the identity of the walking arrow and the full subcategory on the vertex `0`.
Over a point the identity is a left Kan extension of its restriction at `0` but not at `1`,
since the arrow `0 → 1` is not invertible. Relative to the identity projection it is a left
Kan extension at both vertices.
-/

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (mono_rightConeInclusion rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms)
open scoped Simplicial

namespace RelativeLeftKanExtensionAtExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev v (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def P : ObjectProperty I.HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = v 0

private theorem at_zero :
    IsRelativeLeftKanExtensionAt P (stdSimplex.isTerminalObj₀.from I) (𝟙 I) (v 0) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration (stdSimplex.isTerminalObj₀.from I) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  exact isRelativeLeftKanExtensionAt_of_mem _ _ ((mem_fullSubcategory_obj_zero P _).2 rfl)

/-- Every vertex of the full subcategory is `0`. -/
private theorem inclusion_eq : (fullSubcategory I P).ι = SSet.const (v 0) := by
  apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
  intro x
  exact (mem_fullSubcategory_obj_zero P x.val).1 x.property

private theorem not_at_one :
    ¬ IsRelativeLeftKanExtensionAt P (stdSimplex.isTerminalObj₀.from I) (𝟙 I) (v 1) := by
  let c := inducedCommaCone P (𝟙 I) (v 1)
  let p := simplicialJoinInl (commaLink P (v 1)) Δ[0] ≫ c
  -- The constant cone at `0` has the same base, as the comma shape projects to the vertex `0`.
  have hp : simplicialJoinInl (commaLink P (v 1)) Δ[0] ≫ SSet.const (v 0) = p := by
    dsimp only [p, c]
    rw [SSet.comp_const, inducedCommaCone, Category.comp_id, linkEvaluation_inl]
    exact ((congrArg (_ ≫ ·) inclusion_eq).trans (SSet.comp_const _ _)).symm
  rw [isRelativeLeftKanExtensionAt_stdSimplexZero_iff, isColimitDiagram_iff_isHInitial]
  intro h
  obtain ⟨t⟩ := h.isInitial_homotopyCategory
  let π := simplicialUndercategoryProjection p
  have key (q : {f : simplicialJoin (commaLink P (v 1)) Δ[0] ⟶ I //
      simplicialJoinInl _ Δ[0] ≫ f = p}) (a : I _⦋0⦌)
      (ha : simplicialJoinInr _ Δ[0] ≫ q.val = SSet.const a) :
      π.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv p).symm q) = a := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, ha,
      SSet.yonedaEquiv_const]
  have h₁ := key ⟨c, rfl⟩ (v 1) (by
    dsimp only [c]
    rw [inducedCommaCone, Category.comp_id, linkEvaluation_inr, SSet.yonedaEquiv_symm_zero])
  have h₀ := key ⟨SSet.const (v 0), hp⟩ (v 0) (SSet.comp_const _ _)
  let s₁ := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let s₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨SSet.const (v 0), hp⟩
  have hle := le_of_hom_homotopyCategory_stdSimplex
    ((SSet.mapHomotopyCategory π).map (t.to (SSet.HomotopyCategory.mk s₀)))
  change (π.app (op ⦋0⦌) s₁) 0 ≤ (π.app (op ⦋0⦌) s₀) 0 at hle
  rw [h₁, h₀] at hle
  exact absurd hle (by decide)

private theorem over_identity (x : I _⦋0⦌) : IsRelativeLeftKanExtensionAt P (𝟙 I) (𝟙 I) x := by
  let : Mono (simplicialJoinInl (commaLink P x) (Δ[0] : SSet.{0})) :=
    mono_rightConeInclusion _
  exact isRelativeLeftKanExtensionAt_iff.2 ((isRelativeColimitDiagram_iff_rlp _ _).2
    (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms
      _ _ _ (fun _ _ _ _ ↦ inferInstance)))

-- The relative condition depends on the projection, and the absolute one on the object.
example :
    IsPointwiseRelativeLeftKanExtension P (fullSubcategory I P).ι (𝟙 I) (𝟙 I) (𝟙 I) ∧
      ¬ FullInclusionKanExtension.IsPointwiseLeftKan P (𝟙 I) ∧
      IsColimitDiagram (inducedCommaCone P (𝟙 I) (v 0)) :=
  ⟨(isPointwiseRelativeLeftKanExtension_iff_forall (Category.comp_id _)
      (Category.comp_id _)).2 over_identity,
    fun h ↦ not_at_one (isRelativeLeftKanExtensionAt_stdSimplexZero_iff.2 (h (v 1))),
    isRelativeLeftKanExtensionAt_stdSimplexZero_iff.1 at_zero⟩

end

end RelativeLeftKanExtensionAtExamples
