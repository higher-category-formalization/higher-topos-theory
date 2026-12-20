module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter1.DiscreteSpaces
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# An edge in the original ambient universal right fibration

Lift a nonconstant edge from a discrete three-point space to the one-point
space in the opposite nerve. Both slice comparisons preserve that edge in
the original base, and the forward map takes the specified endpoint to the
identity in the slice.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (rightAnodyneExtensions_terminalEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev threePoints : KanCat.{0} :=
  KanCat.of ((SimplicialObject.const (Type 0)).obj (Fin 3))

private def edgeToPoint : SimplicialNerve (KanCat.{0}ᵒᵖ) _⦋1⦌ :=
  let f : onePointSpace.{0} ⟶ threePoints := ⟨(SimplicialObject.const (Type 0)).map (↾fun _ ↦ 2)⟩
  ordinaryChainSimplex (ComposableArrows.mk₁ f.op)

private abbrev comparison := ambientUniversalRestrictionSliceIso.{0}

example : ∃ (a : (Δ[1] : SSet.{1}) ⟶ spaces.{0}.op)
    (g : (Δ[1] : SSet.{1}) ⟶ ambientUniversalRestriction.{0}.left),
    stdSimplex.δ (1 : Fin 2) ≫ a ≠ stdSimplex.δ (0 : Fin 2) ≫ a ∧
    g ≫ ambientUniversalRestriction.{0}.hom = a ∧
    (g ≫ pullback.fst ambientUniversalProjection.{0}.hom spacesOppositeToAmbient.{0}) ≫
      ambientUniversalProjection.{0}.hom = a ≫ spacesOppositeToAmbient.{0} ∧
    (g ≫ comparison.hom.left) ≫ universalRightFibrationSliceProjection.{0} = a ∧
    (g ≫ comparison.hom.left) ≫ comparison.inv.left = g ∧
    stdSimplex.δ (0 : Fin 2) ≫ (g ≫ comparison.hom.left) =
      SSet.const universalRightFibrationSliceIdentity.{0} := by
  let e := simplicialNerveOppositeIso KanCat.{0}
  let a := SSet.yonedaEquiv.symm edgeToPoint ≫ e.inv
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ a = SSet.const universalRightFibrationBasePoint.{0} := by
    apply SSet.yonedaEquiv.injective
    dsimp only [a]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    congr 1
    apply (simplicialNerveVertexEquiv (KanCat.{0}ᵒᵖ)).injective
    rfl
  have hDistinct : stdSimplex.δ (1 : Fin 2) ≫ a ≠ stdSimplex.δ (0 : Fin 2) ≫ a := by
    intro h
    simp only [a, ← Category.assoc] at h
    have hFaces := congrArg SSet.yonedaEquiv ((cancel_mono e.inv).1 h)
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at hFaces
    have hKan : threePoints = onePointSpace.{0} := congrArg Opposite.unop
      (congrArg (simplicialNerveVertexEquiv (KanCat.{0}ᵒᵖ)) hFaces)
    have hSub : Subsingleton (threePoints.obj _⦋0⦌) := by
      rw [hKan]
      exact inferInstanceAs (Subsingleton PUnit)
    change Subsingleton (Fin 3) at hSub
    exact (by decide : (0 : Fin 3) ≠ 1) (hSub.elim 0 1)
  let p := ambientUniversalRestriction.{0}.hom
  let b : (Δ[0] : SSet.{1}) ⟶ _ := SSet.const ambientUniversalRestrictionPoint.{0}
  have sq : CommSq b (stdSimplex.δ (0 : Fin 2)) p a := ⟨by
    rw [SSet.const_comp, ambientUniversalRestrictionPoint_projection, hTarget]⟩
  have lift := rightAnodyneExtensions_terminalEndpoint p rightFibrations_ambientUniversalRestriction
  obtain ⟨l⟩ := (lift.sq_hasLift sq).exists_lift
  refine ⟨a, l.l, hDistinct, l.fac_right, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (l.l ≫ p) ≫ spacesOppositeToAmbient = _
    rw [l.fac_right]
  · change (l.l ≫ comparison.hom.left) ≫ (Over.mk universalRightFibrationSliceProjection).hom = _
    rw [Category.assoc, Over.w comparison.hom, l.fac_right]
  · change (l.l ≫ comparison.hom.left) ≫ comparison.inv.left = l.l
    rw [Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]
  · rw [← Category.assoc, l.fac_left, SSet.const_comp, ambientUniversalRestrictionSliceIso_point]

end

end HigherToposTheory.Examples
