module

import HigherToposTheory.Chapter3.UniversalRightFibrationFinality
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter2.InfinityColimits

/-!
# A nonconstant boundary ending at the universal point

The two-point discrete Kan complex, pointed at `false`, gives a vertex of
the actual universal right fibration distinct from its designated vertex.
The boundary with these vertices has a filler.
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private abbrev twoPoints : KanCat.{0} :=
  KanCat.of ((SimplicialObject.const (Type 0)).obj Bool)

private def falsePoint : onePointSpace.{0} ⟶ twoPoints :=
  ⟨(SimplicialObject.const (Type 0)).map (↾fun _ ↦ false)⟩

private abbrev B := SimplicialNerve (KanCat.{0}ᵒᵖ)

private abbrev twoPointsVertex : B _⦋0⦌ :=
  (simplicialNerveVertexEquiv (KanCat.{0}ᵒᵖ)).symm (op twoPoints)

private def pointedEdge : B _⦋1⦌ :=
  ordinaryChainSimplex (ComposableArrows.mk₁ falsePoint.op)

private theorem pointedEdge_source : B.δ 1 pointedEdge = twoPointsVertex := by
  apply (simplicialNerveVertexEquiv (KanCat.{0}ᵒᵖ)).injective
  rfl

private theorem pointedEdge_target : B.δ 0 pointedEdge = universalRightFibrationSliceBasePoint.{0} := by
  apply (simplicialNerveVertexEquiv (KanCat.{0}ᵒᵖ)).injective
  rfl

private theorem join_left :
    simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

private theorem join_right :
    simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

private def twoPointedSlice : (simplicialOvercategory rightSpacesPoint.{0}) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv rightSpacesPoint).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm pointedEdge, by
      rw [← Category.assoc, join_right]
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, pointedEdge_target]
      exact (LeanFormalizations.Quasicategories.EnrichedOver.yonedaEquiv_nervePoint _).symm⟩

private theorem twoPointedSlice_projection :
    pointedSpacesRightProjection.{0}.app (op ⦋0⦌) twoPointedSlice = twoPointsVertex := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv twoPointedSlice,
    ← SSet.yonedaEquiv_comp, simplicialOvercategoryProjection_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val, twoPointedSlice, Equiv.apply_symm_apply,
    ← Category.assoc, join_left, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
    pointedEdge_source]

private abbrev iso := universalRightFibrationSliceIso.{0}

private def twoPointed : universalRightFibration.{0}.left _⦋0⦌ :=
  iso.inv.left.app (op ⦋0⦌) twoPointedSlice

private theorem twoPointed_projection :
    universalRightFibration.{0}.hom.app (op ⦋0⦌) twoPointed =
      (simplicialNerveOppositeIso KanCat.{0}).inv.app (op ⦋0⦌) twoPointsVertex := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w iso.inv) (op ⦋0⦌)) twoPointedSlice
  change universalRightFibration.{0}.hom.app (op ⦋0⦌) twoPointed =
    (simplicialNerveOppositeIso KanCat.{0}).inv.app (op ⦋0⦌)
      (pointedSpacesRightProjection.{0}.app (op ⦋0⦌) twoPointedSlice) at h
  rw [twoPointedSlice_projection] at h
  exact h

private theorem twoPointed_ne : twoPointed ≠ universalRightFibrationPoint.{0} := by
  intro h
  have hb := congrArg (fun z ↦ universalRightFibration.{0}.hom.app (op ⦋0⦌) z) h
  rw [twoPointed_projection, universalRightFibrationPoint_projection] at hb
  have hv := ((simplicialNerveOppositeIso KanCat.{0}).symm.app (op ⦋0⦌)).toEquiv.injective hb
  have hK : twoPoints = onePointSpace.{0} :=
    congrArg Opposite.unop ((simplicialNerveVertexEquiv (KanCat.{0}ᵒᵖ)).symm.injective hv)
  have hs : Subsingleton (twoPoints.obj _⦋0⦌) := by
    rw [hK]
    change Subsingleton PUnit
    infer_instance
  exact Bool.false_ne_true (hs.elim false true)

/-- The final vertex of the printed model receives an edge from a distinct
pointed Kan complex in the actual unstraightening. -/
example : ∃ x : universalRightFibration.{0}.left _⦋0⦌,
    x ≠ universalRightFibrationPoint.{0} ∧
      ∃ e : universalRightFibration.{0}.left _⦋1⦌,
        universalRightFibration.{0}.left.δ 1 e = x ∧
        universalRightFibration.{0}.left.δ 0 e = universalRightFibrationPoint.{0} :=
  ⟨twoPointed, twoPointed_ne, isFinal_universalRightFibrationPoint.exists_hom twoPointed⟩

end

end HigherToposTheory.Examples
