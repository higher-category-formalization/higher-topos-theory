module

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.PresheafSpanCurrying
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter5.ColimitDiagramRestriction

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.RelativeCompactCartesianPushout

open PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A diagram of the original ambient presheaves is a small coherent colimit
of the curries of product representables, at its literal original vertex. -/
private theorem exists_smallPresheafDiagramPresentation
    (A K : SSet.{u})
    (z : ((ihom (indexLift.{u,w} K)).obj (PresheafAmbient.presheaves.{u,w} A)) _⦋0⦌) :
    ∃ (J : SSet.{max (u + 1) w}) (_ : FunctorToTypes.Small.{u} J)
      (d : simplicialRightCone J ⟶ (ihom (indexLift.{u,w} K)).obj (PresheafAmbient.presheaves.{u,w} A)),
      simplicialRightConePoint.app J ≫ d = SSet.const z ∧ IsColimitDiagram d ∧
      ∃ π : J ⟶ indexLift.{u,w} (A ⊗ K.op),
        simplicialRightConeDiagram.app J ≫ d =
          π ≫ PresheafAmbient.yoneda.{u,w} (A ⊗ K.op) ≫ (presheafProductOppositeIso A K).hom := by
  let B := A ⊗ K.op
  let e := presheafProductOppositeIso.{u,w} A K
  let y := e.inv.app (op ⦋0⦌) z
  let J := PresheafAmbient.densityIndex B y
  let d := PresheafAmbient.densityCone B y ≫ e.hom
  have hd : IsColimitDiagram d :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) _).2
      (PresheafAmbient.isColimitDiagram_densityCone B y)
  refine ⟨J, PresheafAmbient.densityIndex_small B y, d, ?_, hd, ?_⟩
  · change simplicialJoinInr J Δ[0] ≫ PresheafAmbient.densityCone B y ≫ e.hom = _
    rw [← Category.assoc, PresheafAmbient.densityCone, linkEvaluation_inr, SSet.const_comp, ← show
      (e.inv ≫ e.hom).app (op ⦋0⦌) z = e.hom.app (op ⦋0⦌) y from rfl, Iso.inv_hom_id]
    rfl
  · refine ⟨linkProjection _ _, ?_⟩
    change simplicialJoinInl J Δ[0] ≫ PresheafAmbient.densityCone B y ≫ e.hom = _
    rw [← Category.assoc, PresheafAmbient.densityCone, linkEvaluation_inl, Category.assoc]

end
end HigherToposTheory.RelativeCompactCartesianPushout
