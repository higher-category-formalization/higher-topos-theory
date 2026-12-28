module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedNativeTriangle

/-! Exact faces of the raised opposite native pointing triangle. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 125000

private theorem reverseKanTriangle_face (T : spaces.{u} _⦋2⦌) (i : Fin 3) :
    (SimplicialNerve KanCat.{u}ᵒᵖ).δ i (reversedKanTriangle KanCat.{u} T) =
      (simplicialNerveOppositeIso KanCat.{u}).hom.app (op ⦋1⦌)
        (SSet.opObjEquiv.symm (spaces.{u}.δ i.rev T)) := by
  let E := (simplicialNerveOppositeIso KanCat.{u}).hom
  have h := ConcreteCategory.congr_hom
    (E.naturality (SimplexCategory.δ i).op) (SSet.opObjEquiv.symm T)
  refine h.symm.trans (congrArg (E.app (op ⦋1⦌)) ?_)
  refine (SSet.op_δ spaces.{u} i (SSet.opObjEquiv.symm T)).trans ?_
  rw [Equiv.apply_symm_apply]

/-- An original face by a specific Kan map becomes the opposite
face by that same map in the actual lifted enrichment. -/
theorem raisedOppositeTriangle_face (T : spaces.{u} _⦋2⦌) (i : Fin 3) {A B : KanCat.{u}} (f : A ⟶ B)
    (h : spaces.{u}.δ i.rev T = (spacesEdgeOfHom f).edge) :
    stdSimplex.δ i ≫ raisedOppositeTriangle T =
      SSet.yonedaEquiv.symm (simplicialNerveEdge (liftKanMap f)).edge := by
  apply (cancel_mono kanOppNerveIso.{u}.hom).1
  have hT : raisedOppositeTriangle T ≫ kanOppNerveIso.{u}.hom =
      SSet.yonedaEquiv.symm (reversedKanTriangle KanCat.{u} T) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app kanOppNerveIso.{u} (op ⦋2⦌)) _
  rw [Category.assoc, hT, liftedKanMap_edge_unlift]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, reverseKanTriangle_face, h]
  have ho := congrArg SSet.yonedaEquiv (ordinaryIntervalEdge_op f)
  rwa [SSet.yonedaEquiv_comp, opEdgeMap, yonedaEquiv_map_op, Equiv.apply_symm_apply] at ho

end
end HigherToposTheory.HoyoisEquivalenceRecognition
