module

import all HigherToposTheory.Chapter7.ClassicalEtaleEvaluationConeLift
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedConeHomotopy
import all HigherToposTheory.Chapter6.HomotopyCategoryEvaluation

/-! Read the input Kan edge at the chosen evaluation apex. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory BraidedCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem evaluationHomotopy_homEdge {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (v : ((ihom spaces.{u}).obj spaces.{u}) _⦋0⦌) :
    let m := (functionSpaceVertexEquiv _ _).symm v
    homMk (homEdge (evaluationHomotopy (spacesEdgeOfHom f)) v) =
      eqToHom (congrArg HomotopyCategory.mk (evalVertexEq Y v)) ≫
        homMk ((spacesEdgeOfHom f).map m) ≫
        eqToHom (congrArg HomotopyCategory.mk (evalVertexEq Z v).symm) := by
  dsimp only
  symm
  apply eqToHom_homMk_eqToHom
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, homEdge_yoneda]
  have h := slice_uncurry (𝟙 ((ihom spaces.{u}).obj spaces.{u})) v
  rw [uncurry_id_eq_ev] at h
  change SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge ≫ (functionSpaceVertexEquiv _ _).symm v =
    _ ≫ (β_ _ _).hom ≫ (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge ▷ _) ≫ _
  let e := SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge
  have hh : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u+1})) ≫ (β_ _ _).hom ≫ e ▷ _ =
      e ≫ lift (𝟙 spaces.{u}) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [SSet.comp_const]
  calc
    _ = (e ≫ lift (𝟙 spaces.{u}) (SSet.const v)) ≫ (ihom.ev spaces.{u}).app spaces.{u} := by
      rw [Category.assoc]
      exact congrArg (e ≫ ·) h.symm
    _ = _ := by rw [← hh, Category.assoc, Category.assoc]

private abbrev evalIndexLift := SSet.uliftFunctor.{u+2,u+1}

private theorem liftedIndConeHomotopy_apex_vertex {T : SSet.{u+1}} :
    (uliftJoinStdIso.{u+1,u+2} T ⦋0⦌).inv.app (op ⦋0⦌)
        (simplicialRightConeVertex (evalIndexLift.obj T)) = ULift.up (simplicialRightConeVertex T) := by
  let Q := simplicialRightCone T
  let Q' := simplicialRightCone (evalIndexLift.obj T)
  let e : evalIndexLift.obj Q ≅ Q' := uliftJoinStdIso.{u+1,u+2} T ⦋0⦌
  let p : (Δ[0] : SSet.{u+1}) ⟶ Q := simplicialRightConePoint.app T
  let p' : (Δ[0] : SSet.{u+2}) ⟶ Q' := simplicialRightConePoint.app (evalIndexLift.obj T)
  have h := ColimitCompletion.colimitConeApex_liftCone (𝟙 Q)
  change SSet.yonedaEquiv (p' ≫ e.inv ≫ evalIndexLift.map (𝟙 Q)) =
    ULift.up (SSet.yonedaEquiv (p ≫ 𝟙 Q)) at h
  have hi : evalIndexLift.map (𝟙 Q) = 𝟙 _ := evalIndexLift.map_id _
  rw [hi, Category.comp_id e.inv, Category.comp_id p, SSet.yonedaEquiv_comp] at h
  exact h

private theorem liftedIndConeHomotopy_apex_edge {T : SSet.{u+1}}
    {q r : simplicialRightCone T ⟶ spaces.{u}} (H : SSet.Homotopy q r) :
    (homEdge (liftedIndConeHomotopy H) (simplicialRightConeVertex (evalIndexLift.obj T))).edge =
      spacesValueUniverseLift.{u}.app (op ⦋1⦌)
        (ULift.up (homEdge H (simplicialRightConeVertex T)).edge) := by
  let e := uliftJoinStdIso.{u+1,u+2} T ⦋0⦌
  let k := simplicialRightConeVertex (evalIndexLift.obj T)
  have h : (homEdge (liftedIndConeHomotopy H) k).edge =
      (homEdge (homotopyPrecomp e.inv (liftMappingHomotopy H)) k).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, homEdge_yoneda]
    rfl
  rw [h, homEdge_homotopyPrecomp]
  change (homEdge (liftMappingHomotopy H) (e.inv.app (op ⦋0⦌) k)).edge = _
  rw [liftedIndConeHomotopy_apex_vertex, liftMappingHomotopy_component_edge]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
