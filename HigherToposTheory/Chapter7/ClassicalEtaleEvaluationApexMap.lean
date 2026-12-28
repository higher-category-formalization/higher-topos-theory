module

import all HigherToposTheory.Chapter7.ClassicalEtaleEvaluationApexComponent
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents

/-! The left horizontal map at the original apex is the named Postnikov coefficient action. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality
open HoyoisDegreeZero

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem originalEvalApexCoefficient {T : SSet.{u+1}}
    (q : simplicialRightCone T ⟶ (ihom spaces.{u}).obj spaces.{u})
    {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let H := homotopyPrecomp q (evaluationHomotopy (spacesEdgeOfHom f))
    apexCast (evaluated q Y) ≫ homMk (homEdge H (simplicialRightConeVertex T)) ≫
        inv (apexCast (evaluated q Z)) =
      evalCoefficientApex q f := by
  dsimp only
  rw [homEdge_homotopyPrecomp, evaluationHomotopy_homEdge, evalCoefficientApex]
  have hv : q.app (op ⦋0⦌) (simplicialRightConeVertex T) = colimitConeApex q :=
    (SSet.yonedaEquiv_comp _ _).symm
  let v := q.app (op ⦋0⦌) (simplicialRightConeVertex T)
  let e := (spacesEdgeOfHom f).map ((functionSpaceVertexEquiv _ _).symm v)
  let e' := (spacesEdgeOfHom f).map (apexFunctor q)
  have he : e.edge = e'.edge := congrArg (fun g : spaces.{u} ⟶ spaces.{u} ↦
    ((spacesEdgeOfHom f).map g).edge) (congrArg (functionSpaceVertexEquiv _ _).symm hv)
  let atTest (K : KanCat.{u}) (w : ((ihom spaces.{u}).obj spaces.{u}) _⦋0⦌) :=
    HomotopyCategory.mk (((functionSpaceVertexEquiv _ _).symm w).app (op ⦋0⦌) (spaces.ofKan K))
  have hh := eqToHom_homMk_eqToHom e e' he (congrArg (atTest Y) hv.symm) (congrArg (atTest Z) hv)
  have h := congrArg (fun g ↦ eqToHom (congrArg HomotopyCategory.mk (apexEq q Y)) ≫
    g ≫ eqToHom (congrArg HomotopyCategory.mk (apexEq q Z).symm)) hh
  have hZ : inv (apexCast (evaluated q Z)) =
      eqToHom (congrArg HomotopyCategory.mk
        (SSet.yonedaEquiv_comp (simplicialRightConePoint.app T) (evaluated q Z)).symm) :=
    inv_eqToHom _
  rw [hZ]
  simp only [apexCast, Category.assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] at h ⊢
  convert h using 1
  exact congrArg (fun m ↦ _ ≫ _ ≫ m) (Category.comp_id _)

private theorem liftedEvalApexCoefficient {T : SSet.{u+1}}
    {q r : simplicialRightCone T ⟶ spaces.{u}} (H : SSet.Homotopy q r) :
    let q' := IndAmbient.liftCone.{u+1,u+2} q ≫ spacesValueUniverseLift.{u}
    let r' := IndAmbient.liftCone.{u+1,u+2} r ≫ spacesValueUniverseLift.{u}
    let F := homotopyCategoryULiftUp.{u+2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
    eqToHom (congrArg HomotopyCategory.mk (liftedEvaluationApex q)) ≫
        apexCast q' ≫ homMk (homEdge (liftedIndConeHomotopy H) (simplicialRightConeVertex (evalIndexLift.obj T))) ≫
          inv (apexCast r') =
      F.map (apexCast q ≫ homMk (homEdge H (simplicialRightConeVertex T)) ≫ inv (apexCast r)) ≫
        eqToHom (congrArg HomotopyCategory.mk (liftedEvaluationApex r)) := by
  dsimp only
  simp only [Functor.map_comp, Functor.comp_map, apexCast, inv_eqToHom, eqToHom_map,
    homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  -- Cancel the lifted terminal endpoint cast, then compare the two literal edge simplices.
  apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk (liftedEvaluationApex r).symm))).1
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  refine (eqToHom_homMk_eqToHom _ _ ?_ _ _)
  exact liftedIndConeHomotopy_apex_edge H

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
