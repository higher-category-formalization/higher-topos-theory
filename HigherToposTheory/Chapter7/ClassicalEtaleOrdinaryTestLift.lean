module

import all HigherToposTheory.Chapter7.ClassicalEtaleOrdinaryTestClass
import all HigherToposTheory.Chapter7.ClassicalEtaleJointTestColimit
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-! Lift the named ordinary shape class and fill its triangle with the projected edge. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false


private abbrev liftTests (F : FinitePostnikovTests.{u} ⟶ spaces.{u}) :=
  jointUL.map F ≫ spacesValueUniverseLift.{u}

private abbrev liftedTestDiagrams :=
  (ihom (jointUL.obj FinitePostnikovTests.{u})).obj spaces.{u + 1}

private abbrev testLiftMap : jointUL.obj testDiagrams.{u} ⟶ liftedTestDiagrams.{u} :=
  simplicialULiftExpComparison FinitePostnikovTests.{u} spaces.{u} ≫
    (ihom (jointUL.obj FinitePostnikovTests.{u})).map spacesValueUniverseLift.{u}

private theorem testLiftMap_vertex (F : FinitePostnikovTests.{u} ⟶ spaces.{u}) :
    testLiftMap.app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ _ F)) =
      functionSpaceVertexEquiv _ _ (liftTests F) := by
  unfold testLiftMap
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, simplicialULiftExpComparison_vertex,
    functionSpaceVertexEquiv_post]

private abbrev testLiftFunctor :=
  homotopyCategoryULiftUp.{u + 2} testDiagrams.{u} ⋙ mapHomotopyCategory testLiftMap

private theorem testLiftFunctor_obj (F : FinitePostnikovTests.{u} ⟶ spaces.{u}) :
    testLiftFunctor.obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (liftTests F)) :=
  (mapHomotopyCategory_obj_mk testLiftMap (ULift.up (functionSpaceVertexEquiv _ _ F))).trans
    (congrArg HomotopyCategory.mk (testLiftMap_vertex F))

variable (X : Scheme.{u})

private def liftedOrdinaryToPostnikov :
    HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (liftTests (ordinaryEtaleTests X))) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (liftTests (coherentPostnikovTests X))) :=
  eqToIso (testLiftFunctor_obj (ordinaryEtaleTests X)).symm ≪≫
    testLiftFunctor.mapIso (ordinaryToPostnikovTests X) ≪≫
    eqToIso (testLiftFunctor_obj (coherentPostnikovTests X))

set_option maxHeartbeats 650000 in
private theorem ordinaryTestTriangle {z : liftedTestDiagrams.{u} _⦋0⦌}
    (e : Edge (functionSpaceVertexEquiv _ _ (liftTests (coherentPostnikovTests X))) z)
    (he : IsIso (homMk e)) :
    let A := functionSpaceVertexEquiv _ _ (liftTests (ordinaryEtaleTests X))
    let P := functionSpaceVertexEquiv _ _ (liftTests (coherentPostnikovTests X))
    ∃ (a : Edge A P) (c : Edge A z),
      homMk a = (liftedOrdinaryToPostnikov X).hom ∧
      homMk c = (liftedOrdinaryToPostnikov X).hom ≫ homMk e ∧
      IsIso (homMk c) ∧ Nonempty (Edge.CompStruct a e c) := by
  have := functorSimplicialSet_quasicategory (jointUL.obj FinitePostnikovTests.{u}) spaces.{u + 1}
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom (liftedOrdinaryToPostnikov X).hom
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom ((liftedOrdinaryToPostnikov X).hom ≫ homMk e)
  refine ⟨a, c, ha, hc, ?_, exists_compStruct_of_homMk_comp_eq ?_⟩
  · rw [hc]
    infer_instance
  · rw [ha, hc]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
