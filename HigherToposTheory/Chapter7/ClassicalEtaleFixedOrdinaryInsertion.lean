module

import all HigherToposTheory.Chapter7.ClassicalEtaleFixedProTriangle

/-! Original classical insertions in the ordinary shape comparison. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false


variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private abbrev ordinaryInsertion (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (ClassicalIndex X)ᵒᵖ) :=
  classicalProRadial X Y.obj a ≫ (classicalProOrdinaryIso X).hom.app Y

private theorem ordinaryInsertion_colimit (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (ClassicalIndex X)ᵒᵖ) :
    ordinaryInsertion X Y a ≫ (ordinaryColimitIso X).hom.app Y = proApexInsertion X Y a := by
  unfold ordinaryInsertion proApexInsertion
  rw [Category.assoc, ← NatTrans.comp_app, ← Iso.trans_hom, classicalProOrdinary_triangle]

private theorem ordinaryInsertion_postnikov (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (ClassicalIndex X)ᵒᵖ) :
    ordinaryInsertion X Y a ≫ (ordinaryPostnikovComponents X).hom.app Y ≫
      (postnikovColimitIso X).hom.app Y = proApexInsertion X Y a := by
  rw [← NatTrans.comp_app, ← Iso.trans_hom, ordinaryComponents_triangle, ordinaryInsertion_colimit]

private theorem ordinaryInsertion_original (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X Y.obj).hom.app a) ≫
        ordinaryInsertion X Y ((classicalComparison X).op.obj a) ≫
        (ordinaryColimitIso X).hom.app Y ≫ (proColimitReadback X).hom.app Y ≫
        (jointVertexIso X Y).inv ≫ (restrictedSourceIso X (jointLiftedInclusion X) Y.obj).hom =
      chartedPostnikovRadial X Y.obj Y.property a ≫ (chartedPostnikovToSource X Y.obj Y.property).hom := by
  rw [← Category.assoc (ordinaryInsertion X Y _), ordinaryInsertion_colimit]
  exact proApexInsertion_original X Y a

private theorem ordinaryInsertion_refinement (Y : finiteKanTests.{u}.FullSubcategory)
    {a b : (ClassicalIndex X)ᵒᵖ} (r : a ⟶ b) :
    liftTestTypes.map ((actualClassicalRepresentedTests X Y.obj).map r) ≫ ordinaryInsertion X Y b =
      ordinaryInsertion X Y a := by
  apply (cancel_mono ((ordinaryColimitIso X).hom.app Y)).1
  rw [Category.assoc, ordinaryInsertion_colimit, ordinaryInsertion_colimit, proApexInsertion_refinement]

private theorem ordinaryInsertion_strict {Y Z : finiteKanTests.{u}.FullSubcategory}
    (f : Y ⟶ Z) (j : (ClassicalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalTestMap X (kanTestToHomotopy.map f.hom)).app j) ≫
        ordinaryInsertion X Z j =
      ordinaryInsertion X Y j ≫ testAction (liftTests (ordinaryEtaleTests X)) f := by
  unfold ordinaryInsertion
  rw [← Category.assoc, classicalProRadial_testMap, Category.assoc, classicalProOrdinary_strict,
    Category.assoc]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
