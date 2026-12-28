module

import all HigherToposTheory.Chapter7.ClassicalEtaleTestClassTriangle
import all HigherToposTheory.Chapter7.ClassicalEtaleFixedOrdinaryInsertion

/-! Original insertion maps and their action on coefficient classes. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private abbrev ordinaryClassInsertion (Y : finiteHomTests.{u}) (j : (ClassicalIndex X)ᵒᵖ) :=
  classicalProRadial X (underlyingTest Y).obj j ≫ (classicalOrdinaryClasses X).hom.app Y

private theorem ordinaryClassInsertion_map {Y Z : finiteHomTests.{u}} (a : Y ⟶ Z)
    (j : (ClassicalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalTestMap X (Y := (underlyingTest Y).obj)
      (Z := (underlyingTest Z).obj) a.hom).app j) ≫ ordinaryClassInsertion X Z j =
      ordinaryClassInsertion X Y j ≫ (ordinaryOnClasses X).map a := by
  obtain ⟨f, rfl⟩ := testClass_representative a
  rw [(shapeClass_strict X f).1]
  exact ordinaryInsertion_strict X f j

private theorem ordinaryClassInsertion_postnikov (Y : finiteHomTests.{u})
    (a : (ClassicalIndex X)ᵒᵖ) :
    ordinaryClassInsertion X Y a ≫ (ordinaryPostnikovClasses X).hom.app Y ≫
      (postnikovColimitClasses X).hom.app Y = proApexInsertion X (underlyingTest Y) a :=
  ordinaryInsertion_postnikov X (underlyingTest Y) a

private theorem ordinaryClassInsertion_original (Y : finiteHomTests.{u})
    (a : (OriginalIndex X)ᵒᵖ) :
    let T := underlyingTest Y
    liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X T.obj).hom.app a) ≫
        ordinaryClassInsertion X Y ((classicalComparison X).op.obj a) ≫
        (ordinaryColimitClasses X).hom.app Y ≫ (proColimitReadback X).hom.app T ≫
        (jointVertexIso X T).inv ≫ (restrictedSourceIso X (jointLiftedInclusion X) T.obj).hom =
      chartedPostnikovRadial X T.obj T.property a ≫ (chartedPostnikovToSource X T.obj T.property).hom :=
  ordinaryInsertion_original X (underlyingTest Y) a

private theorem ordinaryClassInsertion_refinement (Y : finiteHomTests.{u})
    {a b : (ClassicalIndex X)ᵒᵖ} (r : a ⟶ b) :
    liftTestTypes.map ((actualClassicalRepresentedTests X (underlyingTest Y).obj).map r) ≫
      ordinaryClassInsertion X Y b = ordinaryClassInsertion X Y a :=
  ordinaryInsertion_refinement X (underlyingTest Y) r

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
