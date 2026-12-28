module

import all HigherToposTheory.Chapter7.ClassicalEtaleSmallOrdinaryLift
import all HigherToposTheory.Chapter7.ClassicalEtaleTestClassInsertion

/-! Classical insertions in the Type lift of the literal ordinary shape. -/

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

private def classicalSmallOrdinaryIso :
    classicalOnClasses X ≅ smallOrdinaryOnClasses X ⋙ liftTestTypes :=
  classicalOrdinaryClasses X ≪≫ ordinarySmallIso X

private theorem classicalSmallOrdinary_triangle :
    classicalSmallOrdinaryIso X ≪≫ (ordinarySmallIso X).symm ≪≫ ordinaryColimitClasses X =
      classicalColimitClasses X := by
  rw [classicalSmallOrdinaryIso, Iso.trans_assoc, ← Iso.trans_assoc (ordinarySmallIso X),
    Iso.self_symm_id, Iso.refl_trans, classicalProClass_triangle]

private abbrev smallOrdinaryInsertion (Y : finiteHomTests.{u}) (j : (ClassicalIndex X)ᵒᵖ) :=
  classicalProRadial X (underlyingTest Y).obj j ≫ (classicalSmallOrdinaryIso X).hom.app Y

private theorem smallOrdinaryInsertion_lift (Y : finiteHomTests.{u}) (j : (ClassicalIndex X)ᵒᵖ) :
    smallOrdinaryInsertion X Y j ≫ (ordinaryLiftAt X Y).hom = ordinaryClassInsertion X Y j := by
  unfold smallOrdinaryInsertion classicalSmallOrdinaryIso ordinaryClassInsertion
  rw [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ (ordinaryLiftAt X Y).inv ≫ (ordinaryLiftAt X Y).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]

private theorem smallOrdinaryInsertion_map {Y Z : finiteHomTests.{u}} (a : Y ⟶ Z)
    (j : (ClassicalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalTestMap X (Y := (underlyingTest Y).obj)
      (Z := (underlyingTest Z).obj) a.hom).app j) ≫ smallOrdinaryInsertion X Z j =
      smallOrdinaryInsertion X Y j ≫ liftTestTypes.map ((smallOrdinaryOnClasses X).map a) := by
  apply (cancel_mono (ordinaryLiftAt X Z).hom).1
  have h : liftTestTypes.map ((smallOrdinaryOnClasses X).map a) ≫ (ordinaryLiftAt X Z).hom =
      (ordinaryLiftAt X Y).hom ≫ (ordinaryOnClasses X).map a :=
    (ordinarySmallIso X).inv.naturality a
  rw [Category.assoc, Category.assoc (smallOrdinaryInsertion X Y j), h, ← Category.assoc (smallOrdinaryInsertion X Y j),
    smallOrdinaryInsertion_lift, smallOrdinaryInsertion_lift, ordinaryClassInsertion_map]

private theorem smallOrdinaryInsertion_original (Y : finiteHomTests.{u})
    (a : (OriginalIndex X)ᵒᵖ) :
    let T := underlyingTest Y
    liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X T.obj).hom.app a) ≫
        smallOrdinaryInsertion X Y ((classicalComparison X).op.obj a) ≫
        (ordinaryLiftAt X Y).hom ≫ (ordinaryColimitClasses X).hom.app Y ≫
        (proColimitReadback X).hom.app T ≫ (jointVertexIso X T).inv ≫
        (restrictedSourceIso X (jointLiftedInclusion X) T.obj).hom =
      chartedPostnikovRadial X T.obj T.property a ≫ (chartedPostnikovToSource X T.obj T.property).hom := by
  dsimp only
  rw [← Category.assoc (smallOrdinaryInsertion X Y _), smallOrdinaryInsertion_lift]
  exact ordinaryClassInsertion_original X Y a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
