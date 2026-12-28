module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointProEvaluation
import all HigherToposTheory.Chapter7.ClassicalEtaleJointSourceEndpoints

/-! Evaluate the classical pro-object at the apex of the joint test colimit. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

/-- Fix the source used by the pro-evaluation before applying the colimit criterion. -/
private abbrev proTestCocone :=
  jointSourceCocone X (proJointSource X) jointTestsInclusion.{u}

private theorem proTestCocone_isColimit : IsColimitDiagram (proTestCocone X) :=
  jointSourceCocone_isColimit X (proJointSource X) _
    (jointTestEquivalence X).choose_spec.choose_spec.choose_spec.2.2.2.2.1

private abbrev proTestApex :=
  (functionSpaceVertexEquiv _ _).symm (colimitConeApex (proTestCocone X))

private theorem proTestApex_eq : proTestApex X = proJointTests X := by
  unfold proTestApex proTestCocone
  rw [jointSourceCocone_apex, Equiv.symm_apply_apply]

/-- Use the vertices and strict edges of the supplied diagram directly.
Equality with the joint projection supplies only the functor laws. -/
private def apexComponentsOnTests
    (A : jointUL.obj FinitePostnikovTests.{u} ⟶ spaces.{u + 1}) (h : A = proJointTests X) :
    finiteKanTests.{u}.FullSubcategory ⥤ Type (u + 1) where
  obj Y := spacesπ₀.obj (.mk (A.app (op ⦋0⦌) (ULift.up (testVertex Y.obj Y.property))))
  map {Y Z} f := spacesπ₀.map (homMk
    ((edgeULiftUp (strictFiniteEdge f.hom Y.property Z.property)).map A))
  map_id Y := by
    subst A
    exact (jointSourceComponents X).map_id Y
  map_comp f g := by
    subst A
    exact (jointSourceComponents X).map_comp f g

private theorem apexComponentsOnTests_eq
    (A : jointUL.obj FinitePostnikovTests.{u} ⟶ spaces.{u + 1}) (h : A = proJointTests X) :
    apexComponentsOnTests X A h = jointSourceComponents X := by
  subst A
  rfl

private abbrev proColimitComponents :=
  apexComponentsOnTests X (proTestApex X) (proTestApex_eq X)

private def proColimitReadback : proColimitComponents X ≅ jointSourceComponents X :=
  eqToIso (apexComponentsOnTests_eq X _ (proTestApex_eq X))

private def classicalProColimitIso :
    finiteKanTests.{u}.ι ⋙ kanTestToHomotopy ⋙ classicalProEvaluation X ≅ proColimitComponents X :=
  classicalProJointIso X ≪≫ (proColimitReadback X).symm

private theorem classicalProColimitIso_readback :
    classicalProColimitIso X ≪≫ proColimitReadback X = classicalProJointIso X := by
  simp [classicalProColimitIso]

private abbrev proApexInsertion (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (ClassicalIndex X)ᵒᵖ) :=
  classicalProRadial X Y.obj a ≫ (classicalProColimitIso X).hom.app Y

private theorem proApexInsertion_leg (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (ClassicalIndex X)ᵒᵖ) :
    proApexInsertion X Y a =
      liftTestTypes.map (colimit.ι (actualClassicalRepresentedTests X Y.obj) a) ≫
        (jointClassicalComponent X Y).hom ≫ (proColimitReadback X).inv.app Y := by
  unfold proApexInsertion classicalProColimitIso
  rw [Iso.trans_hom, NatTrans.comp_app, ← Category.assoc, classicalProJointIso_leg, Category.assoc]
  rfl

private theorem proApexInsertion_original (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X Y.obj).hom.app a) ≫
        proApexInsertion X Y ((classicalComparison X).op.obj a) ≫
        (proColimitReadback X).hom.app Y ≫ (jointVertexIso X Y).inv ≫
        (restrictedSourceIso X (jointLiftedInclusion X) Y.obj).hom =
      chartedPostnikovRadial X Y.obj Y.property a ≫ (chartedPostnikovToSource X Y.obj Y.property).hom := by
  unfold proApexInsertion
  rw [Category.assoc (classicalProRadial X _ _), ← Category.assoc ((classicalProColimitIso X).hom.app Y),
    ← NatTrans.comp_app, ← Iso.trans_hom, classicalProColimitIso_readback]
  exact classicalProJointIso_original X Y a

private theorem proApexInsertion_refinement (Y : finiteKanTests.{u}.FullSubcategory)
    {a b : (ClassicalIndex X)ᵒᵖ} (r : a ⟶ b) :
    liftTestTypes.map ((actualClassicalRepresentedTests X Y.obj).map r) ≫ proApexInsertion X Y b =
      proApexInsertion X Y a := by
  rw [proApexInsertion_leg, proApexInsertion_leg, ← Category.assoc, ← liftTestTypes.map_comp, colimit.w]

private theorem proTestCocone_leg (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (liftedJointIndex X) _⦋0⦌) :
    let v : (jointUL.obj FinitePostnikovTests.{u}) _⦋0⦌ := ULift.up (testVertex Y.obj Y.property)
    (colimitConeLeg (proTestCocone X ≫ evalAtVertex v spaces.{u + 1}) a).edge =
      (colimitConeLeg (source X Y.obj) ((jointLiftedInclusion X).app (op ⦋0⦌) a)).edge :=
  jointSourceCocone_leg X (proJointSource X) jointTestsInclusion _ Y.obj rfl
    ((jointTestEquivalence X).choose_spec.choose_spec.choose_spec.2.2.2.2.1 Y.obj) a

private theorem proApexInsertion_testMap {Y Z : finiteKanTests.{u}.FullSubcategory}
    (f : Y ⟶ Z) (j : (ClassicalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalTestMap X (kanTestToHomotopy.map f.hom)).app j) ≫
        proApexInsertion X Z j =
      proApexInsertion X Y j ≫ (proColimitComponents X).map f := by
  unfold proApexInsertion
  rw [← Category.assoc, classicalProRadial_testMap, Category.assoc, Category.assoc]
  exact congrArg (classicalProRadial X Y.obj j ≫ ·) ((classicalProColimitIso X).hom.naturality f)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
