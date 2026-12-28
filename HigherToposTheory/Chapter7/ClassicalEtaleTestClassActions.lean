module

import all HigherToposTheory.Chapter7.ClassicalEtaleTestClasses

/-! Evaluate the three fixed diagrams on representatives of truncated Kan classes. -/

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

private abbrev classAction (F : liftedTestsIndex.{u} ⟶ spaces.{u + 1})
    {Y Z : finiteHomTests.{u}} (a : Y ⟶ Z) :=
  testAction F (testClass_representative a).choose

private theorem classAction_strict (F : liftedTestsIndex.{u} ⟶ spaces.{u + 1})
    {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    classAction F (strictTestClass.map f) = testAction F f :=
  testAction_class F (testClass_representative (strictTestClass.map f)).choose_spec

private abbrev strictComponentsAt (F : liftedTestsIndex.{u} ⟶ spaces.{u + 1})
    (Y : finiteKanTests.{u}.FullSubcategory) :=
  spacesπ₀.obj (.mk (F.app (op ⦋0⦌) (testPoint Y)))

private def componentsOnClasses (F : liftedTestsIndex.{u} ⟶ spaces.{u + 1})
    (hi : ∀ Y : finiteKanTests.{u}.FullSubcategory, testAction F (𝟙 Y) = 𝟙 _)
    (hc : ∀ {Y Z W : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) (g : Z ⟶ W),
      testAction F (f ≫ g) = testAction F f ≫ testAction F g) :
    finiteHomTests.{u} ⥤ Type (u + 1) where
  obj Y := strictComponentsAt F (underlyingTest Y)
  map a := classAction F a
  map_id Y := by
    change classAction F (𝟙 (strictTestClass.obj (underlyingTest Y))) = _
    rw [← strictTestClass.map_id, classAction_strict, hi]
  map_comp {Y Z W} a b := by
    obtain ⟨f, rfl⟩ := testClass_representative a
    obtain ⟨g, rfl⟩ := testClass_representative b
    rw [← strictTestClass.map_comp, classAction_strict, classAction_strict, classAction_strict, hc]

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private abbrev classicalOnClasses := includeHomTests.{u} ⋙ classicalProEvaluation X

private abbrev ordinaryOnClasses :=
  componentsOnClasses (liftTests (ordinaryEtaleTests X))
    (ordinaryTestComponents X).map_id (fun f g ↦ (ordinaryTestComponents X).map_comp f g)

private abbrev postnikovOnClasses :=
  componentsOnClasses (liftTests (coherentPostnikovTests X))
    (postnikovTestComponents X).map_id (fun f g ↦ (postnikovTestComponents X).map_comp f g)

private abbrev colimitOnClasses :=
  componentsOnClasses (proTestApex X)
    (proColimitComponents X).map_id (fun f g ↦ (proColimitComponents X).map_comp f g)

private theorem shapeClass_strict {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    (ordinaryOnClasses X).map (strictTestClass.map f) = testAction (liftTests (ordinaryEtaleTests X)) f ∧
    (postnikovOnClasses X).map (strictTestClass.map f) = testAction (liftTests (coherentPostnikovTests X)) f ∧
    (colimitOnClasses X).map (strictTestClass.map f) = testAction (proTestApex X) f :=
  ⟨classAction_strict _ f, classAction_strict _ f, classAction_strict _ f⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
