module

import all HigherToposTheory.Chapter7.ClassicalEtaleSmallOrdinaryTests
import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents

/-! Compare Type lifts with the actual value universe increase. -/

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

open HoyoisDegreeZero

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private abbrev liftedSmallOrdinary := smallOrdinaryOnClasses X ⋙ liftTestTypes

private def ordinaryLiftAt (Y : finiteHomTests.{u}) :
    (liftedSmallOrdinary X).obj Y ≅ (ordinaryOnClasses X).obj Y :=
  spacesComponentsLiftIso.app (.mk (((ordinarySections X).inverseImage ≫
    (ordinarySections X).pushforward).app (op ⦋0⦌) (spaces.ofKan (underlyingTest Y).obj)))

private theorem ordinaryLiftAt_strict {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    liftTestTypes.map (spacesπ₀.map (homMk ((spacesEdgeOfHom f.hom).map
      ((ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward)))) ≫
      (ordinaryLiftAt X (strictTestClass.obj Z)).hom =
    (ordinaryLiftAt X (strictTestClass.obj Y)).hom ≫
      testAction (liftTests (ordinaryEtaleTests X)) f := by
  have h := spacesComponentsLiftIso.hom.naturality (homMk ((spacesEdgeOfHom f.hom).map
    ((ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward)))
  simp only [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk] at h
  exact h

private def ordinarySmallIso : ordinaryOnClasses X ≅ liftedSmallOrdinary X :=
  (NatIso.ofComponents (F := liftedSmallOrdinary X) (G := ordinaryOnClasses X)
    (ordinaryLiftAt X) (by
      intro Y Z a
      obtain ⟨f, rfl⟩ := testClass_representative a
      rw [(shapeClass_strict X f).1, Functor.comp_map, smallOrdinary_strict]
      exact ordinaryLiftAt_strict X f)).symm

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
