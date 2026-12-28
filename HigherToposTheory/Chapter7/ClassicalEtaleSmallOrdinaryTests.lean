module

import all HigherToposTheory.Chapter7.ClassicalEtaleTestClassActions
import HigherToposTheory.Chapter7.SpacesPointClasses

/-! Evaluate the literal ordinary shape on the original small Kan tests. -/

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

private abbrev smallTestObject (Y : finiteHomTests.{u}) :=
  HomotopyCategory.mk (spaces.ofKan (underlyingTest Y).obj)

private def smallTestMap {Y Z : finiteHomTests.{u}} (a : Y ⟶ Z) :
    smallTestObject Y ⟶ smallTestObject Z :=
  homMk (spacesEdgeOfHom (testClass_representative a).choose.hom)

private theorem smallTestMap_strict {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    smallTestMap (strictTestClass.map f) = homMk (spacesEdgeOfHom f.hom) := by
  let j := (finitelyTruncatedObjects spaces.{u}).ι
  have h := congrArg (mapHomotopyCategory j).map
    (strictFiniteEdge_class (testClass_representative (strictTestClass.map f)).choose_spec)
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
  exact h

private def smallTestsInSpaces : finiteHomTests.{u} ⥤ spaces.{u}.HomotopyCategory where
  obj := smallTestObject
  map a := smallTestMap a
  map_id Y := by
    change smallTestMap (𝟙 (strictTestClass.obj (underlyingTest Y))) = _
    rw [← strictTestClass.map_id, smallTestMap_strict]
    exact homMk_spacesEdgeOfHom_id (underlyingTest Y).obj
  map_comp {Y Z W} a b := by
    obtain ⟨f, rfl⟩ := testClass_representative a
    obtain ⟨g, rfl⟩ := testClass_representative b
    rw [← strictTestClass.map_comp, smallTestMap_strict, smallTestMap_strict, smallTestMap_strict]
    exact homMk_spacesEdgeOfHom_comp f.hom g.hom

variable (X : Scheme.{u})

private abbrev smallOrdinaryOnClasses :=
  smallTestsInSpaces.{u} ⋙
    mapHomotopyCategory ((ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward) ⋙
      spacesπ₀.{u}

private theorem smallOrdinary_strict {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    (smallOrdinaryOnClasses X).map (strictTestClass.map f) =
      spacesπ₀.map (homMk ((spacesEdgeOfHom f.hom).map
        ((ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward))) := by
  simp only [smallOrdinaryOnClasses, Functor.comp_map]
  rw [show smallTestsInSpaces.map (strictTestClass.map f) = _ from smallTestMap_strict f,
    mapHomotopyCategory_map_homMk]

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
