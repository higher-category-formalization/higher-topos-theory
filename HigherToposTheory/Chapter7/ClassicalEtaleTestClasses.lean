module

import all HigherToposTheory.Chapter7.ClassicalEtaleFixedProTriangle
import all HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter4.FullSubcategoryFactorization

/-! Truncated Kan tests with their genuine homotopy classes of maps. -/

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

private abbrev testClassObject (Y : finiteKanTests.{u}.FullSubcategory) := testHom Y.obj

private abbrev finiteHomTests :=
  InducedCategory KanHomotopyCategory.{u} testClassObject

private abbrev includeHomTests : finiteHomTests.{u} ⥤ KanHomotopyCategory.{u} :=
  inducedFunctor testClassObject

private abbrev underlyingTest (Y : finiteHomTests.{u}) : finiteKanTests.{u}.FullSubcategory := Y

private def strictTestClass : finiteKanTests.{u}.FullSubcategory ⥤ finiteHomTests.{u} where
  obj Y := Y
  map f := InducedCategory.homMk (kanTestToHomotopy.map f.hom)
  map_id Y := InducedCategory.hom_ext (kanTestToHomotopy.map_id Y.obj)
  map_comp f g := InducedCategory.hom_ext (kanTestToHomotopy.map_comp f.hom g.hom)

private theorem testClass_representative {Y Z : finiteHomTests.{u}} (a : Y ⟶ Z) :
    ∃ f : underlyingTest Y ⟶ underlyingTest Z, strictTestClass.map f = a := by
  let : (underlyingTest Z).obj.obj.KanComplex := (underlyingTest Z).obj.property
  obtain ⟨f, hf⟩ := surjective_toKanHomotopyCategory_map
    (X := (underlyingTest Y).obj.obj) (Y := (underlyingTest Z).obj.obj) a.hom
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk f), InducedCategory.hom_ext hf⟩

private theorem strictFiniteEdge_class {Y Z : finiteKanTests.{u}.FullSubcategory}
    {f g : Y ⟶ Z} (h : strictTestClass.map f = strictTestClass.map g) :
    homMk (strictFiniteEdge f.hom Y.property Z.property) =
      homMk (strictFiniteEdge g.hom Y.property Z.property) := by
  let : Z.obj.obj.KanComplex := Z.obj.property
  have hh := congrArg includeHomTests.map h
  have hf : homMk (spacesEdgeOfHom f.hom) = homMk (spacesEdgeOfHom g.hom) :=
    (homMk_spacesEdgeOfHom_eq_iff_homotopy _ _).2
      ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 hh)
  let j := (finitelyTruncatedObjects spaces.{u}).ι
  let : FinitePostnikovTests.{u}.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  obtain ⟨ff⟩ : Nonempty (mapHomotopyCategory j).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary
  let := ff.faithful
  apply (mapHomotopyCategory j).map_injective
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  exact hf

private theorem testAction_class (F : liftedTestsIndex.{u} ⟶ spaces.{u + 1})
    {Y Z : finiteKanTests.{u}.FullSubcategory} {f g : Y ⟶ Z}
    (h : strictTestClass.map f = strictTestClass.map g) : testAction F f = testAction F g := by
  have he := congrArg (homotopyCategoryULiftUp.{u + 2} FinitePostnikovTests.{u}).map
    (strictFiniteEdge_class h)
  rw [homotopyCategoryULiftUp_map, homotopyCategoryULiftUp_map] at he
  have hm := congrArg (mapHomotopyCategory F).map he
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hm
  exact congrArg spacesπ₀.map hm

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
