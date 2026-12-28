module

import all HigherToposTheory.Chapter7.ClassicalEtaleFixedShapeApex

/-! Components of a comparison at the fixed classical colimit, with literal strict maps. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open SliceClassification HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false


private abbrev liftedTestsIndex := jointUL.obj FinitePostnikovTests.{u}

private abbrev testPoint (Y : finiteKanTests.{u}.FullSubcategory) : liftedTestsIndex.{u} _⦋0⦌ :=
  ULift.up (testVertex Y.obj Y.property)

private abbrev testAction (F : liftedTestsIndex.{u} ⟶ spaces.{u + 1})
    {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :=
  spacesπ₀.map (homMk ((edgeULiftUp (strictFiniteEdge f.hom Y.property Z.property)).map F))

private def testValueIso {F G : liftedTestsIndex.{u} ⟶ spaces.{u + 1}}
    (a : functorHomotopyObj F ≅ functorHomotopyObj G) (Y : finiteKanTests.{u}.FullSubcategory) :
    spacesπ₀.obj (.mk (F.app (op ⦋0⦌) (testPoint Y))) ≅
      spacesπ₀.obj (.mk (G.app (op ⦋0⦌) (testPoint Y))) := by
  have : IsIso (stageValueHom a.hom (testPoint Y)) := by
    unfold stageValueHom
    infer_instance
  exact spacesπ₀.mapIso (asIso (stageValueHom a.hom (testPoint Y)))

private theorem testValueIso_natural {F G : liftedTestsIndex.{u} ⟶ spaces.{u + 1}}
    (a : functorHomotopyObj F ≅ functorHomotopyObj G)
    {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    testAction F f ≫ (testValueIso a Z).hom = (testValueIso a Y).hom ≫ testAction G f := by
  let : liftedTestsIndex.{u}.Quasicategory := (quasicategory_ulift_iff _).2
    (PointwiseKanExtension.quasicategory_fullSubcategory _)
  have h := (baseComponentsNatTrans a.hom).naturality
    (homMk (edgeULiftUp (strictFiniteEdge f.hom Y.property Z.property)))
  rw [Functor.comp_map, Functor.comp_map, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h
  exact h

variable (X : Scheme.{u}) [IsLocallyNoetherian X]
    {F : liftedTestsIndex.{u} ⟶ spaces.{u + 1}}
    (a : functorHomotopyObj F ≅ functorHomotopyObj (proTestApex X))

private theorem fixedTestAction_natural {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    testAction F f ≫ (testValueIso a Z).hom =
      (testValueIso a Y).hom ≫ (proColimitComponents X).map f :=
  testValueIso_natural a f

private def fixedTestComponents : finiteKanTests.{u}.FullSubcategory ⥤ Type (u + 1) where
  obj Y := spacesπ₀.obj (.mk (F.app (op ⦋0⦌) (testPoint Y)))
  map f := testAction F f
  map_id Y := by
    apply (cancel_mono (testValueIso a Y).hom).1
    rw [fixedTestAction_natural X a, (proColimitComponents X).map_id]
    exact (Category.comp_id (testValueIso a Y).hom).trans (Category.id_comp _).symm
  map_comp {Y Z W} f g := by
    apply (cancel_mono (testValueIso a W).hom).1
    rw [fixedTestAction_natural X a, (proColimitComponents X).map_comp, Category.assoc (testAction F f),
      fixedTestAction_natural X a, ← Category.assoc (testAction F f), fixedTestAction_natural X a, Category.assoc]

private def fixedTestComparison : fixedTestComponents X a ≅ proColimitComponents X :=
  NatIso.ofComponents (testValueIso a) (fun f ↦ fixedTestAction_natural X a f)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
