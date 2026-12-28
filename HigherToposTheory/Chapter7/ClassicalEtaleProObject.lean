module

import HigherToposTheory.Chapter7.ClassicalEtaleCofiltered
public import HigherToposTheory.Chapter7.ClassicalEtaleRepresentedTests
import all HigherToposTheory.Chapter7.ClassicalEtaleRepresentedTests
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Indization.Category

/-! The ordinary pro-object of actual étale scheme component homotopy types. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

noncomputable section

public abbrev ClassicalProDual := ULiftHom.{u + 1} (KanHomotopyCategory.{u}ᵒᵖ)

variable (X : Scheme.{u})

private abbrev ClassicalIndIndex := ULiftHom.{u + 1} ((ClassicalIndex X)ᵒᵖ)

private abbrev classicalIndDiagram : ClassicalIndIndex X ⥤ ClassicalProDual.{u} :=
  ULiftHom.down ⋙ (classicalSchemesInHomotopyCategory X).op ⋙ ULiftHom.up

private abbrev classicalProPresheaf : ClassicalProDual.{u}ᵒᵖ ⥤ Type (u + 1) :=
  colimit (classicalIndDiagram X ⋙ yoneda)

private theorem classicalProPresheaf_isIndObject [IsLocallyNoetherian X] :
    CategoryTheory.Limits.IsIndObject (classicalProPresheaf X) := by
  let := classicalIndex_isCofiltered X
  let : CategoryTheory.IsFiltered ((ClassicalIndex X)ᵒᵖ) := inferInstance
  let : CategoryTheory.IsFiltered (ClassicalIndIndex X) := CategoryTheory.IsFiltered.of_equivalence ULiftHom.equiv
  exact ⟨⟨IndObjectPresentation.ofCocone _ (colimit.isColimit (classicalIndDiagram X ⋙ yoneda))⟩⟩

/-- The ordinary Artin–Mazur pro-object, in the opposite of the ind-category of
the opposite homotopy category. Only the Hom universes are lifted. -/
public def classicalProObject [IsLocallyNoetherian X] : (Ind ClassicalProDual.{u})ᵒᵖ :=
  op ((Ind.equivalence ClassicalProDual.{u}).inverse.obj
    ⟨classicalProPresheaf X, classicalProPresheaf_isIndObject X⟩)

private def classicalProObject_inclusion [IsLocallyNoetherian X] :
    (Ind.inclusion ClassicalProDual.{u}).obj (classicalProObject X).unop ≅
      classicalProPresheaf X :=
  (ObjectProperty.ι _).mapIso ((Ind.equivalence ClassicalProDual.{u}).counitIso.app _)

public abbrev classicalProTest : KanHomotopyCategory.{u} ⥤ ClassicalProDual.{u}ᵒᵖ :=
  (ULiftHom.up : KanHomotopyCategory.{u}ᵒᵖ ⥤ ClassicalProDual.{u}).rightOp

public abbrev classicalProEvaluation [IsLocallyNoetherian X] :
    KanHomotopyCategory.{u} ⥤ Type (u + 1) :=
  classicalProTest ⋙ (Ind.inclusion ClassicalProDual.{u}).obj (classicalProObject X).unop

set_option backward.isDefEq.respectTransparency false in
private def classicalDiagramEvaluation (B : KanHomotopyCategory.{u}) :
    (ULiftHom.up : (ClassicalIndex X)ᵒᵖ ⥤ ClassicalIndIndex X) ⋙
        (classicalIndDiagram X ⋙ yoneda) ⋙
          (evaluation ClassicalProDual.{u}ᵒᵖ (Type (u + 1))).obj (classicalProTest.obj B) ≅
      ((classicalSchemesInHomotopyCategory X).op ⋙ yoneda.obj B) ⋙
        CategoryTheory.uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents
    (fun _ => (Equiv.ulift.trans (Quiver.Hom.opEquiv.symm.trans Equiv.ulift.symm)).toIso)
    (fun _ => by ext x; rfl)

/-- Evaluation is the original colimit of classes represented by the actual
classical component types. -/
public def classicalProEvaluation_iso [IsLocallyNoetherian X] (Y : KanCat.{u}) :
    (classicalProEvaluation X).obj (toKanHomotopyCategory.obj Y.obj) ≅
      ULift.{u + 1} (colimit (actualClassicalRepresentedTests X Y)) :=
  let B := toKanHomotopyCategory.obj Y.obj
  let S := (evaluation ClassicalProDual.{u}ᵒᵖ (Type (u + 1))).obj (classicalProTest.obj B)
  let : (ULiftHom.up : (ClassicalIndex X)ᵒᵖ ⥤ ClassicalIndIndex X).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_functor
  (S.mapIso (classicalProObject_inclusion X)) ≪≫
    colimitObjIsoColimitCompEvaluation (classicalIndDiagram X ⋙ yoneda) (classicalProTest.obj B) ≪≫
    (Functor.Final.colimitIso (ULiftHom.up : (ClassicalIndex X)ᵒᵖ ⥤ ClassicalIndIndex X)
      ((classicalIndDiagram X ⋙ yoneda) ⋙ S)).symm ≪≫
    HasColimit.isoOfNatIso (classicalDiagramEvaluation X B) ≪≫
    (preservesColimitIso CategoryTheory.uliftFunctor.{u + 1, u}
      (actualClassicalRepresentedTests X Y)).symm

public abbrev testHom (Y : KanCat.{u}) := toKanHomotopyCategory.obj Y.obj

public def actualClassicalTestMap {Y Z : KanCat.{u}} (f : testHom Y ⟶ testHom Z) :
    actualClassicalRepresentedTests X Y ⟶ actualClassicalRepresentedTests X Z :=
  Functor.whiskerLeft (classicalSchemesInHomotopyCategory X).op (yoneda.map f)

public def connectedClassicalTestMap {Y Z : KanCat.{u}} (f : testHom Y ⟶ testHom Z) :
    connectedEtaleRepresentedTests X Y ⟶ connectedEtaleRepresentedTests X Z :=
  Functor.whiskerLeft (EtaleSchemeComponents.schemeComponentsOnRefinementClasses X).op (yoneda.map f)

set_option backward.isDefEq.respectTransparency false in
public theorem actualClassicalRepresentedTestsRestriction_testMap [IsLocallyNoetherian X]
    {Y Z : KanCat.{u}} (f : testHom Y ⟶ testHom Z) :
    connectedClassicalTestMap X f ≫ (actualClassicalRepresentedTestsRestriction X Z).hom =
      (actualClassicalRepresentedTestsRestriction X Y).hom ≫
        Functor.whiskerLeft (classicalComparison X).op (actualClassicalTestMap X f) := by
  ext a c
  exact (Category.assoc _ c f).symm

set_option backward.isDefEq.respectTransparency false in
/-- The original initial comparison commutes with postcomposition by any map
of the represented test homotopy types. -/
public theorem connectedToActualClassicalColimit_testMap [IsLocallyNoetherian X]
    {Y Z : KanCat.{u}} (f : testHom Y ⟶ testHom Z) :
    colimMap (connectedClassicalTestMap X f) ≫ (connectedToActualClassicalColimit X Z).hom =
      (connectedToActualClassicalColimit X Y).hom ≫ colimMap (actualClassicalTestMap X f) := by
  apply colimit.hom_ext
  intro a
  rw [ι_colimMap_assoc, connectedToActualClassicalColimit_leg,
    ← Category.assoc (colimit.ι (connectedEtaleRepresentedTests X Y) a),
    connectedToActualClassicalColimit_leg, Category.assoc, ι_colimMap, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ colimit.ι (actualClassicalRepresentedTests X Z)
    ((classicalComparison X).op.obj a))
      (NatTrans.congr_app (actualClassicalRepresentedTestsRestriction_testMap X f) a)

public abbrev liftTestTypes := CategoryTheory.uliftFunctor.{u + 1, u}

public def classicalProRadial [IsLocallyNoetherian X] (Y : KanCat.{u})
    (a : (ClassicalIndex X)ᵒᵖ) :
    ULift.{u + 1} ((actualClassicalRepresentedTests X Y).obj a) ⟶
      (classicalProEvaluation X).obj (testHom Y) :=
  (classicalDiagramEvaluation X (testHom Y)).inv.app a ≫
    (colimit.ι (classicalIndDiagram X ⋙ yoneda) (ULiftHom.up.obj a)).app
      (classicalProTest.obj (testHom Y)) ≫
    (classicalProObject_inclusion X).inv.app (classicalProTest.obj (testHom Y))

set_option backward.isDefEq.respectTransparency false in
/-- Read the pro-object evaluation on the same original represented colimit
inclusion, before any comparison of its target. -/
public theorem classicalProEvaluation_iso_inv_leg [IsLocallyNoetherian X] (Y : KanCat.{u})
    (a : (ClassicalIndex X)ᵒᵖ) :
    liftTestTypes.map (colimit.ι (actualClassicalRepresentedTests X Y) a) ≫
      (classicalProEvaluation_iso X Y).inv = classicalProRadial X Y a := by
  simp only [classicalProEvaluation_iso, classicalProRadial, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    ι_preservesColimitIso_hom_assoc, HasColimit.ι_isoOfNatIso_inv_assoc,
    Functor.Final.ι_colimitIso_hom_assoc, colimitObjIsoColimitCompEvaluation_ι_inv_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
public theorem classicalProRadial_testMap [IsLocallyNoetherian X] {Y Z : KanCat.{u}}
    (f : testHom Y ⟶ testHom Z) (a : (ClassicalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalTestMap X f).app a) ≫ classicalProRadial X Z a =
      classicalProRadial X Y a ≫ (classicalProEvaluation X).map f := by
  let g := classicalProTest.map f
  let d := colimit.ι (classicalIndDiagram X ⋙ yoneda) (ULiftHom.up.obj a)
  let e := (classicalProObject_inclusion X).inv
  have h := e.naturality g
  have hd := d.naturality g
  change _ ≫ _ ≫ d.app _ ≫ e.app _ = (_ ≫ d.app _ ≫ e.app _) ≫
    ((Ind.inclusion ClassicalProDual.{u}).obj (classicalProObject X).unop).map g
  simp only [Category.assoc]
  rw [← h, ← reassoc_of% hd, ← Category.assoc, ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation of the ordinary pro-object commutes with the original
postcomposition maps of represented tests. -/
public theorem classicalProEvaluation_iso_testMap [IsLocallyNoetherian X] {Y Z : KanCat.{u}}
    (f : testHom Y ⟶ testHom Z) :
    liftTestTypes.map (colimMap (actualClassicalTestMap X f)) ≫ (classicalProEvaluation_iso X Z).inv =
      (classicalProEvaluation_iso X Y).inv ≫ (classicalProEvaluation X).map f := by
  apply (isColimitOfPreserves liftTestTypes (colimit.isColimit
    (actualClassicalRepresentedTests X Y))).hom_ext
  intro a
  change liftTestTypes.map (colimit.ι (actualClassicalRepresentedTests X Y) a) ≫ _ =
    liftTestTypes.map (colimit.ι (actualClassicalRepresentedTests X Y) a) ≫ _
  rw [← Category.assoc, ← liftTestTypes.map_comp, ι_colimMap, liftTestTypes.map_comp,
    Category.assoc, classicalProEvaluation_iso_inv_leg, ← Category.assoc,
    classicalProEvaluation_iso_inv_leg]
  exact classicalProRadial_testMap X f a

public abbrev kanTestToHomotopy : KanCat.{u} ⥤ KanHomotopyCategory.{u} :=
  ObjectProperty.ι _ ⋙ toKanHomotopyCategory

set_option backward.isDefEq.respectTransparency false in
public def actualClassicalColimitEvaluation [IsLocallyNoetherian X] :
    KanCat.{u} ⥤ Type (u + 1) where
  obj Y := ULift.{u + 1} (colimit (actualClassicalRepresentedTests X Y))
  map f := liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f)))
  map_id Y := by
    rw [kanTestToHomotopy.map_id]
    change liftTestTypes.map _ = 𝟙 (liftTestTypes.obj _)
    rw [← liftTestTypes.map_id]
    congr 1
    apply colimit.hom_ext
    intro a
    simp [actualClassicalTestMap]
    exact Category.id_comp (colimit.ι (actualClassicalRepresentedTests X Y) a)
  map_comp f g := by
    rw [kanTestToHomotopy.map_comp, ← liftTestTypes.map_comp]
    congr 1
    apply colimit.hom_ext
    intro a
    simp only [ι_colimMap, ι_colimMap_assoc, actualClassicalTestMap, Functor.whiskerLeft_app,
      yoneda.map_comp, NatTrans.comp_app, Category.assoc]

/-- The pro-object and actual classical corepresentable evaluations agree
naturally on the original Kan test maps, hence also on finitely truncated tests. -/
public def classicalProEvaluationIso [IsLocallyNoetherian X] :
    actualClassicalColimitEvaluation X ≅ kanTestToHomotopy ⋙ classicalProEvaluation X :=
  NatIso.ofComponents (fun Y => (classicalProEvaluation_iso X Y).symm)
    (fun f => classicalProEvaluation_iso_testMap X (kanTestToHomotopy.map f))

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
