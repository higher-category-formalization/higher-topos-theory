module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointTestMappedEdge
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject

/-! Components of the projected joint source on strict truncated Kan tests. -/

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

private abbrev finiteKanTests : ObjectProperty KanCat.{u} := TruncatedTest

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

private abbrev proJointSource := (jointTestEquivalence X).choose
private abbrev proJointTests := jointApexTests X (proJointSource X)

private abbrev jointVertex (Y : finiteKanTests.{u}.FullSubcategory) :=
  (proJointTests X).app (op ⦋0⦌) (ULift.up (testVertex Y.obj Y.property))

private abbrev jointStrictMap {Y Z : finiteKanTests.{u}.FullSubcategory} (f : Y ⟶ Z) :
    spacesπ₀.obj (.mk (jointVertex X Y)) ⟶ spacesπ₀.obj (.mk (jointVertex X Z)) :=
  spacesπ₀.map (homMk ((edgeULiftUp (strictFiniteEdge f.hom Y.property Z.property)).map (proJointTests X)))

private abbrev jointChart (Y : finiteKanTests.{u}.FullSubcategory) :=
  restrictedCone X (jointLiftedInclusion X) Y.obj

private theorem jointVertex_eq (Y : finiteKanTests.{u}.FullSubcategory) :
    (jointChart X Y).app (op ⦋0⦌) (simplicialRightConeVertex (liftedJointIndex X)) = jointVertex X Y := by
  have h := (jointTestEquivalence X).choose_spec.choose_spec.choose_spec.2.2.2.2.1 Y.obj
  let E := functionSpaceVertexEquiv (simplicialRightCone (liftedJointIndex X)) spaces.{u + 1}
  let v := (proJointSource X).app (op ⦋0⦌) (ULift.up (spaces.ofKan Y.obj))
  change E.symm v = jointChart X Y at h
  change _ = (jointApexEval X).app (op ⦋0⦌) v
  rw [← h]
  exact ((congrArg ((jointApexEval X).app (op ⦋0⦌)) (E.apply_symm_apply v).symm).trans
    (evalAtVertex_app_functionSpaceVertexEquiv (E.symm v) _)).symm

private def jointVertexIso (Y : finiteKanTests.{u}.FullSubcategory) :=
  spacesπ₀.mapIso (asIso (apexCast (jointChart X Y)) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (jointVertex_eq X Y)))

private def jointClassicalComponent (Y : finiteKanTests.{u}.FullSubcategory) :=
  classicalRestrictedIso X (jointLiftedInclusion X) Y.obj ≪≫ jointVertexIso X Y

private theorem jointClassicalComponent_natural {Y Z : finiteKanTests.{u}.FullSubcategory}
    (f : Y ⟶ Z) :
    (actualClassicalColimitEvaluation X).map f.hom ≫ (jointClassicalComponent X Z).hom =
      (jointClassicalComponent X Y).hom ≫ jointStrictMap X f := by
  obtain ⟨H, _, ha, hπ⟩ :=
    (jointTestEquivalence X).choose_spec.choose_spec.choose_spec.2.2.2.2.2 f.hom Y.property Z.property
  let b := homEdge H (simplicialRightConeVertex (liftedJointIndex X))
  let a := (edgeULiftUp (strictFiniteEdge f.hom Y.property Z.property)).map (proJointTests X)
  have hb : b.ofEq (jointVertex_eq X Y) (jointVertex_eq X Z) = a :=
    Edge.ext (jointTestMappedEdge _ H ha).symm
  have he := LeanFormalizations.Quasicategories.homMk_ofEq b (jointVertex_eq X Y) (jointVertex_eq X Z)
  rw [hb] at he
  change _ ≫ (classicalRestrictedIso X _ Z.obj).hom ≫ (jointVertexIso X Z).hom =
    ((classicalRestrictedIso X _ Y.obj).hom ≫ (jointVertexIso X Y).hom) ≫ _
  rw [← Category.assoc]
  change (liftTestTypes.map (colimMap (actualClassicalTestMap X (kanTestToHomotopy.map f.hom))) ≫
      (classicalRestrictedIso X (jointLiftedInclusion X) Z.obj).hom) ≫ _ = _
  rw [hπ, Category.assoc, Category.assoc]
  apply congrArg (_ ≫ ·)
  change spacesπ₀.map (apexCast (jointChart X Y) ≫ homMk b ≫ inv (apexCast (jointChart X Z))) ≫
    spacesπ₀.map (apexCast (jointChart X Z) ≫ eqToHom (congrArg HomotopyCategory.mk (jointVertex_eq X Z))) =
    spacesπ₀.map (apexCast (jointChart X Y) ≫ eqToHom (congrArg HomotopyCategory.mk (jointVertex_eq X Y))) ≫
      spacesπ₀.map (homMk a)
  rw [← spacesπ₀.map_comp, ← spacesπ₀.map_comp, Category.assoc, Category.assoc,
    IsIso.inv_hom_id_assoc, Category.assoc, he]

/-- The action is the image under components of the literal projected edge.
The comparison with represented classes proves the functor laws. -/
private def jointSourceComponents : finiteKanTests.{u}.FullSubcategory ⥤ Type (u + 1) where
  obj Y := spacesπ₀.obj (.mk (jointVertex X Y))
  map f := jointStrictMap X f
  map_id Y := by
    apply (cancel_epi (jointClassicalComponent X Y).hom).1
    rw [← jointClassicalComponent_natural]
    change (actualClassicalColimitEvaluation X).map (𝟙 Y.obj) ≫ _ = _
    rw [(actualClassicalColimitEvaluation X).map_id, Category.id_comp, Category.comp_id]
  map_comp {Y Z W} f g := by
    apply (cancel_epi (jointClassicalComponent X Y).hom).1
    rw [← jointClassicalComponent_natural, ← Category.assoc, ← jointClassicalComponent_natural,
      Category.assoc, ← jointClassicalComponent_natural]
    exact (congrArg (· ≫ (jointClassicalComponent X W).hom)
      ((actualClassicalColimitEvaluation X).map_comp f.hom g.hom)).trans (Category.assoc _ _ _)

private def classicalProJointIso :
    finiteKanTests.{u}.ι ⋙ kanTestToHomotopy ⋙ classicalProEvaluation X ≅ jointSourceComponents X :=
  CategoryTheory.Functor.isoWhiskerLeft finiteKanTests.ι (classicalProEvaluationIso X).symm ≪≫
    NatIso.ofComponents (jointClassicalComponent X) (fun f ↦ jointClassicalComponent_natural X f)

/-- Every actual represented insertion is retained, including stages outside the affine presentation. -/
private theorem classicalProJointIso_leg (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (ClassicalIndex X)ᵒᵖ) :
    classicalProRadial X Y.obj a ≫ (classicalProJointIso X).hom.app Y =
      liftTestTypes.map (colimit.ι (actualClassicalRepresentedTests X Y.obj) a) ≫
        (jointClassicalComponent X Y).hom := by
  rw [← classicalProEvaluation_iso_inv_leg]
  change (_ ≫ (classicalProEvaluation_iso X Y.obj).inv) ≫
    (classicalProEvaluation_iso X Y.obj).hom ≫ (jointClassicalComponent X Y).hom = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]

private theorem classicalProJointIso_original (Y : finiteKanTests.{u}.FullSubcategory)
    (a : (OriginalIndex X)ᵒᵖ) :
    liftTestTypes.map ((actualClassicalRepresentedTestsRestriction X Y.obj).hom.app a) ≫
        classicalProRadial X Y.obj ((classicalComparison X).op.obj a) ≫
        (classicalProJointIso X).hom.app Y ≫ (jointVertexIso X Y).inv ≫
        (restrictedSourceIso X (jointLiftedInclusion X) Y.obj).hom =
      chartedPostnikovRadial X Y.obj Y.property a ≫ (chartedPostnikovToSource X Y.obj Y.property).hom := by
  rw [← Category.assoc (classicalProRadial X _ _), classicalProJointIso_leg]
  simp only [jointClassicalComponent, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact classicalRestrictedIso_leg X (jointLiftedInclusion X) Y.obj Y.property a

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
