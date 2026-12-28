module

import all HigherToposTheory.Chapter7.ClassicalEtaleCofiltered
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtaleProObject
import all HigherToposTheory.Chapter7.EtaleRefinementComponentHomotopies
import all HigherToposTheory.Chapter7.ClassicalEtaleRefinements
import all HigherToposTheory.Chapter1.LocalizedKanMaps

/-! Detect Boolean constants on the original étale refinement classes. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open EtaleSchemeComponents HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open SliceClassification

private abbrev boolTest := discreteKan Bool
private abbrev boolDiagram := connectedEtaleRepresentedTests movingBase boolTest
private abbrev boolAction (f : boolTest ⟶ boolTest) :=
  connectedClassicalTestMap movingBase (kanTestToHomotopy.map f)

private def boolZero : boolTest ⟶ boolTest :=
  discreteKanFunctor.map (TypeCat.ofHom (fun _ : Bool ↦ false))

private theorem stageFlip_ne (a : (OriginalIndex movingBase)ᵒᵖ) (x : boolDiagram.obj a) :
    (boolAction boolFlip).app a x ≠ x := by
  let b := strictStage movingBase a.unop
  let U := (connectedSplitComponents movingBase).obj b
  obtain ⟨z, _⟩ := realize_augmentation_zero_surjective movingBase b
    (Classical.arbitrary movingBase)
  let v : U _⦋0⦌ := ConnectedComponents.mk z
  change toKanHomotopyCategory.obj U ⟶ toKanHomotopyCategory.obj boolTest.obj at x
  obtain ⟨g, rfl⟩ := surjective_toKanHomotopyCategory_map (X := U) (Y := boolTest.obj) x
  intro h
  change toKanHomotopyCategory.map g ≫ toKanHomotopyCategory.map boolFlip.hom =
    toKanHomotopyCategory.map g at h
  rw [← toKanHomotopyCategory.map_comp] at h
  obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).mp h
  let e := homEdge H v
  have he : (!(g.app (op ⦋0⦌) v : Bool)) = (g.app (op ⦋0⦌) v : Bool) :=
    e.src_eq.symm.trans e.tgt_eq
  exact Bool.not_ne_self _ he

private theorem insertionFlip_ne (a : (OriginalIndex movingBase)ᵒᵖ) (x : boolDiagram.obj a) :
    colimit.ι boolDiagram a ((boolAction boolFlip).app a x) ≠ colimit.ι boolDiagram a x := by
  let := originalIndex_isCofiltered movingBase
  intro h
  obtain ⟨b, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (colimit.isColimit boolDiagram) (i := a) _ _).mp h
  exact stageFlip_ne b (boolDiagram.map f x)
    ((ConcreteCategory.congr_hom ((boolAction boolFlip).naturality f) x).trans hf)

private abbrev boolLeg (a : (OriginalIndex movingBase)ᵒᵖ) :=
  liftTestTypes.map (colimit.ι boolDiagram a) ≫ (connectedSourceIso movingBase boolTest).hom

private theorem boolLeg_action (a : (OriginalIndex movingBase)ᵒᵖ) (x : boolDiagram.obj a)
    (f : boolTest ⟶ boolTest) :
    sourceApexMap movingBase f (boolLeg a (ULift.up x)) =
      boolLeg a (ULift.up ((boolAction f).app a x)) :=
  by
    have h : liftTestTypes.map ((boolAction f).app a) ≫ boolLeg a =
        boolLeg a ≫ sourceApexMap movingBase f := connectedSourceIso_coefficient movingBase f a
    rw [← types_comp_apply, ← h]
    rfl

private theorem boolLeg_flip_ne (a : (OriginalIndex movingBase)ᵒᵖ) (x : boolDiagram.obj a) :
    sourceApexMap movingBase boolFlip (boolLeg a (ULift.up x)) ≠ boolLeg a (ULift.up x) := by
  rw [boolLeg_action]
  intro h
  have he := (connectedSourceIso movingBase boolTest).toEquiv.injective h
  exact insertionFlip_ne a x (congrArg ULift.down he)

private theorem flip_zero : boolFlip ≫ boolZero = boolZero := by
  unfold boolFlip boolZero
  rw [← discreteKanFunctor.map_comp]
  rfl

private theorem flip_flip : boolFlip ≫ boolFlip = 𝟙 boolTest := by
  unfold boolFlip
  rw [← discreteKanFunctor.map_comp]
  have h : TypeCat.ofHom Bool.not ≫ TypeCat.ofHom Bool.not = 𝟙 Bool := by
    ext x
    cases x <;> rfl
  rw [h, discreteKanFunctor.map_id]
  rfl

private theorem boolLeg_noncommuting (a : (OriginalIndex movingBase)ᵒᵖ) (x : boolDiagram.obj a) :
    let s := sourceApexMap movingBase boolFlip
    let p := sourceApexMap movingBase boolZero
    let v := boolLeg a (ULift.up x)
    s (p v) ≠ p (s v) := by
  dsimp only
  rw [boolLeg_action a x boolZero, boolLeg_action a x boolFlip, boolLeg_action a _ boolZero]
  have h : (boolAction boolZero).app a ((boolAction boolFlip).app a x) =
      (boolAction boolZero).app a x := by
    change (x ≫ kanTestToHomotopy.map boolFlip) ≫ kanTestToHomotopy.map boolZero =
      x ≫ kanTestToHomotopy.map boolZero
    rw [Category.assoc, ← kanTestToHomotopy.map_comp, flip_zero]
  rw [h]
  exact boolLeg_flip_ne a _

private def falseClass (a : (OriginalIndex movingBase)ᵒᵖ) : boolDiagram.obj a :=
  toKanHomotopyCategory.map (SSet.const (Y := boolTest.obj) false :
    (connectedSplitComponents movingBase).obj (strictStage movingBase a.unop) ⟶ boolTest.obj)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
