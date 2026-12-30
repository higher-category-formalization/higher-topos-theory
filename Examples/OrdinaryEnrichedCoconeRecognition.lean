module

import all HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
The walking arrow selects one of two points. Its terminal cocone becomes
a cocone in the raised bifibrant enrichment without changing this selection.
-/

open CategoryTheory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.DiscreteIndex
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance fixtureModel : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) fixtureEnrichment : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private def arrow (b : Bool) : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (leg b)

private def terminalVertex : IsTerminal (1 : Fin 2) :=
  IsTerminal.ofUniqueHom (fun _ ↦ homOfLE (Fin.le_last _)) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem arrowBifibrant (b : Bool) (i : Fin 2) : IsCofibrant ((arrow b).obj i) ∧ IsFibrant ((arrow b).obj i) := by
  constructor
  · rw [isCofibrant_iff, modelCategoryQuillen.cofibration_iff]
    infer_instance
  · fin_cases i
    · exact (inferInstance : IsFibrant Point)
    · exact (inferInstance : IsFibrant Two)

private abbrev cone (b : Bool) := pointwiseBifibrantCocone (arrowBifibrant b)
  (coconeOfDiagramTerminal terminalVertex (arrow b)) (arrowBifibrant b 1)

private theorem movingNerve (b : Bool) :
    simplicialRightConeFunctor.map (indexNerveIso.{0,1} (Fin 2)).hom ≫
      (bifibrantCocone (cone b)).nerve = bifibrantCoconeNerve (cone b) ∧
    ((cone b).ι.app 0).hom = leg b ∧ (cone b).pt.obj = Two :=
  ⟨bifibrantCocone_nerve _, rfl, rfl⟩

private theorem distinctLegs : ((cone false).ι.app 0).hom ≠ ((cone true).ι.app 0).hom := by
  change leg false ≠ leg true
  exact fun h ↦ Bool.false_ne_true (ConcreteCategory.congr_hom
    (NatTrans.congr_app h (.op ⦋0⦌)) PUnit.unit)
