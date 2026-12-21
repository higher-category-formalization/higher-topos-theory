module

import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.SmallUndercategoryFilteredColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

private abbrev OrderedPair := ULift.{1} Bool

private abbrev Ambient := nerve OrderedPair

private abbrev LiftedInterval := (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})

private def intervalIso : LiftedInterval ≅ (Δ[1] : SSet.{1}) :=
  LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋1⦌

private def intervalVertex (i : Fin 2) : LiftedInterval _⦋0⦌ :=
  intervalIso.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

private def arrowDiagram : LiftedInterval ⟶ Ambient :=
  intervalIso.hom ≫ SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (by decide : (ULift.up false : OrderedPair) ≤ ULift.up true)))

private def initialDiagram : (Δ[0] : SSet.{1}) ⟶ Ambient :=
  SSet.const (nerveEquiv.symm (ULift.up false : OrderedPair))

/-- The small indexing interval has two different image vertices in the
large ordered nerve. Its undercategory colimit projects to the colimit on the
original arrow, with the larger image vertex as apex. -/
example :
    ∃ q : LiftedInterval ⟶ simplicialUndercategory initialDiagram,
      q ≫ simplicialUndercategoryProjection initialDiagram = arrowDiagram ∧
      posetNerveEval (q ≫ simplicialUndercategoryProjection initialDiagram) (intervalVertex 0) = ULift.up false ∧
      posetNerveEval (q ≫ simplicialUndercategoryProjection initialDiagram) (intervalVertex 1) = ULift.up true ∧
      ∃ c : simplicialRightCone LiftedInterval ⟶ simplicialUndercategory initialDiagram,
        simplicialRightConeDiagram.app _ ≫ c = q ∧ IsColimitDiagram c ∧
        IsColimitDiagram (c ≫ simplicialUndercategoryProjection initialDiagram) ∧
        rightConeApex (c ≫ simplicialUndercategoryProjection initialDiagram) = ULift.up true := by
  let π := simplicialUndercategoryProjection initialDiagram
  have hInitial : LeanFormalizations.Quasicategories.IsInitial Ambient
      (nerveEquiv.symm (ULift.up false : OrderedPair)) :=
    (isInitial_nerve_iff_nonempty_isInitial (ULift.up false : OrderedPair)).2
      ⟨Limits.IsInitial.ofUniqueHom (fun y ↦ homOfLE (bot_le (a := y)))
        (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hProjection : trivialKanFibrations π :=
    (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).1 hInitial
  obtain ⟨sectionMap, hSection⟩ := exists_section_of_trivialKanFibrations hProjection
  let q := arrowDiagram ≫ sectionMap
  have hq : q ≫ π = arrowDiagram := by rw [Category.assoc, hSection, Category.comp_id]
  have hSource : posetNerveEval arrowDiagram (intervalVertex 0) = ULift.up false := rfl
  have hTarget : posetNerveEval arrowDiagram (intervalVertex 1) = ULift.up true := rfl
  have hI : IsKappaFiltered (Δ[1] : SSet.{0}) Cardinal.aleph0.{0} :=
    (isKappaFiltered_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  have hAmbient : HasKappaFilteredColimits Ambient Cardinal.aleph0.{0} :=
    ⟨inferInstance, Cardinal.isRegular_aleph0,
      fun _ p ↦ (hasSmallColimits_nerve_iff.2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)) _ p⟩
  have hSmall : HasKappaFilteredColimitsIn.{1, 0, 0} Ambient Cardinal.aleph0 :=
    hAmbient.toHasKappaFilteredColimitsIn
  have hSlice := hSmall.simplicialUndercategory initialDiagram
  obtain ⟨c, hc, hcColim⟩ := hSlice.2.2 hI q
  have hAmbientColim :=
    (isColimitDiagram_iff_simplicialUndercategoryProjection_of_isKappaFiltered initialDiagram hI c).1 hcColim
  refine ⟨q, hq, hq ▸ hSource, hq ▸ hTarget, c, hc, hcColim, hAmbientColim, ?_⟩
  have hApex := (isColimitDiagram_nerve_iff (c ≫ π)).1 hAmbientColim
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app LiftedInterval ≫ c ≫ π)))
    (rightConeApex (c ≫ π)) at hApex
  rw [← Category.assoc, hc, hq] at hApex
  exact le_antisymm le_top (hApex.1 ⟨intervalVertex 1, hTarget⟩)

end HigherToposTheory.Examples
