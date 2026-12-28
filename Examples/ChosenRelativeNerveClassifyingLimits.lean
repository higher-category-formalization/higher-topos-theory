module

import HigherToposTheory.Chapter5.ChosenRelativeNerveClassifyingLimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import all Examples.CompactArrowPointComma

/-! The moving empty-to-point family on the walking-arrow site has a strict
covariant limit cone in its injectively fibrant model. The chosen classifier
retains the whole limit cone. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CategoryTheory.MorphismProperty
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let C := (Δ[1] : SSet.{1})
    let J := Discrete (ULift.{1, 0} (Fin 2))
    let p := pullback.snd pointedSpacesProjection baseChange
    let F : J ⥤ Over C := (Functor.const J).obj (Over.mk p)
    ∃ (G : J ⥤ Over C) (η : F ⟶ G),
      (∀ j, covariantHEquivalences C (η.app j)) ∧
      let Φ := (WithInitial.incl : J ⥤ WithInitial J).ran.obj G
      let Q := smallLeftFibrationDiagram (relativeNerveOverProjection Φ)
      IsLimitDiagram (chosenRelativeNerveClassifyingCone Q) := by
  intro C J p F
  obtain ⟨M, _, hLP, hCof, hW, _, hGen, L, hL, hTriv⟩ := exists_covariantModelCategory C
  let : ModelCategory (Over C) := M
  let : IsLocallyPresentable.{1} (Over C) := hLP
  let : IsSmall.{1} L := hL
  have hBoundary : (covariantBoundaryGenerators C).rlp = trivialFibrations (Over C) := by
    rw [← rlp_weakSaturation, ← hGen, cofibrations_rlp]
  have hAcyclic : L.rlp = fibrations (Over C) := by
    rw [← rlp_weakSaturation, ← hTriv, trivialCofibrations_rlp]
  obtain ⟨G⟩ := exists_injectiveFibrantReplacement hBoundary hAcyclic F
  have hG := (isCovariantInjectivelyFibrant_iff hCof hW G.diagram).2 G.fibrant
  let ι : J ⥤ WithInitial J := WithInitial.incl
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let : Mono (nerveMap ι) := mono_nerveMap ι (by intro a b h; injection h)
  let α := ι.ranCounit.app G.diagram
  have hΦ := leftFibrations_relativeNerveOverProjection α hG
  refine ⟨G.diagram, G.hom, fun j ↦ hW ▸ G.weakEquivalence j, ?_⟩
  exact isLimitDiagram_chosenRelativeNerveClassifyingCone
    (isCovariantHomotopyLimit_relativeNerveConeOfWithInitial_ran G.diagram hG) hΦ _
    (smallLeftFibration_classification _ hΦ)
