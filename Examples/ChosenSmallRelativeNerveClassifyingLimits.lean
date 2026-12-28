module

import HigherToposTheory.Chapter5.ChosenSmallRelativeNerveClassifyingLimits
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import all Examples.CompactArrowPointComma

/-! The moving empty-to-point family gives a binary product cone. A small classifier
of the selected whole right Kan presentation recovers the same limit in small spaces. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CategoryTheory.MorphismProperty
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (baseChange)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let C := (Δ[1] : SSet.{1})
    let J := Discrete (ULift.{1, 0} (Fin 2))
    let W := WithInitial J
    let U := SSet.uliftFunctor.{2, 1}
    let p := pullback.snd pointedSpacesProjection baseChange
    let F : J ⥤ Over C := (Functor.const J).obj (Over.mk p)
    ∃ (G : J ⥤ Over C) (η : F ⟶ G),
      (∀ j, covariantHEquivalences C (η.app j)) ∧
      let Φ := (WithInitial.incl : J ⥤ W).ran.obj G
      ∀ (Q : C ⊗ nerve W ⟶ spaces.{0}),
        LeftFibrationCovariantZigzag (Over.mk (U.map (relativeNerveOverProjection Φ)))
          (Over.mk (pullback.snd pointedSpacesProjection (U.map Q ≫ spacesValueUniverseLift.{0}))) →
        IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone Q) := by
  intro C J W U p F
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
  let ι : J ⥤ W := WithInitial.incl
  let : ι.Full := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Full
  let : ι.Faithful := inferInstanceAs (WithInitial.incl : J ⥤ WithInitial J).Faithful
  let : Mono (nerveMap ι) := mono_nerveMap ι (by intro a b h; injection h)
  let α := ι.ranCounit.app G.diagram
  refine ⟨G.diagram, G.hom, fun j ↦ hW ▸ G.weakEquivalence j, ?_⟩
  intro Φ Q hQ
  exact isLimitDiagram_chosenSmallRelativeNerveClassifyingCone
    (isCovariantHomotopyLimit_relativeNerveConeOfWithInitial_ran G.diagram hG)
    (leftFibrations_relativeNerveOverProjection α hG) Q hQ
