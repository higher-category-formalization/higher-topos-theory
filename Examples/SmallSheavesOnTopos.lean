module

import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SmallSheavesOnTopos
import HigherToposTheory.Chapter7.SheafTopos
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sheaves on the ∞-topos of sheaves on the real line

Let `X` be the ∞-topos of sheaves of spaces on `ℝ`. A sheaf of small spaces on `X` is a functor
`Xᵒᵖ ⟶ S` which preserves small limits. Every such functor is representable, so passing to the
sheaves of small spaces a second time does not give a new ∞-topos. This is the first sentence of
HTT Remark 6.3.5.17.
-/

open CategoryTheory SSet Opposite HigherToposTheory
open HigherToposTheory.LargeUniverseToposSheaves
open scoped Simplicial

/-- The sheaves of small spaces on the ∞-topos `X` of sheaves on `ℝ` form an ∞-topos `Y`. The
sheaves of small spaces on `Y` are equivalent to `X`, and each of them is represented by an object
of `Y`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} ℝ) spaces.{0}
    let Y : SSet.{1} := smallSpaceSheaves.{0} X
    IsInfinityTopos.{0, 1} Y ∧
      (∃ e : X ⟶ (smallSpaceSheaves.{0} Y : SSet.{1}), categoricalEquivalences e) ∧
      ∀ F : (smallSpaceSheaves.{0} Y : SSet.{1}) _⦋0⦌, ∃ (y : Y _⦋0⦌)
        (h : IsLocallySmallQuasicategory.{0, 1} Y),
        Nonempty (HomotopyCategory.mk ((yonedaToSmallSheaves Y h).app (op ⦋0⦌) y) ≅
          HomotopyCategory.mk F) := by
  intro X Y
  have hX : IsInfinityTopos.{0, 1} X := isInfinityTopos_sheavesOfSpace (ULift.{1} ℝ)
  let : X.Quasicategory := hX.quasicategory
  have h₁ := categoricalEquivalences_yonedaToSmallSheaves hX
  have hY : IsInfinityTopos.{0, 1} Y := hX.of_categoricalEquivalences h₁
  have h₂ := categoricalEquivalences_yonedaToSmallSheaves hY
  refine ⟨hY, ⟨_, categoricalEquivalences.comp_mem _ _ h₁ h₂⟩, fun F ↦ ?_⟩
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    h₂).isEquivalence_mapHomotopyCategory
  obtain ⟨y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory (yonedaToSmallSheaves Y
    (isLocallySmallQuasicategory_of_isInfinityTopos hY))) (HomotopyCategory.mk F)
  exact ⟨HomotopyCategory.objEquiv y, _, ⟨e⟩⟩
