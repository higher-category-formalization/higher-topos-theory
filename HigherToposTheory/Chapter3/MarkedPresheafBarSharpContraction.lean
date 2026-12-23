module

public import HigherToposTheory.Chapter3.MarkedPresheafComponents
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedPresheafComponents

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Insert the indicated vertex into the sharp marked interval parameter. -/
def sharpIntervalVertex (X : MarkedSSet.{u}) (i : Fin 2) :
    X ⟶ sharp.obj (Δ[1] : SSet.{u}) ⊗ X :=
  lift ⟨SSet.const (SSet.yonedaEquiv (stdSimplex.δ i.rev)), fun _ ↦ (sharp.obj Δ[1]).const_mem _⟩ (𝟙 _)

/-- A strict section and a sharp marked interval contraction exhibit an
absolute Cartesian equivalence in the actual marked model category. -/
theorem absoluteCartesianEquivalences_of_sharpInterval_contraction
    [ModelCategory MarkedSSet.{u}]
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {X Y : MarkedSSet.{u}} (p : X ⟶ Y) (s : Y ⟶ X) (h : s ≫ p = 𝟙 Y)
    (K : sharp.obj (Δ[1] : SSet.{u}) ⊗ X ⟶ X)
    (h₀ : sharpIntervalVertex X 0 ≫ K = p ≫ s)
    (h₁ : sharpIntervalVertex X 1 ≫ K = 𝟙 X) :
    absoluteCartesianEquivalences p := by
  let W := weakEquivalences MarkedSSet.{u}
  let L := W.Q
  let r := snd (sharp.obj (Δ[1] : SSet.{u})) X
  have hw : W r := by
    change weakEquivalences MarkedSSet.{u} r
    rw [hW]
    exact MarkedSimplicialPresheafDiagram.absoluteCartesianEquivalences_snd_sharpInterval X
  let : IsIso (L.map r) := Localization.inverts L W r hw
  have he : L.map (sharpIntervalVertex X 0) = L.map (sharpIntervalVertex X 1) := by
    apply (cancel_mono (L.map r)).1
    rw [← L.map_comp, ← L.map_comp]
    have z₀ : sharpIntervalVertex X 0 ≫ r = 𝟙 X := lift_snd _ _
    have z₁ : sharpIntervalVertex X 1 ≫ r = 𝟙 X := lift_snd _ _
    exact congrArg L.map (z₀.trans z₁.symm)
  have hps : L.map p ≫ L.map s = 𝟙 (L.obj X) := by
    rw [← L.map_comp, ← h₀, L.map_comp, he, ← L.map_comp, h₁, L.map_id]
  have hsp : L.map s ≫ L.map p = 𝟙 (L.obj Y) := by rw [← L.map_comp, h, L.map_id]
  have hp : IsIso (L.map p) := ⟨⟨L.map s, hps, hsp⟩⟩
  exact hW ▸ (weakEquivalence_iff p).1 ((weakEquivalence_iff_localization_isIso p).2 hp)

end

end HigherToposTheory.MarkedSSet
