module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceShape

/-! The shapes of the slices over finite discrete spaces have distinct corepresenting spaces. -/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape Opposite SSet
open scoped Simplicial

namespace Examples.RepresentableSliceShape

noncomputable section

/-- The discrete `n`-point space in `spaces.{0}`. -/
abbrev discreteSpace (n : ℕ) : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (discreteKan (Fin n))

/-- Distinct finite cardinalities give non-isomorphic discrete spaces in `spaces.{0}`. -/
theorem not_nonempty_iso_discreteSpace {m n : ℕ} (hmn : m ≠ n) :
    ¬ Nonempty (HomotopyCategory.mk (discreteSpace m) ≅ HomotopyCategory.mk (discreteSpace n)) := by
  rintro ⟨e⟩
  have hIso := spacesπ₀.mapIso e
  have eM : spacesπ₀.obj (HomotopyCategory.mk (discreteSpace m)) ≃ Fin m := by
    rw [spacesπ₀_obj, spaces.vertexEquiv_ofKan]
    exact π₀DiscreteKanEquiv (Fin m)
  have eN : spacesπ₀.obj (HomotopyCategory.mk (discreteSpace n)) ≃ Fin n := by
    rw [spacesπ₀_obj, spaces.vertexEquiv_ofKan]
    exact π₀DiscreteKanEquiv (Fin n)
  have hFin : Fin m ≃ Fin n := eM.symm.trans (hIso.toEquiv.trans eN)
  exact hmn (by simpa using Fintype.card_congr hFin)

/-- Slices over finite discrete spaces have shape corepresented by the given discrete space. -/
theorem corepresented_shape_finiteDiscrete (n : ℕ) :
    let K := discreteSpace n
    IsCorepresentedInSmallSpaces K
      ((spaceSliceMorphism K).inverseImage ≫ (spaceSliceMorphism K).pushforward) :=
  isCorepresentedInSmallSpaces_spaceSliceShape (discreteSpace n)

end

end Examples.RepresentableSliceShape
