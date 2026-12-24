module

import HigherToposTheory.Chapter7.GrothendieckVanishing

/-!
Import regression test: the vanishing theorem for Noetherian spaces and the statements on spectra of
discrete valuation rings can be used after importing only
`HigherToposTheory.Chapter7.GrothendieckVanishing`.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

/-- On the empty space the bound is `-1`. -/
example {t : (sheavesOfSpace (ULift.{u + 1} PEmpty.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) : HasCohomologicalDimensionLE _ t ⊥ :=
  (hasCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace PEmpty.{u + 1} (n := ⊥)
    (Order.krullDim_eq_bot_iff.2
      ⟨fun K ↦ K.isIrreducible.nonempty.elim fun x _ ↦ x.elim⟩).le).2 t ht

/-- The Heyting dimension of the space with two points of which one is closed, computed by means of
a discrete valuation ring. -/
example (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ¬ HasHeytingDimLE SierpinskiTwo.{u} ((0 : ℕ) : Ordinal.{u}) := by
  obtain ⟨e, -⟩ := exists_homeomorph_sierpinskiTwo_of_isDiscreteValuationRing R
  intro h
  exact absurd ((hasHeytingDimLE_primeSpectrum_iff_of_isDiscreteValuationRing R 0).1
    (h.of_homeomorph e.symm)) (by decide)
