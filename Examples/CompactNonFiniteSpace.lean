module

import HigherToposTheory.Chapter5.CompactNonFiniteSpace

/-!
# Compact spaces without finite simplicial or finite CW models

Concrete witnesses for the Wall finiteness obstruction clauses of HTT Remark 5.4.1.6:

1. Over `ℤ`, every finitely generated projective module has vanishing class in `ReducedK0 ℤ`
   (in contrast with `ℤ[C₂₃]`, where `c23ProjectiveModule` has nonzero class in
   `ReducedK0 C23Ring` and is therefore not stably free).
2. `wallCounterexample` is a compact object of `spaces`—explicitly a retract in
   `KanHomotopyCategory` of the finite 2-dimensional simplicial set `wallDominator`—whose
   `C₂₃`-equivariant obstruction complex has nonzero Wall Euler characteristic, so it receives no
   geometric weak equivalence from any finite simplicial set and its geometric realization is not
   homotopy equivalent to any finite CW complex.
3. The non-finiteness witness lifts to higher universes (checked here in universes `0` and `1`).
-/

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

-- Over `ℤ`, the reduced projective class group vanishes while over `ℤ[C₂₃]` the explicit
-- 2×2 idempotent `c23Idempotent` yields a finitely generated projective module that is not
-- stably free.
theorem c23ProjectiveModule_not_stablyFree_and_int_trivial :
    Subsingleton (ReducedK0 ℤ) ∧
      c23Idempotent * c23Idempotent = c23Idempotent ∧
      ¬ Module.IsStablyFree C23Ring c23ProjectiveModule.carrier := by
  refine ⟨ReducedK0.subsingleton_int, c23Idempotent_sq, ?_⟩
  intro hsf
  have h0 : ReducedK0.ofModule (R := C23Ring) c23ProjectiveModule.carrier = 0 :=
    (ReducedK0.ofModule_eq_zero_iff (R := C23Ring) c23ProjectiveModule.carrier).2 hsf
  rw [← ReducedK0.mk_eq_ofModule] at h0
  exact reducedK0_c23_ne_zero h0

-- `wallCounterexample` is compact in `spaces`, dominated by the finite simplicial set
-- `wallDominator` in `KanHomotopyCategory`, has nonvanishing Wall Euler characteristic, and
-- admits neither a finite simplicial model nor a finite CW homotopy equivalence.
theorem wallCounterexample_compact_retract_nonFinite :
    IsCompactObject.{1, 0} (spaces.ofKan wallCounterexample) ∧
      Nonempty (Retract (toKanHomotopyCategory.obj wallCounterexample.obj)
        (toKanHomotopyCategory.obj wallDominator)) ∧
      wallDominator.Finite ∧
      wallEulerChar wallObstructionComplex 3 ≠ 0 ∧
      (¬ ∃ (K : SSet.{0}), K.Finite ∧ ∃ f : K ⟶ wallCounterexample.obj,
        simplicialGeometricWeakEquivalences f) ∧
      (¬ ∃ (T : TopCat.{0}), (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T |wallCounterexample.obj|)) := by
  refine ⟨isCompactObject_wallCounterexample, ?_, wallDominator_finite,
    wallEulerChar_wallObstructionComplex_ne_zero,
    not_exists_finite_weakEquivalence_wallCounterexample,
    not_exists_finiteCW_homotopyEquiv_wallCounterexample⟩
  obtain ⟨rZ⟩ := retract_rawTelescope_of_pointedIdempotent wallEndo wallEndo_base
    wallEndoHomotopy wallEndoHomotopy_base
  have : IsIso (toKanHomotopyCategory.map wallEta) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions anodyneExtensions_wallEta
  let e := asIso (toKanHomotopyCategory.map wallEta)
  exact ⟨{
    i := rZ.i ≫ e.inv
    r := e.hom ≫ rZ.r
    retract := by rw [Category.assoc, Iso.inv_hom_id_assoc]; exact rZ.retract }⟩

-- The non-finiteness obstruction holds in both universe `0` and universe `1`.
theorem exists_compact_nonFinite_universes :
    (∃ X : KanCat.{0}, IsCompactObject.{1, 0} (spaces.ofKan X) ∧
      (¬ ∃ (K : SSet.{0}), K.Finite ∧ ∃ f : K ⟶ X.obj, simplicialGeometricWeakEquivalences f) ∧
      (¬ ∃ (T : TopCat.{0}), (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T |X.obj|))) ∧
    (∃ X : KanCat.{1}, IsCompactObject.{2, 1} (spaces.ofKan X) ∧
      (¬ ∃ (K : SSet.{1}), K.Finite ∧ ∃ f : K ⟶ X.obj, simplicialGeometricWeakEquivalences f) ∧
      (¬ ∃ (T : TopCat.{1}), (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T |X.obj|))) :=
  ⟨exists_isCompactObject_not_weakEquivalence_finite.{0},
   exists_isCompactObject_not_weakEquivalence_finite.{1}⟩

end HigherToposTheory
