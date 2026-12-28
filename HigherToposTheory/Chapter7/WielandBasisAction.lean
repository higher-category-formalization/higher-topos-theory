module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Left translation on normalized permutation chains
-/

public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange

/-- Translation by the identity fixes every normalized chain. -/
theorem action_one (n : ℕ) : (N (L 1)).f n = 𝟙 (C.X n) := by
  have h : L 1 = 𝟙 (E Exchange.S) := by
    ext m x : 4
    simp [L, act, Function.comp_def]
  rw [h]
  exact HomologicalComplex.congr_hom ((normalizedChainComplexFunctorObj R).map_id _) n

/-- Left translation by a product applies the right factor first. -/
theorem action_mul (n : ℕ) (g h : Exchange.S) :
    (N (L (g * h))).f n = (N (L h)).f n ≫ (N (L g)).f n := by
  have e : L (g * h) = L h ≫ L g := by
    ext m x : 4
    simp [L, act, Function.comp_def, mul_assoc]
  rw [e]
  exact HomologicalComplex.congr_hom ((normalizedChainComplexFunctorObj R).map_comp (L h) (L g)) n

end HigherToposTheory.WielandTower.ShuffleBasis
