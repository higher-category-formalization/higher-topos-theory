module

public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
public import HigherToposTheory.Chapter7.WielandUnaryGenerated
import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupRelative

/-!
# Degree bounds for decomposable unary operations

For HTT Warning 7.2.2.31, a positive-degree product uses only lower degrees.
If classes vanish below the fundamental degree, decomposables vanish below
twice that degree.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Generation in lower degrees suffices for every decomposable class in degree `k`. -/
theorem UnaryDecomposable.generated_of_lower {n k : ℕ}
    {a : PointH (zeroVertex (ZMod 2) n) k} (h : UnaryDecomposable n k a)
    (lower : ∀ j, j < k → ∀ u, UnaryGenerated n j u) : UnaryGenerated n k a := by
  induction h with
  | zero k => exact .zero k
  | add _ _ ih₁ ih₂ => exact .add (ih₁ lower) (ih₂ lower)
  | cup hp hq f g hf hg hc =>
    exact .cup f g hf hg hc (lower _ (by omega) _) (lower _ (by omega) _)

/-- Below twice the fundamental degree, each product has a null factor. -/
theorem decomposable_below_double {n k : ℕ}
    (low : ∀ j, j < n → Subsingleton (PointH (zeroVertex (ZMod 2) n) j))
    (hk : k < n + n) {a : PointH (zeroVertex (ZMod 2) n) k}
    (h : UnaryDecomposable n k a) : a = 0 := by
  induction h with
  | zero => rfl
  | add _ _ ih₁ ih₂ => rw [ih₁ hk, ih₂ hk, add_zero]
  | @cup p q _ _ f g hf hg hc =>
    let x := zeroVertex (ZMod 2) n
    apply (pointRep_eq_zero_iff x _ hc).mpr
    by_cases hp : p < n
    · have h₁ := (pointRep_eq_zero_iff x f hf).mp ((low p hp).elim _ _)
      have H := cup_relative h₁ (RelCylinder.refl (.ofSimplex x) g)
      rwa [cup_zero_left] at H
    · have h₂ := (pointRep_eq_zero_iff x g hg).mp ((low q (by omega)).elim _ _)
      have H := cup_relative (RelCylinder.refl (.ofSimplex x) f) h₂
      rwa [cup_zero_right] at H

end HigherToposTheory.WielandTower
