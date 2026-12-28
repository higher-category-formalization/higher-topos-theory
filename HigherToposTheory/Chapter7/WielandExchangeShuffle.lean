module

public import HigherToposTheory.Chapter7.WielandExchangeCompare
import HigherToposTheory.Chapter7.WielandExchangeCycle
import HigherToposTheory.Chapter7.WielandExchangeTranspose

/-!
# Interchanging the alternating shuffles by a boundary

Right multiplication gives a prism commuting with left translation.
After taking translation-invariant evaluations, its final map agrees
with conjugation, which interchanges the two directions.
-/

@[expose] public section
open CategoryTheory
namespace HigherToposTheory.WielandTower.Exchange

/-- Apply the normalized permutation prism to the shuffle. -/
noncomputable def filler (n p : ℕ) : Chain (n + 1) :=
  image n p ≫ (norm prism).hom n (n + 1)

/-- The two shuffles differ by the boundary of the explicit prism
after passing to translation-invariant evaluations. -/
theorem shuffle_exchange (n p : ℕ) (hp : p ≤ n) :
    orbitEq (image n p) (filler n p ≫ C.d (n + 1) n + image n (n - p)) := by
  have cycle : orbitEq (image n p ≫ C.d n ((ComplexShape.down ℕ).next n)) 0 := by
    cases n with
    | zero =>
      intro V q _
      rw [C.shape _ _ (by change ¬ _ + 1 = (0 : ℕ); omega), Limits.comp_zero]
    | succ m =>
      rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m+1) m from rfl)]
      exact image_cycle m p
  have h := compare _ cycle
  rw [image_swap n p hp] at h
  exact h

/-- Invariant cocycles therefore take equal values on the two shuffles. -/
theorem shuffle_eq_of_cocycle (n p : ℕ) (hp : p ≤ n)
    {V : ModuleCat.{0} (ZMod 2)} (q : C.X n ⟶ V)
    (hinv : ∀ g, (N (L g)).f n ≫ q = q) (hc : C.d (n + 1) n ≫ q = 0) :
    image n p ≫ q = image n (n - p) ≫ q := by
  simpa only [Preadditive.add_comp, Category.assoc, hc, Limits.comp_zero, zero_add]
    using shuffle_exchange n p hp V q hinv

end HigherToposTheory.WielandTower.Exchange
