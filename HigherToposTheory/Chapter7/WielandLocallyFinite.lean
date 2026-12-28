module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma

/-!
# Locally finite families of degrees

In the tower for the Wieland example (HTT Warning 7.2.2.31), a product may
have generators in arbitrarily high degrees. Only finitely many factors
can contribute distinct simplices in any fixed dimension.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower

/-- There are only finitely many generators in each degree. -/
def LocallyFinite {ι : Type} (d : ι → ℕ) : Prop :=
  ∀ n, Finite {i // d i = n}

variable {ι : Type} {d : ι → ℕ}

/-- Only finitely many generators have degree at most `n`. -/
theorem LocallyFinite.bounded (hd : LocallyFinite d) (n : ℕ) : Finite {i // d i ≤ n} := by
  have : ∀ m : Fin (n + 1), Finite {i // d i = m.val} := fun m => hd m.val
  let f : {i // d i ≤ n} → Σ m : Fin (n + 1), {i // d i = m.val} :=
    fun i => ⟨⟨d i.val, Nat.lt_succ_of_le i.property⟩, i.val, rfl⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (congrArg (fun p => p.2.val) h)

/-- Restriction to degrees at most `k` detects equality, even when higher factors are empty. -/
theorem LocallyFinite.pi_finite (hd : LocallyFinite d) (X : ι → Type) (k : ℕ)
    (hf : ∀ i, Finite (X i)) (hs : ∀ i, k < d i → Subsingleton (X i)) :
    Finite (∀ i, X i) := by
  have := hd.bounded k
  have : ∀ i : {i // d i ≤ k}, Finite (X i.val) := fun i => hf i.val
  refine Finite.of_injective (fun f (i : {i // d i ≤ k}) => f i.val) ?_
  intro f g h
  funext i
  rcases le_or_gt (d i) k with hi | hi
  · exact congrFun h ⟨i, hi⟩
  · exact (hs i hi).elim _ _

end HigherToposTheory.WielandTower
