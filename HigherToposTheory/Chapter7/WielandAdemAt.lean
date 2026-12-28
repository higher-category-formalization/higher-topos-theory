module

public import HigherToposTheory.Chapter7.WielandUnstableSquares

/-!
# Pointwise Adem relations

For the universal tests in the Sullivan argument for HTT Warning 7.2.2.31,
we transport one relation on one class along a map of square actions.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- The equality for a single pair of squares on a homogeneous class.
The restriction to inadmissible pairs enters only in `SquareAction.Adem`. -/
def SquareAction.AdemAt (M : SquareAction) (a b n : ℕ) (x : M.grade n) : Prop :=
  M.sq a (n + b) (M.sq b n x) =
    ∑ j : Fin (a / 2 + 1),
      ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
        M.composite (a + b - j.val) j.val n (n + b + a) (by omega) x

theorem SquareAction.adem_iff_forall (M : SquareAction) :
    M.Adem ↔ ∀ a b : ℕ, a < 2 * b → ∀ n (x : M.grade n), M.AdemAt a b n x :=
  Iff.rfl

variable {M N : SquareAction}

private theorem map_composite (f : M.Hom N) (a b n d : ℕ) (h : n + b + a = d)
    (x : M.grade n) :
    f.map d (M.composite a b n d h x) = N.composite a b n d h (f.map n x) := by
  subst d
  simp only [SquareAction.composite, f.comm_sq]

/-- A square-preserving map carries a relation to the image of the class. -/
theorem SquareAction.AdemAt.map {a b n : ℕ} {x : M.grade n}
    (h : M.AdemAt a b n x) (f : M.Hom N) : N.AdemAt a b n (f.map n x) := by
  unfold SquareAction.AdemAt at h ⊢
  simpa only [f.comm_sq, map_sum, map_smul, map_composite] using
    congrArg (f.map (n + b + a)) h

/-- A degreewise injection detects a relation on each individual class. -/
theorem SquareAction.ademAt_iff_of_injective (f : M.Hom N)
    (inj : ∀ n, Function.Injective (f.map n)) (a b n : ℕ) (x : M.grade n) :
    M.AdemAt a b n x ↔ N.AdemAt a b n (f.map n x) := by
  refine ⟨fun h => h.map f, fun h => ?_⟩
  apply inj (n + b + a)
  simp only [f.comm_sq, map_sum, map_smul, map_composite]
  exact h

end HigherToposTheory.WielandUnstableSquares
