module

public import HigherToposTheory.Chapter7.WielandFourFlat
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Pullback of four-face evaluations

The three cup products commute with restriction along any simplex map.
The two orders of a mixed pair retain their instability bounds under restriction.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {n p q N r s t : ℕ} {m m' : SimplexCategory}

/-- Pull back all four cochains along the same simplex map. -/
theorem flat_comp (hr : p + q = N + r) (hs : n + n = p + s) (ht : n + n = q + t)
    (a b c d : Co n m) (θ : m' ⟶ m) (β : ⦋N⦌ ⟶ m') :
    flat hr s t (fun α ↦ a (α ≫ θ)) (fun α ↦ b (α ≫ θ))
      (fun α ↦ c (α ≫ θ)) (fun α ↦ d (α ≫ θ)) β = flat hr s t a b c d (β ≫ θ) := by
  rw [readFlat hr hs ht, readFlat hr hs ht, funext (cupKFun_comp hs a b θ),
    funext (cupKFun_comp ht c d θ), cupKFun_comp]

/-- Pullback preserves both orders of a mixed pair, including the zero cases. -/
theorem pair_comp (u : MixPair n N) (c : Co n m) (θ : m' ⟶ m) (β : ⦋N + 1⦌ ⟶ m') :
    pair u (fun α ↦ c (α ≫ θ)) β = pair u c (β ≫ θ) := by
  have step (i j k : ℕ) (h : n + i + (n + j) = N + 1 + k) :
      nested i j k h (fun α ↦ c (α ≫ θ)) β = nested i j k h c (β ≫ θ) := by
    unfold nested
    split
    · exact flat_comp h (by omega) (by omega) c c c c θ β
    · rfl
  simp only [pair, Pi.add_apply, step]

end HigherToposTheory.WielandTower.FourFace
