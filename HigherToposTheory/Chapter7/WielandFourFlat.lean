module

public import HigherToposTheory.Chapter7.WielandFourPair
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Nested cup products on four faces

For each outer cut, the two inner cuts vary independently. Factoring
their double sum lets us read each pair on its own outer face.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourFace

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {n p q N r s t : ℕ} {m : SimplexCategory}

/-- The four face evaluations compute the nested cup product. -/
theorem readFlat (hr : p+q = N+r) (hs : n+n = p+s) (ht : n+n = q+t)
    (a b c d : Co n m) :
    flat hr s t a b c d = cupKFun hr (cupKFun hs a b) (cupKFun ht c d) := by
  funext β
  unfold flat
  rw [cupKFun]
  apply Finset.sum_congr rfl
  intro I _
  split_ifs with h
  · simp only [← Finset.mul_sum, ← Finset.sum_mul, readPair hs, readPair ht]
  · rfl

/-- The four-face sum preserves normalization of the input cochains. -/
theorem normalizedFlat (hr : p+q = N+r) (hs : n+n = p+s) (ht : n+n = q+t)
    {a b c d : Co n m} (ha : IsNormalized (ZMod 2) a) (hb : IsNormalized (ZMod 2) b)
    (hc : IsNormalized (ZMod 2) c) (hd : IsNormalized (ZMod 2) d) :
    IsNormalized (ZMod 2) (flat hr s t a b c d) := by
  rw [readFlat hr hs ht]
  exact isNormalized_cupKFun hr (isNormalized_cupKFun hs ha hb) (isNormalized_cupKFun ht hc hd)

end HigherToposTheory.WielandTower.FourFace
