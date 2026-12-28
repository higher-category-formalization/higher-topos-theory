module

public import HigherToposTheory.Chapter7.WielandTriSum

/-!
# Diagonal representatives for the universal binomial sums

The inner cup index `s` determines both square indices. When either index
would be negative, the corresponding entry is represented by the zero map.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The nested square representing the diagonal term with inner cup index `s`. -/
noncomputable def mixDiagonal (b n s : ℕ) : EM n ⟶ EM (n + b + 2) :=
  if h : s ≤ n ∧ n - s ≤ b + 2 then
    let e : n + (n - s) + (b + 2 - (n - s)) = n + b + 2 := by omega
    e ▸ (𝟙 (EM n) ≫ steenrodSq (n - s) n ≫ steenrodSq (b + 2 - (n - s)) (n + (n - s)))
  else emZero _

private theorem represented {n i a d : ℕ} (h : n + i + a = d) :
    (ordinarySquares (EM n)).composite a i n d h (emGenerator n) =
      Quotient.mk (cocycleSetoid (EM n) d)
        (h ▸ (𝟙 (EM n) ≫ steenrodSq i n ≫ steenrodSq a (n + i)) : EM n ⟶ EM d) := by
  subst d
  rfl

/-- The universal triangular entry is the class of its diagonal representative. -/
theorem mixDiagonal_class (b n s : ℕ) :
    triEntry (ordinarySquares (EM n)) b n (emGenerator n) s =
      Quotient.mk (cocycleSetoid (EM n) (n + b + 2)) (mixDiagonal b n s) := by
  unfold triEntry mixDiagonal
  split
  · exact represented _
  · rfl

end HigherToposTheory.WielandTower
