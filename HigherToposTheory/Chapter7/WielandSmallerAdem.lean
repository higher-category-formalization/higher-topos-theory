module

public import HigherToposTheory.Chapter7.WielandPairAction

/-!
# Adem relations below a fixed left index

In the induction on the left index for HTT Warning 7.2.2.31, rewriting a
triple of squares can change both the right index and the input degree.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- The Adem relations with left index strictly below `a`, on every class. -/
@[expose] public def SmallerAdem (M : SquareAction) (a : ℕ) : Prop :=
  ∀ i j : ℕ, i < a → i < 2 * j → ∀ n, ∀ x : M.grade n, M.AdemAt i j n x

/-- Pairing with a test action satisfying Adem preserves the induction hypothesis. -/
public theorem smaller_pair {M N : SquareAction} {a : ℕ} (hM : SmallerAdem M a)
    (hN : N.Adem) : SmallerAdem (pairAction M N) a := by
  rintro i j hi hij n ⟨x, y⟩
  exact (pair_adem_iff M N i j n x y).mpr ⟨hM i j hi hij n x, hN i j hij n y⟩

end HigherToposTheory.WielandTower
