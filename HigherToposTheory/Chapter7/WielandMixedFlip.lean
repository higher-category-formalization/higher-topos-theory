module

public import HigherToposTheory.Chapter7.WielandMixedDescent
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Pairing the faces of complementary words

For HTT Warning 7.2.2.31, a face at one end pairs with the opposite end
of a rotated word. An interior face pairs with the same face of the word
obtained by exchanging the two adjacent letters.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

variable {m p : ℕ}

/-- A placement of the first colour, with its weight fixed. -/
abbrev Placement (m p : ℕ) := {s : Finset (Fin (m+1)) // s.card = p}

/-- Move the letters by a permutation of positions. -/
def moveLetters (e : Equiv.Perm (Fin (m+1))) (s : Placement m p) : Placement m p :=
  ⟨s.val.map e.toEmbedding, by rw [Finset.card_map, s.property]⟩

/-- Rotation at the endpoints and transposition in the interior. -/
def mixedFlip (a : MixedIndex m p) : MixedIndex m p :=
  Fin.cases (motive := fun _ => MixedIndex m p)
    (moveLetters (finRotate (m+1)).symm a.1, Fin.last (m+1))
    (Fin.lastCases (motive := fun _ => MixedIndex m p)
      (moveLetters (finRotate (m+1)) a.1, 0)
      (fun i => (moveLetters (Equiv.swap i.castSucc i.succ) a.1, i.castSucc.succ))) a.2

end HigherToposTheory.WielandTower
