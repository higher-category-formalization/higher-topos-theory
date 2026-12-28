module

public import HigherToposTheory.Chapter7.WielandAdemAt
public import HigherToposTheory.Chapter7.WielandOrdinaryPull
public import HigherToposTheory.Chapter7.WielandUniversalClass

/-!
# Universal tests for the mod-two Adem relations

Every ordinary cohomology class is a pullback of the class represented by the
identity on the cocycle complex. Thus each Adem equality can be tested on that
one class, without assuming the full Adem relations for ordinary squares.
-/

@[expose] public section

namespace HigherToposTheory.WielandTower

/-- The degree-`n` test for the pair `(a, b)` on the universal class of `K(ℤ/2, n)`. -/
def UniversalAdem (a b n : ℕ) : Prop :=
  (ordinarySquares (EM n)).AdemAt a b n (emGenerator n)

/-- The universal test detects the equality on every small simplicial set. -/
theorem universalAdem_iff (a b n : ℕ) :
    UniversalAdem a b n ↔ ∀ (X : SSet.{0}) (x : (ordinarySquares X).grade n),
      (ordinarySquares X).AdemAt a b n x := by
  constructor
  · intro h X x
    obtain ⟨f, rfl⟩ := exists_emGenerator_pull (X := X) (n := n) x
    exact WielandUnstableSquares.SquareAction.AdemAt.map h (ordinaryPull f)
  · intro h
    exact h (EM n) (emGenerator n)

end HigherToposTheory.WielandTower
