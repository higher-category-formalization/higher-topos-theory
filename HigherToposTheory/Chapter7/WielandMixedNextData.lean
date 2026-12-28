module

public import HigherToposTheory.Chapter7.WielandBottomTranslationZero

/-!
# Mixed cocycles one degree above the first possible mixed cochain

We retain only the face sum and the two vanishing rules needed for the
calculation. The two simplicial sets will be trivial below degree k + 2.
-/

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

/-- A mod-two cocycle in degree k + 3 vanishing whenever either component
is twice degenerate. -/
structure MixedNext (X Y : SSet.{0}) (k : ℕ) where
  val : X _⦋k+3⦌ → Y _⦋k+3⦌ → ZMod 2
  closed : ∀ (x : X _⦋k+4⦌) (y : Y _⦋k+4⦌),
    (∑ i : Fin (k+5), val (X.δ i x) (Y.δ i y)) = 0
  left : ∀ (i : Fin (k+3)) (j : Fin (k+2)) (x : X _⦋k+1⦌) (y : Y _⦋k+3⦌),
    val (X.σ i (X.σ j x)) y = 0
  right : ∀ (i : Fin (k+3)) (j : Fin (k+2)) (x : X _⦋k+3⦌) (y : Y _⦋k+1⦌),
    val x (Y.σ i (Y.σ j y)) = 0

namespace MixedNext

variable {X Y : SSet.{0}} {k : ℕ}

/-- The candidate primitive evaluates the cocycle on adjacent degeneracies. -/
def primitive (F : MixedNext X Y k) (x : X _⦋k+2⦌) (y : Y _⦋k+2⦌) : ZMod 2 :=
  F.val (X.σ 0 x) (Y.σ 1 y)

end MixedNext

end HigherToposTheory.WielandTower
