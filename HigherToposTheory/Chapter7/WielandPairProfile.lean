module

public import HigherToposTheory.Chapter7.WielandFaceProfile

/-!
# Pair profiles and the matrix boundary equation

For HTT Warning 7.2.2.31 we test unary cocycles by profiles supported
at two positions. Positions are numbered from zero in deletion order.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

/-- A profile with ones at the indicated positions. -/
def pairProfile {N : ℕ} (a b : ℕ) : Fin N → ZMod 2 :=
  fun i => if i.val = a ∨ i.val = b then 1 else 0

/-- The two vanishing conditions and the boundary equation from the face test. -/
structure RowTest {n : ℕ} (F : (Fin (n+2) → ZMod 2) → ZMod 2) : Prop where
  odd : ∀ w : Fin (n+2) → ZMod 2, ∑ i, w i ≠ 0 → F w = 0
  adj : ∀ (i : Fin (n+1)) (a : ZMod 2),
    F (fun j => if j = i.castSucc ∨ j = i.succ then a else 0) = 0
  boundary : ∀ G : Fin (n+3) → Fin (n+3) → ZMod 2, (∀ i j, G i j = G j i) →
    (∀ i, G i i = 0) → (∀ i, ∑ j, G i j = 0) → ∑ i, F (deletedRow G i) = 0

end HigherToposTheory.WielandTower
