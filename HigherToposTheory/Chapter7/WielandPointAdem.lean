module

public import HigherToposTheory.Chapter7.WielandPointAction
public import HigherToposTheory.Chapter7.WielandPointGenerator
public import HigherToposTheory.Chapter7.WielandUniversalAdem
import HigherToposTheory.Chapter7.WielandAdemRange
import HigherToposTheory.Chapter7.WielandOrdinaryAdemOne

/-!
# Universal tests for the pointed square action

A single ordinary class tests each relation on all pointed sources. The
converse uses the identity class at the zero vertex of the cocycle complex.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane WielandUnstableSquares

/-- Forgetting the basepoint reflects each Adem equality. -/
theorem pointedAdemAt_iff {X : SSet.{0}} (x : X _⦋0⦌) (a b n : ℕ) (v : PointH x n) :
    (pointedSquares x).AdemAt a b n v ↔
      (ordinarySquares X).AdemAt a b n (forgetPoint x n v) :=
  SquareAction.ademAt_iff_of_injective (forgetPointHom x) (forgetPoint_injective x) a b n v

/-- A single test in degree n detects the relation on every pointed source. -/
theorem universalAdem_iff_pointed (a b n : ℕ) :
    UniversalAdem a b n ↔ ∀ (X : SSet.{0}) (x : X _⦋0⦌) (v : PointH x n),
      (pointedSquares x).AdemAt a b n v := by
  constructor
  · intro h X x v
    exact (pointedAdemAt_iff x a b n v).2 ((universalAdem_iff a b n).1 h X _)
  · intro h
    have t := (pointedAdemAt_iff _ a b n (pointedGenerator n)).1
      (h (EM n) _ (pointedGenerator n))
    rw [forgetPoint_pointedGenerator] at t
    exact t

/-- The tests left after identity, instability and the first positive relation. -/
@[expose] def RemainingAdem : Prop :=
  ∀ a b n : ℕ, 0 < a → a < 2 * b → 2 ≤ b → b ≤ n → UniversalAdem a b n

/-- Exactly these tests suffice for the free resolution argument on all sources. -/
theorem remainingAdem_iff_pointed :
    RemainingAdem ↔ ∀ (X : SSet.{0}) (x : X _⦋0⦌), (pointedSquares x).Adem := by
  constructor
  · intro h X x
    rw [SquareAction.adem_iff_forall]
    intro a b hab n v
    by_cases ha : a = 0
    · subst a
      exact SquareAction.ademAt_zero _ b n v
    by_cases hn : n < b
    · exact SquareAction.ademAt_of_lt hn v
    by_cases hb : 2 ≤ b
    · exact (universalAdem_iff_pointed a b n).1 (h a b n (by omega) hab hb (by omega)) X x v
    have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    subst a b
    exact (pointedAdemAt_iff x 1 1 n v).2 (ordinaryAdem_one_one X n _)
  · intro h a b n _ hab _ _
    exact (universalAdem_iff_pointed a b n).2 fun X x v => h X x a b hab n v

end HigherToposTheory.WielandTower
