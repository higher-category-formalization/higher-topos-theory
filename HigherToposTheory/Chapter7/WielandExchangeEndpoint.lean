module

public import HigherToposTheory.Chapter7.WielandExchangeBase
import Mathlib.Tactic.FinCases

/-!
# Conjugation exchanges the two alternating directions

The terminal map of the prism is right multiplication by the reflection.
A simultaneous left translation turns it into the coordinate swap on the
embedded Klein group.
-/

open CategoryTheory

namespace HigherToposTheory.WielandTower.Exchange

/-- Conjugation is the terminal map of the prism followed by left translation. -/
public theorem endpoint : conjMap = act (· * t) ≫ L t := by
  ext n x : 4
  apply Codiscrete.equivFun.injective
  funext i
  exact mul_assoc t (Codiscrete.equivFun x i) t

/-- Reflection in the diagonal exchanges horizontal and vertical translations. -/
public theorem exchange : t * a * t = b ∧ t * b * t = a := by
  constructor <;> ext i <;> fin_cases i <;> decide

/-- The embedding intertwines coordinate swap with conjugation by the reflection. -/
public theorem embed_swap (v : Walk.V) : t * embed v * t = embed v.swap := by
  by_cases h : v.1 = 0 <;> by_cases k : v.2 = 0 <;>
    simp [embed, h, k, exchange.1, exchange.2, show t * t = 1 from Equiv.swap_mul_self _ _]
  ext i
  fin_cases i <;> decide

end HigherToposTheory.WielandTower.Exchange
