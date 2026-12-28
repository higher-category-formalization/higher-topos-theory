module

public import HigherToposTheory.Chapter7.WielandOpComplex
public import HigherToposTheory.Chapter7.WielandModelFill

/-!
# Induction on the input degree of a natural primitive

The boundary in input degree `i` involves only degrees `i` and `i - 1`.
At each step we retain the residual equation in the preceding degree.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive
open Exchange

variable {k : ℕ}

/-- The residual vanishes in the preceding input degree, with no condition at zero. -/
def Prev (r : Raw k) (i : ℕ) : Prop :=
  ∀ m j, i = j+1 → r m j = 0

/-- Each residual admits a natural correction at the next input degree. -/
def LocalFill (z : Raw k) : Prop :=
  ∀ (h : Raw (k+1)) (i : ℕ), Prev (z - bd h) i →
    Natural (z - bd h) →
    ∃ u : ∀ m, (K.obj m).X i ⟶ (T m).X (k+1+i),
      (∀ {m l} (f : m ⟶ l), (K.map f).f i ≫ u l = u m ≫ (Tmap f).f (k+1+i)) ∧
      ∀ m, u m ≫ (T m).d (k+1+i) (k+i) = (z - bd h) m i

/-- A natural partial primitive ready for the correction in input degree `i`. -/
abbrev State (z : Raw k) (i : ℕ) :=
  { h : Raw (k+1) // Natural h ∧ Prev (z - bd h) i }

/-- Subtracting the boundary of any partial primitive preserves closedness. -/
theorem residual_closed (z : Raw (k+1)) (hc : bd z = 0) (h : Raw (k+2)) :
    bd (z - bd h) = 0 := by
  change bdLinear k (z - bd h) = 0
  rw [map_sub]
  change bd z - bd (bd h) = 0
  rw [hc, bd_bd, sub_zero]

end HigherToposTheory.WielandTower.FourOp.Primitive
