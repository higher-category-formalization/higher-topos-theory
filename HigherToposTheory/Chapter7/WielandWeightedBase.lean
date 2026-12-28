module

public import HigherToposTheory.Chapter7.WielandScalarBase
public import HigherToposTheory.Chapter7.WielandExchangeBase

/-!
# The shuffle prescription with oriented outer operation
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange
noncomputable section

abbrev Target := ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ
abbrev Nested (A : Target) :=
  ∀ (n k s t : ℕ), k + (s+t) = n → ZMod 2 → ZMod 2 → ZMod 2 → (R ⟶ A.X n)

variable {A : Target} (B : Nested A) (ρ : Exchange.S → (A ⟶ A))

def Flip : Prop :=
  ∀ n k s t h z x y, B n k s t h z x y ≫ (ρ b).f n =
    B n k t s (by omega) (z+1) y x

def slice (n p i : ℕ)
    (F : ∀ s t : ℕ, s+t = p+i → i ≤ n-p → p ≤ n → ZMod 2 → ZMod 2 → (R ⟶ A.X n)) :
    R ⟶ A.X n :=
  if hp : p ≤ n then
    ∑ s ∈ Finset.range (p+1), ∑ t ∈ Finset.range (p+1),
      if h : s+t = p+i ∧ i ≤ n-p then
        ∑ x : ZMod 2, ∑ y : ZMod 2, F s t h.1 h.2 hp x y
      else 0
  else 0

def row (n p i : ℕ) (z : ZMod 2) : R ⟶ A.X n :=
  slice (A := A) n p i fun s t h _hi _hp x y =>
    coeff p i s t h x y • B n (n-p-i) s t (by omega) z x y

/-- The two outer faces, already in target degree n. -/
def outer (n p i : ℕ) : R ⟶ A.X n :=
  slice (A := A) n p i fun s t h _hi _hp x y =>
    coeff p i s t h x y • (B n (n-p-i) s t (by omega) i x y +
      B n (n-p-i) s t (by omega) (i+1 : ZMod 2) x y)

/-- The two lower cups of recurrence_succ, indexed by the original cup index. -/
def lower (n p : ℕ) : ℕ → (R ⟶ A.X n)
  | 0 => 0
  | i+1 => slice (A := A) n p i fun s t h _hi _hp x y =>
      (coeff p i s t h x y + coeff p i t s (by omega) y x) •
        B n (n-p-i) s t (by omega) ((i+1 : ℕ) : ZMod 2) x y

def prescribed (n p : ℕ) : R ⟶ A.X n :=
  if hp : p ≤ n then
    ∑ i ∈ Finset.range (n-p+1), ∑ s ∈ Finset.range (p+1), ∑ t ∈ Finset.range (p+1),
      if h : s+t = p+i ∧ i ≤ n-p then
        ∑ x : ZMod 2, ∑ y : ZMod 2,
          coeff p i s t h.1 x y • B n (n-p-i) s t (by omega) (i : ZMod 2) x y
      else 0
  else 0

end

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
