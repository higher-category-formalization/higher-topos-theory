module

public import HigherToposTheory.Chapter7.WielandWeightedBase

/-!
# Reindexing the inner faces of the two alternating strings
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange
noncomputable section

abbrev F := ZMod 2
variable {M : Type} [AddCommGroup M] [Module F M]
abbrev Grid (V : Type) := ℕ → ℕ → F → F → V
def W (p i : ℕ) : Grid F := fun s t x y =>
  if h : s+t = p+i then coeff p i s t h x y else 0

def pair (w : F → F → F) (v : F → F → M) : M :=
  ∑ x, ∑ y, w x y • v x y

def boxSum (m : ℕ) (w : Grid F) (v : Grid M) : M :=
  ∑ s ∈ Finset.range m, ∑ t ∈ Finset.range m, pair (w s t) (v s t)

def left (v : Grid M) : Grid M := fun s t x y =>
  if s = 0 then 0 else v (s-1) t x y + v (s-1) t (x+1) y
def right (v : Grid M) : Grid M := fun s t x y =>
  if t = 0 then 0 else v s (t-1) x y + v s (t-1) x (y+1)
def ends (v : Grid M) : Grid M := fun s t x y => v s t x y + v s t (x+1) (y+1)
def swap (v : Grid M) : Grid M := fun s t x y => v t s y x

omit [Module F M] in
private theorem bit (f : F → M) : (∑ x, f (x+1)) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight (1 : F)) f

private theorem twice (x : F) : x+1+1=x := by
  rw [add_assoc, show (1:F)+1=0 by decide, add_zero]

private theorem pairX (w : F → F → F) (v : F → F → M) :
    pair w (fun x y => v x y + v (x+1) y) =
    pair (fun x y => w x y + w (x+1) y) v := by
  simp only [pair, smul_add, add_smul, Finset.sum_add_distrib]
  congr 1
  simpa only [twice] using bit (fun x => ∑ y, w (x+1) y • v x y)

private theorem pairY (w : F → F → F) (v : F → F → M) :
    pair w (fun x y => v x y + v x (y+1)) =
    pair (fun x y => w x y + w x (y+1)) v := by
  simp only [pair, smul_add, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simpa only [twice] using bit (fun y => w x (y+1) • v x y)

private theorem pairXY (w : F → F → F) (v : F → F → M) :
    pair w (fun x y => v x y + v (x+1) (y+1)) =
    pair (fun x y => w x y + w (x+1) (y+1)) v := by
  simp only [pair, smul_add, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [← bit (fun x => ∑ y, w (x+1) (y+1) • v x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simpa only [twice] using bit (fun y => w x (y+1) • v (x+1) y)

def dx (w : Grid F) : Grid F := fun s t x y => w (s+1) t x y + w (s+1) t (x+1) y
def dy (w : Grid F) : Grid F := fun s t x y => w s (t+1) x y + w s (t+1) x (y+1)
def dxy (w : Grid F) : Grid F := fun s t x y => w s t x y + w s t (x+1) (y+1)

theorem shiftLeft (m : ℕ) (w : Grid F) (v : Grid M)
    (top : ∀ t x y, w (m+1) t x y = 0) :
    boxSum (m+1) w (left v) = boxSum (m+1) (dx w) v := by
  unfold boxSum
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun s =>
    ∑ t ∈ Finset.range (m+1), pair (dx w s t) (v s t))]
  unfold left
  simp only [ Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pairX]
  congr 1
  simp [pair, dx, top]

theorem shiftRight (m : ℕ) (w : Grid F) (v : Grid M)
    (top : ∀ s x y, w s (m+1) x y = 0) :
    boxSum (m+1) w (right v) = boxSum (m+1) (dy w) v := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun t => pair (dy w s t) (v s t))]
  unfold right
  simp only [ Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pairY]
  congr 1
  simp [pair, dy, top]

theorem shiftEnds (m : ℕ) (w : Grid F) (v : Grid M) :
    boxSum m w (ends v) = boxSum m (dxy w) v := by
  unfold boxSum ends
  simp only [pairXY]
  rfl

theorem shiftSwap (m : ℕ) (w : Grid F) (v : Grid M) :
    boxSum m (swap w) v = boxSum m w (swap v) := by
  unfold boxSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  unfold pair
  rw [Finset.sum_comm]
  rfl

end

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
