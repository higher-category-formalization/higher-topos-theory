module

public import HigherToposTheory.Chapter7.WielandToggleBase
import HigherToposTheory.Chapter7.WielandWeightFormula
public import HigherToposTheory.Chapter7.WielandFourComparison

/-!
# Reading a weighted shuffle prescription as a row of four-face cuts

Once evaluation is independent of the two inner bits, the coefficient formula
leaves one term per admissible pair of inner degrees. The diagonal gives the
row of squares. Off the diagonal, reversing the outer orientation exchanges
the two orders of a pair and preserves their sum.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight ShuffleWeight.Sum
open SimplicialEilenbergMacLane SimplicialSteenrod
noncomputable section

variable {p q n b : ℕ} {m : SimplexCategory}

/-- The contribution of inner degrees `s` and `t`, with overlap `s + t - p`. -/
def weightedCell (p q : ℕ) (f : ℕ → ℕ → ZMod 2) (s t : ℕ) : ZMod 2 :=
  if p ≤ s+t ∧ s+t ≤ p+q then
    (s.choose (s+t-p) : ZMod 2) * (t.choose (s+t-p) : ZMod 2) * f s t
  else 0

/-- Sum over both inner bits and eliminate the overlap index fixed by the degrees. -/
theorem prescribed_cells {A : Target} (B : Nested A)
    (E : (R ⟶ A.X (p+q)) →ₗ[ZMod 2] ZMod 2) (f : ℕ → ℕ → ZMod 2)
    (he : ∀ k s t (h : k+(s+t) = p+q), s ≤ p → t ≤ p → p ≤ s+t →
      ∀ x y, E (B (p+q) k s t h ((s+t-p : ℕ) : ZMod 2) x y) = f s t) :
    E (prescribed B (p+q) p) =
      ∑ s ∈ Finset.range (p+1), ∑ t ∈ Finset.range (p+1), weightedCell p q f s t := by
  rw [prescribed, dite_eq_left (Nat.le_add_right p q), Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at hs ht
  unfold weightedCell
  split_ifs with a
  · rw [Finset.sum_eq_single_of_mem (s+t-p) (Finset.mem_range.mpr (by omega))]
    · rw [dite_eq_left (by omega), map_sum]
      have hw : (∑ x, ∑ y, coeff p (s+t-p) s t (by omega) x y) =
          (s.choose (s+t-p) : ZMod 2) * (t.choose (s+t-p) : ZMod 2) :=
        formula _ _ _ _ _ (by omega) (by omega)
      rw [← hw, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, he _ _ _ _ (by omega) (by omega) a.1, smul_eq_mul]
    · intro i _ hi
      exact dite_eq_right (by omega)
  · rw [Finset.sum_eq_zero, map_zero]
    intro i _
    exact dite_eq_right (by omega)

/-- Group the two orders of each off-diagonal pair together. -/
private theorem splitSquare (p : ℕ) (g : ℕ → ℕ → ZMod 2) :
    (∑ s ∈ Finset.range (p+1), ∑ t ∈ Finset.range (p+1), g s t) =
      (∑ s ∈ Finset.range (p+1), g s s) +
      ∑ s ∈ Finset.range (p+1), ∑ t ∈ Finset.range (p+1),
        if s < t then g s t + g t s else 0 := by
  let r := Finset.range (p+1)
  have e (s t : ℕ) : g s t = (if t = s then g s t else 0) +
      ((if s < t then g s t else 0) + (if t < s then g s t else 0)) := by
    split_ifs <;> first | omega | simp
  conv_lhs => arg 2; ext s; arg 2; ext t; rw [e s t]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl (fun s hs => ite_eq_left hs : ∀ s ∈ r,
    (if s ∈ r then g s s else 0) = g s s)]
  simp only [ite_add_zero, Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_comm

/-- Restrict the paired terms to `MixIndex` using vanishing above degree `n`. -/
private theorem mixedSum (p q n : ℕ) (f : ℕ → ℕ → ZMod 2)
    (hv : ∀ s t, n < s ∨ n < t → f s t = 0) :
    (∑ s ∈ Finset.range (p+1), ∑ t ∈ Finset.range (p+1),
        if s < t then weightedCell p q f s t + weightedCell p q f t s else 0) =
      ∑ z : MixIndex p q n, mixIndexWeight z *
        (f z.val.1 z.val.2 + f z.val.2 z.val.1) := by
  let F (z : Fin (p+1) × Fin (p+1)) :=
    let s := z.1.val
    let t := z.2.val
    (s.choose (s+t-p) : ZMod 2) * (t.choose (s+t-p) : ZMod 2) * (f s t + f t s)
  let P (z : Fin (p+1) × Fin (p+1)) :=
    z.1.val < z.2.val ∧ z.2.val ≤ n ∧ p ≤ z.1.val + z.2.val ∧ z.1.val + z.2.val ≤ p+q
  have hd : DecidablePred P := fun z => by unfold P; infer_instance
  trans ∑ z ∈ Finset.univ.filter P, F z
  · rw [Finset.sum_filter, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [F, P, weightedCell]
    rw [Nat.add_comm t.val s.val]
    by_cases ht : n < t.val
    · simp [hv _ _ (Or.inr ht), hv _ _ (Or.inl ht), Nat.not_le.mpr ht]
    split_ifs <;> first | omega | rfl | ring
  · exact Finset.sum_subtype _ (fun z => by simp [P]) F

/-- Separate the diagonal from the weighted sum over admissible mixed pairs. -/
theorem prescribed_index {A : Target} (B : Nested A)
    (E : (R ⟶ A.X (p+q)) →ₗ[ZMod 2] ZMod 2) (f : ℕ → ℕ → ZMod 2)
    (he : ∀ k s t (h : k+(s+t) = p+q), s ≤ p → t ≤ p → p ≤ s+t →
      ∀ x y, E (B (p+q) k s t h ((s+t-p : ℕ) : ZMod 2) x y) = f s t)
    (hv : ∀ s t, n < s ∨ n < t → f s t = 0)
    (hd : ∀ s, p+q < s+s → f s s = 0) :
    E (prescribed B (p+q) p) =
      (∑ s ∈ Finset.range (p+1), mixWeight p s * f s s) +
      ∑ z : MixIndex p q n, mixIndexWeight z *
        (f z.val.1 z.val.2 + f z.val.2 z.val.1) := by
  rw [prescribed_cells B E f he, splitSquare, mixedSum p q n f hv]
  refine congrArg (· + _) (Finset.sum_congr rfl fun s _ => ?_)
  unfold weightedCell mixWeight
  rw [two_mul]
  by_cases h : p+q < s+s
  · simp [hd s h, Nat.not_le.mpr h]
  simp [le_of_not_gt h, ite_mul]

/-- Evaluate the cuts in the given order, returning zero outside the degree bounds. -/
def orderedFlat (h : p+q+b+2 = 3*n) (c : FourFace.Co n m)
    (β : ⦋n+b+2⦌ ⟶ m) (s t : ℕ) : ZMod 2 :=
  if a : s ≤ n ∧ t ≤ n ∧ s+t ≤ p+q then
    FourFace.flat (p := n+(n-s)) (q := n+(n-t)) (r := p+q-(s+t))
      (by omega) s t c c c c β
  else 0

/-- Equal inner degrees give the diagonal cut, including the vanishing cases. -/
private theorem orderedDiag (h : p+q+b+2 = 3*n) (c : FourFace.Co n m)
    (β : ⦋n+b+2⦌ ⟶ m) (s : ℕ) :
    orderedFlat h c β s s = FourFace.diagonal b s c β := by
  unfold orderedFlat FourFace.diagonal
  split_ifs with a d d
  · have e : p+q-(s+s) = n+(n-s)-(b+2-(n-s)) := by omega
    simp only [e]
  · change _ = 0
    unfold FourFace.flat
    refine Finset.sum_eq_zero fun I _ => ?_
    have hI := Finset.card_le_univ I
    rw [Fintype.card_fin] at hI
    exact dite_eq_right (by omega)
  · omega
  · rfl

/-- An odd overlap reverses the order of the two inner cuts. -/
def orientedFlat (h : p+q+b+2 = 3*n) (c : FourFace.Co n m)
    (β : ⦋n+b+2⦌ ⟶ m) (s t : ℕ) : ZMod 2 :=
  if ((s+t-p : ℕ) : ZMod 2) = 0 then orderedFlat h c β s t else orderedFlat h c β t s

/-- The two orientations together give the same mixed pair for either parity. -/
private theorem orderedPair (h : p+q+b+2 = 3*n) (c : FourFace.Co n m)
    (β : ⦋n+b+2⦌ ⟶ m) (z : MixIndex p q n) :
    orientedFlat h c β z.val.1 z.val.2 + orientedFlat h c β z.val.2 z.val.1 =
      FourFace.pair (mixIndexPair h z) c β := by
  obtain ⟨⟨s,t⟩,hz⟩ := z
  dsimp only at hz
  simp only [orientedFlat, Nat.add_comm t.val s.val, FourFace.pair, Pi.add_apply,
    mixIndexPair, FourFace.nested, Nat.sub_le, and_self, ite_true,
    Nat.sub_sub_self (show s.val ≤ n by omega), Nat.sub_sub_self hz.2.1]
  unfold orderedFlat
  simp only [dite_eq_left (show s.val ≤ n ∧ t.val ≤ n ∧ s.val+t.val ≤ p+q by omega),
    dite_eq_left (show t.val ≤ n ∧ s.val ≤ n ∧ t.val+s.val ≤ p+q by omega)]
  split <;> simp [Nat.add_comm t.val s.val, add_comm]

/-- A linear evaluation with the prescribed oriented cut values reads the full row. -/
theorem prescribed_fullRow {A : Target} (B : Nested A)
    (E : (R ⟶ A.X (p+q)) →ₗ[ZMod 2] ZMod 2)
    (h : p+q+b+2 = 3*n) (c : FourFace.Co n m) (β : ⦋n+b+2⦌ ⟶ m)
    (he : ∀ k s t (a : k+(s+t) = p+q), s ≤ p → t ≤ p → p ≤ s+t →
      ∀ x y, E (B (p+q) k s t a ((s+t-p : ℕ) : ZMod 2) x y) = orientedFlat h c β s t) :
    E (prescribed B (p+q) p) = FourFace.fullRow h c β := by
  have hv (s t : ℕ) (a : n < s ∨ n < t) : orientedFlat h c β s t = 0 := by
    unfold orientedFlat orderedFlat
    split_ifs <;> first | rfl | omega
  have hd (s : ℕ) (a : p+q < s+s) : orientedFlat h c β s s = 0 := by
    simp [orientedFlat, orderedFlat, Nat.not_le.mpr a]
  rw [prescribed_index B E _ he hv hd]
  simp only [FourFace.fullRow, FourFace.row, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, orderedPair]
  simp only [orientedFlat, ite_self, orderedDiag]
