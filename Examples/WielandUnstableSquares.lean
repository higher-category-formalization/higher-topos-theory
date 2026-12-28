module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.LinearAlgebra.Prod

/-!
# Testing the unstable hypotheses for the rank-one extension problem

This formalizes [Yonoha's example](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3905#issuecomment-8124174491)
for the Sullivan input to HTT Warning 7.2.2.31. Only graded vector spaces and
their squares enter the extension problem. In the polynomial part we record a
homogeneous polynomial by its coefficient in the basis `tⁿ`.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- The graded action on the full polynomial ring, including degree zero. -/
def polynomial : SquareAction where
  grade _ := F
  sq i n := (n.choose i : F) • LinearMap.id
  sq_zero := by intros; simp
  unstable := by
    intro i n h y
    simp [Nat.choose_eq_zero_of_lt h]

/-- The basis monomial of degree `n`. -/
def monomial (n : ℕ) : polynomial.grade n := (1 : F)

theorem sq_monomial (i n : ℕ) :
    polynomial.sq i n (monomial n) = (n.choose i : F) • monomial (n + i) := rfl

/-- The second factor has one coordinate in degree two and none elsewhere. -/
abbrev Enlarged (n : ℕ) := F × (PLift (n = 2) → F)

def extra (i n : ℕ) : Enlarged n →ₗ[F] F :=
  if h : n = 2 ∧ i = 1 then (LinearMap.proj (PLift.up h.1)).comp (LinearMap.snd _ _ _) else 0

def enlargedSq : ∀ i n : ℕ, Enlarged n →ₗ[F] Enlarged (n + i)
  | 0, _ => LinearMap.id
  | i + 1, n =>
    ((n.choose (i + 1) : F) • LinearMap.fst _ _ _ + extra (i + 1) n).prod 0

/-- The weak action adjoining a degree-two generator whose first square is `t³`. -/
def enlarged : SquareAction where
  grade := Enlarged
  sq := enlargedSq
  sq_zero _ _ := rfl
  unstable := by
    intro i n h y
    cases i with
    | zero => omega
    | succ i =>
      have hn : ¬ (n = 2 ∧ i = 0) := by omega
      simp [enlargedSq, Nat.choose_eq_zero_of_lt h, extra, hn]

/-- Inclusion of the polynomial summand commutes with all squares. -/
def inclusion : polynomial.Hom enlarged where
  map _ := LinearMap.inl _ _ _
  comm_sq := by
    intro i n y
    cases i with
    | zero => rw [polynomial.sq_zero, enlarged.sq_zero]; rfl
    | succ i =>
      change ((n.choose (i + 1) : F) • (y : F), 0) = enlargedSq (i + 1) n (y, 0)
      simp only [enlargedSq, extra]
      split <;> simp <;> rfl

theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion.map n) :=
  fun _ _ h => congrArg Prod.fst h

def x : enlarged.grade 2 := (0, fun _ => 1)

theorem sq_one_x : enlarged.sq 1 2 x = inclusion.map 3 (monomial 3) := by
  change enlargedSq 1 2 (0, fun _ => 1) = (1, 0)
  simp [enlargedSq, extra]

theorem higher_sq_x (i : ℕ) (h : 2 ≤ i) : enlarged.sq i 2 x = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    change enlargedSq (i + 1) 2 (0, fun _ => 1) = 0
    simp [enlargedSq, extra, show i ≠ 0 by omega]

/-- The image of `x` would have vanishing first square, contradicting the
required image of `t³`. -/
theorem no_extension :
    ¬ ∃ f : enlarged.Hom polynomial, ∀ n y, f.map n (inclusion.map n y) = y := by
  rintro ⟨f, hf⟩
  have e := f.comm_sq 1 2 x
  rw [sq_one_x, hf] at e
  change (1 : F) = (↑(Nat.choose 2 1) : F) • (f.map 2 x : F) at e
  rw [show (↑(Nat.choose 2 1) : F) = 0 by decide, zero_smul] at e
  exact (one_ne_zero (α := F)) e

theorem sq_one_sq_one_x :
    enlarged.sq 1 3 (enlarged.sq 1 2 x) = inclusion.map 4 (monomial 4) := by
  rw [sq_one_x, ← inclusion.comm_sq, sq_monomial, show (↑(Nat.choose 3 1) : F) = 1 by decide,
    one_smul]

theorem enlarged_not_adem : ¬ enlarged.Adem := by
  intro h
  have e := h.sq_one_sq_one 2 x
  rw [sq_one_sq_one_x, ← map_zero (inclusion.map 4)] at e
  exact (one_ne_zero (α := F)) (inclusion_injective 4 e)

/-- Keep a line in every degree and let the only nonzero positive square
carry the degree-one basis vector to the degree-two basis vector. -/
def singleArrow : SquareAction where
  grade _ := F
  sq i n := if i = 0 ∨ i = 1 ∧ n = 1 then LinearMap.id else 0
  sq_zero := by intros; simp
  unstable := by
    intro i n h y
    rw [ite_eq_right (by omega)]
    rfl

private theorem singleArrow_vanish (a b n : ℕ) (h : 2 ≤ a + b) (y : singleArrow.grade n) :
    singleArrow.sq a (n + b) (singleArrow.sq b n y) = 0 := by
  by_cases ha : a = 0 ∨ a = 1 ∧ n + b = 1
  · have hb : ¬ (b = 0 ∨ b = 1 ∧ n = 1) := by omega
    simp [singleArrow, hb, ha]; rfl
  · simp [singleArrow, ha]; rfl

/-- Every composite of total degree at least two vanishes on both sides.
When the left index is zero, the relation reduces to the identity law. -/
theorem singleArrow_adem : singleArrow.Adem := by
  intro a b hab n y
  by_cases ha : a = 0
  · subst a
    simp [SquareAction.sq_zero]
    unfold SquareAction.composite
    simp [SquareAction.sq_zero]
  rw [singleArrow_vanish a b n (by omega)]
  symm
  apply Finset.sum_eq_zero
  intro j _
  have hz : ∀ d (e : n + j.val + (a + b - j.val) = d),
      singleArrow.composite (a + b - j.val) j.val n d e y = 0 := by
    intro d e
    subst d
    exact singleArrow_vanish _ _ _ (by omega) _
  rw [hz, smul_zero]

def repaired : UnstableModule := ⟨singleArrow, singleArrow_adem⟩

theorem repaired_sq_one_ne_zero : repaired.sq 1 1 (1 : F) ≠ 0 :=
  (one_ne_zero (α := F))

end HigherToposTheory.WielandUnstableSquares
