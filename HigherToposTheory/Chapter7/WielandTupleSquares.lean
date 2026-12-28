module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Squares on ordered tuples of powers of two

For the prime-two approach to [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
a tuple of heights represents a monomial in distinct labelled variables.
Each exponent is a power of two. A square keeps or doubles each exponent,
with the change in total degree prescribing the index of the square.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Total degree of the monomial with exponents `2 ^ v i`. -/
def mass {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, 2 ^ v i

/-- Ordered height tuples of a fixed total degree. -/
abbrev Level (n d : ℕ) := {v : Fin n → ℕ // mass v = d}

/-- Every labelled exponent stays fixed or doubles. -/
def Reaches {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∀ i, y i = x i ∨ y i = x i + 1

variable {n : ℕ} {x y : Fin n → ℕ}

theorem mass_mono (h : x ≤ y) : mass x ≤ mass y :=
  Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (h i)

theorem mass_strictMono : StrictMono (mass (n := n)) := by
  intro x y h
  apply Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_right (by decide) (h.le i))
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, y i ≤ x i from h.not_ge)
  exact ⟨i, Finset.mem_univ _, Nat.pow_lt_pow_right (by decide) (lt_of_not_ge hi)⟩

theorem Reaches.le (h : Reaches x y) : x ≤ y := by
  intro i
  change x i ≤ y i
  rcases h i with hi | hi <;> omega

theorem height_le_mass (v : Fin n → ℕ) (i : Fin n) : v i ≤ mass v :=
  Nat.lt_two_pow_self.le.trans
    (Finset.single_le_sum (f := fun j => 2 ^ v j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

noncomputable instance (n d : ℕ) : Fintype (Level n d) :=
  Fintype.ofInjective (fun v : Level n d => fun i : Fin n =>
    (⟨v.val i, Nat.lt_succ_of_le ((height_le_mass v.val i).trans_eq v.property)⟩ : Fin (d + 1)))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

theorem Reaches.mass_le_double (h : Reaches x y) : mass y ≤ 2 * mass x := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by rcases h i with hi | hi <;> omega)

private theorem reaches_iff_eq {d : ℕ} (v w : Level n d) :
    Reaches v.val w.val ↔ v = w := by
  refine ⟨fun h => Subtype.ext (h.le.eq_of_not_lt fun hlt => ?_), ?_⟩
  · have := mass_strictMono hlt
    rw [v.property, w.property] at this
    exact lt_irrefl _ this
  · rintro rfl i
    exact Or.inl rfl

open scoped Classical

/-- Squares on the coefficient functions of labelled monomials. -/
@[reducible] noncomputable def tupleAction (n : ℕ) : SquareAction where
  grade d := Level n d → ZMod 2
  sq k d := {
    toFun f y := ∑ x : Level n d, if Reaches x.val y.val then f x else 0
    map_add' f g := by
      funext y
      rw [Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : Reaches x.val y.val <;> simp [h]
    map_smul' c f := by
      funext y
      simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : Reaches x.val y.val <;> simp [h]
  }
  sq_zero d f := by
    funext y
    change (∑ x : Level n d, if Reaches x.val y.val then f x else 0) = f y
    simp [reaches_iff_eq]
  unstable := by
    intro k d hd f
    funext y
    change (∑ x : Level n d, if Reaches x.val y.val then f x else 0) = 0
    apply Finset.sum_eq_zero
    intro x _
    apply ite_eq_right
    intro h
    have := h.mass_le_double
    rw [x.property, y.property] at this
    omega

theorem tuple_sq_apply (k d : ℕ) (f : Level n d → ZMod 2) (y : Level n (d + k)) :
    (tupleAction n).sq k d f y =
      ∑ x : Level n d, if Reaches x.val y.val then f x else 0 := rfl

end HigherToposTheory.WielandUnstableSquares
