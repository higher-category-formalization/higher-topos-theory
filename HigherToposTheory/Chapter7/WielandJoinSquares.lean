module

public import HigherToposTheory.Chapter7.WielandJoinMap
public import HigherToposTheory.Chapter7.WielandPolynomialTensor
public import HigherToposTheory.Chapter7.WielandTupleAdem
import HigherToposTheory.Chapter7.WielandTupleAugmentation

/-!
# Squares under identification of a block of variables

A square on a joined tuple acts independently on its two blocks. Summing
the first block by tuple augmentation gives the polynomial coefficient in
the Cartan formula, while the second block retains its labelled action.
-/

namespace HigherToposTheory.WielandUnstableSquares

open Finset
open scoped Classical

variable {a b d k l c : ℕ}

private theorem sum_left_sq {D E i : ℕ} (h : E = D + i) (g : Level a D → ZMod 2) :
    (∑ u : Level a E, ∑ x : Level a D, if Reaches x.val u.val then g x else 0) =
      (D.choose i : ZMod 2) * ∑ x, g x := by
  subst E
  exact (tupleAugmentation a (tuple_adem a)).comm_sq i D g

private theorem join_block (hl : l ≤ d) (hc : c ≤ d + k)
    (g : Level a (d - l) → Level b l → ZMod 2) (v : Level b c) :
    (∑ u : Level a (d + k - c), ∑ x : Level a (d - l), ∑ y : Level b l,
      if Reaches x.val u.val ∧ Reaches y.val v.val then g x y else 0) =
    tensorBlock (tupleAction b) d k l c (fun y => ∑ x, g x y) v := by
  unfold tensorBlock
  split
  · rename_i h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [LinearMap.smul_apply, sqTo_add, Pi.smul_apply, smul_eq_mul, tuple_sq_apply, mul_sum]
    conv_lhs =>
      arg 2
      ext u
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    by_cases hy : Reaches y.val v.val
    · simp only [hy, and_true, ↓reduceIte]
      exact sum_left_sq (by omega) (fun x => g x y)
    · simp [hy]
  · rename_i h
    rw [LinearMap.zero_apply, Pi.zero_apply]
    refine sum_eq_zero fun u _ => sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    apply ite_eq_right
    intro hr
    have hx := mass_mono hr.1.le
    have hy := mass_mono hr.2.le
    rw [x.property, u.property] at hx
    rw [y.property, v.property] at hy
    omega

/-- Identifying the first variables intertwines tuple squares with Cartan squares. -/
public theorem joinMap_sq (a b k d : ℕ) (f : Level (a + b) d → ZMod 2) :
    joinMap a b (d + k) ((tupleAction (a + b)).sq k d f) =
      tensorSq (tupleAction b) k d (joinMap a b d f) := by
  funext c v
  rw [joinMap_apply, tensorSq_apply]
  rw [Finset.sum_apply (M := fun _ : Level b c.val => ZMod 2)]
  conv_lhs =>
    arg 2
    ext u
    rw [tuple_sq_apply, sum_joinLevel a b d]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp only [joinAt, joinLevel, reaches_append_iff]
  exact join_block (Nat.le_of_lt_succ l.isLt) (Nat.le_of_lt_succ c.isLt)
    (fun x y => f (joinAt l x y)) v

/-- Identifying the first block of variables as a morphism of unstable modules. -/
@[expose] public noncomputable def joinHom (a b : ℕ) :
    UnstableModule.Hom ⟨tupleAction (a + b), tuple_adem (a + b)⟩
      (polynomialTensor ⟨tupleAction b, tuple_adem b⟩) where
  map := joinMap a b
  comm_sq := joinMap_sq a b

end HigherToposTheory.WielandUnstableSquares
