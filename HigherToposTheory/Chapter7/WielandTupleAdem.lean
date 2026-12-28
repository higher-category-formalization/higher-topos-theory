module

public import HigherToposTheory.Chapter7.WielandTupleSquares
import HigherToposTheory.Chapter7.WielandAdemExtraction
import HigherToposTheory.Chapter7.WielandTupleProduct

/-!
# Adem relations for the tuple detector

For the prime-two approach to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
group two-step paths by the mass gained in the first step. Each group
contributes to one composite, so the path identity gives the substitution
identity for its coefficients on arbitrary input vectors.
-/

namespace HigherToposTheory.WielandUnstableSquares

open Polynomial
open scoped Classical

variable {n d e : ℕ}

-- Contribution from a fixed input tuple, with inner square index q.
private noncomputable def contribution (x : Level n d) (z : Level n e)
    (u : ZMod 2) (q : ℕ) : ZMod 2 :=
  ∑ y : Level n (d + q) with Reaches x.val y.val ∧ Reaches y.val z.val, u

private lemma regroup {h : ℕ} (he : d + h = e) (x : Level n d) (z : Level n e)
    (u : ZMod 2) (A B : Polynomial (ZMod 2)) :
    (∑ q ∈ Finset.range (h + 1),
      C (contribution x z u q) *
        A ^ (h - q) * B ^ q) =
      C u * ∑ y : Paths x.val z.val,
        A ^ (mass z.val - mass y.val) * B ^ (mass y.val - mass x.val) := by
  have hx := x.property
  have hz := z.property
  let inc := fun y : Paths x.val z.val => mass y.val - mass x.val
  have bounds (y : Paths x.val z.val) : mass y.val = d + inc y ∧ inc y ≤ h := by
    have := mass_mono y.property.1.le
    have := mass_mono y.property.2.le
    unfold inc
    omega
  have maps : ∀ y ∈ Finset.univ, inc y ∈ Finset.range (h + 1) :=
    fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (bounds y).2)
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [contribution, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun y hy => ⟨y.val, (bounds y).1.trans
    (congrArg (d + ·) (Finset.mem_filter.mp hy).2)⟩) ?_ ?_ ?_ ?_
  · exact fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩
  · exact fun _ _ _ _ eq => Subtype.ext (Subtype.mk.inj eq)
  · intro y hy
    refine ⟨⟨y.val, (Finset.mem_filter.mp hy).2⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change mass y.val - mass x.val = q
    rw [y.property, hx, Nat.add_sub_cancel_left]
  · intro y hy
    have hq : mass y.val - mass x.val = q := (Finset.mem_filter.mp hy).2
    have ho : mass z.val - mass y.val = h - q := by
      have := mass_mono y.property.1.le
      omega
    rw [ho, hq, mul_assoc]

private lemma composite_apply (p q : ℕ) (he : d + q + p = e)
    (f : Level n d → ZMod 2) (z : Level n e) :
    (tupleAction n).composite p q d e he f z =
      ∑ x : Level n d, contribution x z (f x) q := by
  subst e
  rw [SquareAction.composite]
  change (tupleAction n).sq p (d + q) ((tupleAction n).sq q d f) z = _
  rw [tuple_sq_apply]
  simp only [contribution, Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : Reaches y.val z.val
  · rw [ite_eq_left hy, tuple_sq_apply]
    simp [hy]
  · simp [hy]

/-- The ordered tuple action satisfies the mod-two Adem relations in every rank. -/
public theorem tuple_adem (n : ℕ) : (tupleAction n).Adem := by
  intro a b hab d f
  change Level n d → ZMod 2 at f
  funext z
  change ((tupleAction n).composite a b d (d + b + a) rfl f) z =
    (∑ j : Fin (a / 2 + 1), ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
      ((tupleAction n).composite (a + b - j.val) j.val d (d + b + a) (by omega) f :
        Level n (d + b + a) → ZMod 2)) z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, composite_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  apply adem_of_substitution (contribution x z (f x)) a b hab
  have he : d + (a + b) = d + b + a := by omega
  rw [regroup he, regroup he, paths_identity]

end HigherToposTheory.WielandUnstableSquares
