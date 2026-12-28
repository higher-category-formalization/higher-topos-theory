module

public import HigherToposTheory.Chapter7.WielandCartanBlocks
public import HigherToposTheory.Chapter7.WielandCartanComposite
public import HigherToposTheory.Chapter7.WielandCartanPure
import all HigherToposTheory.Chapter7.WielandCartanScalar

/-!
# Assembling the Adem relations for the Cartan tensor

Decompose the input into pure tensors and restrict the output functional
to each summand. The resulting scalar tests are exactly the block rows.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

private theorem rel_of_sum {ι : Type} [Fintype ι] {n : ℕ} {r : ℕ → F}
    (s : ι → ℕ → F) (hs : ∀ i, CartanRel n (s i))
    (hr : ∀ q, q ≤ n → r q = ∑ i, s i q) : CartanRel n r := by
  intro a b hab hlt
  rw [hr b (by omega)]
  simp_rw [fun i => hs i a b hab hlt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr j.val (by omega), Finset.mul_sum]

private theorem tensor_sqTo_apply (M : SquareAction) {m n : ℕ} (hmn : m ≤ n)
    (x : TensorGrade M m) (c : Fin (n + 1)) :
    sqTo (tensorAction M) m n x c =
      ∑ r : Fin (m + 1), tensorBlock M m (n - m) r.val c.val (x r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [sqTo_add (tensorAction M) m k x, Nat.add_sub_cancel_left]
  exact tensorSq_apply M k m x c

/-- The Adem relations on all scalar blocks imply the relations on the tensor action. -/
theorem tensor_adem_of_blocks (M : SquareAction)
    (h : ∀ (d h b c : ℕ), b ≤ d → ∀ (x : M.grade b) (L : M.grade c →ₗ[F] F),
      CartanRel h (blockRow M d h b c x L)) : (tensorAction M).Adem := by
  apply (adem_iff_rows _).2
  intro d n x L
  change TensorGrade M d at x
  change TensorGrade M (d + n) →ₗ[F] F at L
  refine rel_of_sum (fun b : Fin (d + 1) =>
    squareRow (tensorAction M) d n (tensorPure M d b (x b)) L) ?_ ?_
  · intro b
    refine rel_of_sum (fun c : Fin (d + n + 1) =>
      blockRow M d n b.val c.val (x b) (L.comp (tensorPure M (d + n) c)))
      (fun c => h d n b.val c.val (Nat.le_of_lt_succ b.isLt) (x b) _) ?_
    intro q hq
    let y := tensorSq M q d (tensorPure M d b (x b))
    let z : TensorGrade M (d + n) := sqTo (tensorAction M) (d + q) (d + n) y
    change L z = _
    calc
      L z = ∑ c, L (tensorPure M (d + n) c (z c)) := by
        rw [← map_sum, sum_tensorPure]
      _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [z, y]
        rw [tensor_sqTo_apply M (Nat.add_le_add_left hq d), Nat.add_sub_add_left]
        simp only [tensorSq_pure, blockRow, map_sum, LinearMap.comp_apply]
  · intro q _
    let f : TensorGrade M d →ₗ[F] F :=
      L.comp ((sqTo (tensorAction M) (d + q) (d + n)).comp (tensorSq M q d))
    change f x = ∑ b, f (tensorPure M d b (x b))
    rw [← map_sum, sum_tensorPure]

end HigherToposTheory.WielandUnstableSquares
