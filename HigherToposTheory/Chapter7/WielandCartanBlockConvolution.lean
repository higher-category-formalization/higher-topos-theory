module

public import HigherToposTheory.Chapter7.WielandCartanBlocks
public import HigherToposTheory.Chapter7.WielandCartanComposite
import HigherToposTheory.Chapter7.WielandCartanConverse
import HigherToposTheory.Chapter7.WielandCartanConvolution
import all HigherToposTheory.Chapter7.WielandCartanScalar

/-!
# The Adem relations on individual blocks of the Cartan tensor

For the polynomial tensor in the Wieland example (HTT Warning 7.2.2.31),
a rise of `l` in the module factor leaves a rise of `h - l` in the polynomial
factor. Splitting the inner square between them gives a convolution.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- The two factors contribute their respective rows of composite squares. -/
theorem blockRow_eq_conv (M : SquareAction) (d h b l : ℕ) (hb : b ≤ d) (hl : l ≤ h)
    (x : M.grade b) (L : M.grade (b + l) →ₗ[F] F) (q : ℕ) (hq : q ≤ h) :
    blockRow M d h b (b + l) x L q =
      cartanConv (h - l) l
        (squareRow polynomial (d - b) (h - l) (monomial (d - b)) (LinearMap.id : F →ₗ[F] F))
        (squareRow M b l x L) q := by
  rw [blockRow_sum M d h b l hb x L q hq, cartanConv]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  split
  · rename_i hsplit
    rw [polynomial_row _ _ _ hsplit.2, squareRow, tensorBlock, ite_eq_left (by omega),
      tensorBlock, ite_eq_left (by omega), LinearMap.smul_apply, LinearMap.smul_apply,
      sqTo_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Nat.add_sub_cancel_left,
      show d + q - (b + j) = d - b + (q - j) by omega,
      show h - q - (b + l - (b + j)) = h - l - (q - j) by omega,
      mul_left_comm, mul_assoc]
  · rfl

/-- Every block of the polynomial tensor satisfies the scalar Adem relations. -/
theorem blockRow_rel (M : UnstableModule) (d h b c : ℕ) (hb : b ≤ d)
    (x : M.grade b) (L : M.grade c →ₗ[F] F) :
    CartanRel h (blockRow M.toSquareAction d h b c x L) := by
  by_cases hband : b ≤ c ∧ c - b ≤ h
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hband.1
    have hl : l ≤ h := by omega
    have hp := (adem_iff_rows polynomial).mp polynomial_adem (d - b) (h - l)
      (monomial (d - b)) (LinearMap.id : F →ₗ[F] F)
    have hm := (adem_iff_rows M.toSquareAction).mp M.adem b l x L
    have hc := (hp.subst.conv hm.subst).rel
    rw [Nat.sub_add_cancel hl] at hc
    have heq := blockRow_eq_conv M.toSquareAction d h b l hb hl x L
    intro a k hak hlt
    rw [heq k (by omega), hc a k hak hlt]
    exact Finset.sum_congr rfl fun j _ => by rw [heq j.val (by omega)]
  · have hz := fun q hq => blockRow_eq_zero M.toSquareAction d h b c x L q hq hband
    intro a k hak _
    rw [hz k (by omega)]
    exact (Finset.sum_eq_zero fun j _ => by rw [hz j.val (by omega), mul_zero]).symm

end HigherToposTheory.WielandUnstableSquares
