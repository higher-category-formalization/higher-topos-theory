module

public import HigherToposTheory.Chapter7.WielandPolynomialTensor

/-!
# A surviving square in the positive polynomial tensor

For the bounded-source argument in
[Strom, Theorem 19](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=15),
the least occupied degree in the second factor picks out the largest polynomial
exponent. Squaring that monomial doubles its exponent and preserves its coefficient.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Every nonzero homogeneous element of the positive polynomial tensor
survives some square of strictly positive index. -/
theorem exists_positive_square (T : UnstableModule) (d : ℕ)
    (x : (positivePolynomialTensor T).grade d) (hx : x ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ (positivePolynomialTensor T).sq i d x ≠ 0 := by
  classical
  change positiveTensorGrade T.toSquareAction d at x
  let s := Finset.univ.filter fun b : Fin (d + 1) => x.val b ≠ 0
  have mem (b : Fin (d + 1)) : b ∈ s ↔ x.val b ≠ 0 := by simp [s]
  have hs : s.Nonempty := by
    by_contra h
    apply hx
    apply Subtype.ext
    funext b
    exact Classical.byContradiction fun hb => h ⟨b, (mem b).mpr hb⟩
  obtain ⟨b, hb, hmin⟩ := s.exists_min_image Fin.val hs
  have hne := (mem b).mp hb
  have hlast : b ≠ Fin.last d := by
    rintro rfl
    exact hne x.property
  have hlt : b.val < d := lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt)
    (fun e => hlast (Fin.ext e))
  refine ⟨d - b.val, by omega, ?_⟩
  let c : Fin (d + (d - b.val) + 1) := ⟨b.val, by omega⟩
  have lead : tensorSq T.toSquareAction (d - b.val) d x.val c = x.val b := by
    rw [tensorSq_apply, Finset.sum_eq_single b]
    · have h : sqTo T.toSquareAction b.val b.val (x.val b) = x.val b :=
        (sqTo_add T.toSquareAction b.val 0 _).trans (T.sq_zero _ _)
      simp [c, tensorBlock, h]
    · intro a _ hab
      by_cases ha : x.val a = 0
      · rw [ha, map_zero]
      have hba := hmin a ((mem a).mpr ha)
      have hgt : ¬ a.val ≤ b.val := by omega
      simp [c, tensorBlock, hgt]
    · simp
  intro heq
  apply hne
  rw [← lead]
  exact congrArg (fun y : positiveTensorGrade T.toSquareAction (d + (d - b.val)) =>
    y.val c) heq

end HigherToposTheory.WielandUnstableSquares.TensorResolution
