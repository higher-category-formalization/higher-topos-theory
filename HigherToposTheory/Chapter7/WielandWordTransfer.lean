module

public import HigherToposTheory.Chapter7.WielandWordReduction
import HigherToposTheory.Chapter7.WielandTupleTest
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Detection of square words on the tuple action

For the polynomial extension argument related to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
it suffices to test a homogeneous operation on one vector. After reduction,
the least word with nonzero coefficient is detected at its own profile.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- Only the finite support of a relation needs a least element. -/
private theorem eq_zero_of_triangular_tests {ι R M : Type*} [LinearOrder ι]
    [CommSemiring R] [AddCommMonoid M] [Module R M] (v : ι → M)
    {T : M} (hT : T ∈ Submodule.span R (Set.range v))
    (tests : ∀ i, ∃ f : M →ₗ[R] R, f T = 0 ∧ f (v i) = 1 ∧ ∀ j, i < j → f (v j) = 0) :
    T = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hT
  by_cases hc : c = 0
  · simp [hc]
  have hs := Finsupp.support_nonempty_iff.mpr hc
  let i := c.support.min' hs
  have hi : i ∈ c.support := c.support.min'_mem hs
  obtain ⟨f, hf, hdiag, hlt⟩ := tests i
  apply False.elim
  apply Finsupp.mem_support_iff.mp hi
  unfold Finsupp.sum at hf
  rw [map_sum, Finset.sum_eq_single_of_mem i hi, map_smul, hdiag, smul_eq_mul, mul_one] at hf
  · exact hf
  · intro j hj hji
    rw [map_smul, hlt j (lt_of_le_of_ne (c.support.min'_le j hj) (Ne.symm hji)), smul_zero]

private theorem positive_of_admissible {w : List ℕ} (ha : Admissible w) :
    ∀ a ∈ w, 0 < a := by
  induction w with
  | nil => simp
  | cons b w ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · exact ha.1
    · exact ih ha.2.2 a h

/-- An operation in the word span vanishes on every unstable module if it kills
the constant-one vector in degree `n` of the tuple action. -/
public theorem eq_zero_of_word_test {n D : ℕ} (h : (tupleAction n).Adem)
    {T : Operations n D} (hT : T ∈ Submodule.span (ZMod 2) (Set.range (word n D)))
    (htest : T ⟨tupleAction n, h⟩ (fun _ => 1) = 0) : T = 0 := by
  let I := {w : List ℕ // Admissible w ∧ Fits n w ∧ n + w.sum = D}
  let v : I → Operations n D := fun w => word n D w.val
  refine eq_zero_of_triangular_tests (R := ZMod 2) v ?_ ?_
  · refine (Submodule.span_le.mpr ?_ : Submodule.span (ZMod 2) (Set.range (word n D)) ≤
        Submodule.span (ZMod 2) (Set.range v)) hT
    rintro _ ⟨w, rfl⟩
    refine Submodule.span_mono ?_ (word_mem_admissible_span n D w)
    rintro _ ⟨u, ha, hf, hd, rfl⟩
    exact ⟨⟨u, ha, hf, hd⟩, rfl⟩
  · intro i
    obtain ⟨x, hx, hp⟩ := exists_profile i.property.1 i.property.2.1
    let y : Level n D := ⟨x, hx.trans i.property.2.2⟩
    let f : Operations n D →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun S => S ⟨tupleAction n, h⟩ (fun _ => 1) y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨f, congrFun htest y, ?_, ?_⟩
    · exact word_apply_eq_one_of_profile_eq h (positive_of_admissible i.property.1)
        i.property.2.2 y hp
    intro j hij
    exact word_apply_eq_zero_of_profile_lt h (positive_of_admissible j.property.1)
      j.property.2.2 y
      (hp.trans_lt (show i.val < j.val from hij))

end HigherToposTheory.WielandUnstableSquares
