module

public import HigherToposTheory.Chapter7.WielandOperationTest
public import Mathlib.Algebra.Module.Submodule.Equiv
import HigherToposTheory.Chapter7.WielandProfileFiber
import HigherToposTheory.Chapter7.WielandProfileLaws
import HigherToposTheory.Chapter7.WielandTupleTest
import Mathlib.Data.Finset.Max

/-!
# The image of the tuple test

For the prime-two extension argument related to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
every symmetric coefficient function on labelled monomials determines a unique
operation in the span of square words.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- The coefficient functions invariant under relabelling. -/
@[expose] public def symmetricTests (n D : ℕ) : Submodule (ZMod 2) (Level n D → ZMod 2) where
  carrier := {f | SymmetricTest f}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg x y h := congrArg₂ (· + ·) (hf x y h) (hg x y h)
  smul_mem' c _ hf x y h := congrArg (c • ·) (hf x y h)

/-- Eliminate the least nonzero profile by subtracting a multiple of its word. -/
public theorem exists_testOp {n D : ℕ}
    (f : Level n D → ZMod 2) (hf : SymmetricTest f) : ∃ T : OpSpan n D, testOp n D T = f := by
  classical
  -- Keep all tuples at or above the first nonzero profile in the induction set.
  suffices ∀ s : Finset (Level n D),
      (∀ x, f x ≠ 0 → ∀ y : Level n D, profile x.val ≤ profile y.val → y ∈ s) →
      ∃ T : OpSpan n D, testOp n D T = f from
    this Finset.univ (by simp)
  intro s
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : (Finset.univ.filter fun x => f x ≠ 0).Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun x => profile x.val) h
      intro hs
      have hmem := hs x (Finset.mem_filter.mp hx).2
      let W : OpSpan n D := ⟨word n D (profile x.val), Submodule.subset_span ⟨_, rfl⟩⟩
      let U := f x • W
      have hd := (profile_sum x.val).trans x.property
      have hz (y : Level n D) (hy : profile y.val ≤ profile x.val) :
          (f - testOp n D U) y = 0 := by
        simp only [U, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases hy.eq_or_lt with he | hl
        · have hw : testOp n D W y = 1 :=
            word_apply_eq_one_of_profile_eq (tuple_adem n) (profile_pos x.val) hd y he
          rw [hw, mul_one, hf y x (profile_perm _ _ he), sub_self]
        · have hw : testOp n D W y = 0 :=
            word_apply_eq_zero_of_profile_lt (tuple_adem n) (profile_pos x.val) hd y hl
          have hy0 : f y = 0 := by
            by_contra hne
            exact hl.not_ge (hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
          rw [hw, mul_zero, hy0, sub_zero]
      have hsym : SymmetricTest (f - testOp n D U) := by
        intro y z hp
        exact congrArg₂ (· - ·) (hf y z hp) (testOp_symmetric U y z hp)
      obtain ⟨T, hT⟩ := ih (s.erase x) (Finset.erase_ssubset (hmem x le_rfl)) _ hsym
        (by
          intro y hy z hyz
          have hlt := (lt_of_not_ge fun hle => hy (hz y hle)).trans_le hyz
          exact Finset.mem_erase.mpr ⟨fun he => hlt.ne (congrArg (fun t => profile t.val) he.symm),
            hmem z hlt.le⟩)
      exact ⟨T + U, by rw [map_add, hT, sub_add_cancel]⟩
    · intro _
      refine ⟨0, ?_⟩
      rw [map_zero]
      funext x
      exact Eq.symm (of_not_not fun hx => h ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)

/-- Testing on the labelled product identifies operations with symmetric coefficients. -/
@[expose] public noncomputable def testOpEquiv (n D : ℕ) :
    OpSpan n D ≃ₗ[ZMod 2] symmetricTests n D :=
  LinearEquiv.ofBijective ((testOp n D).codRestrict (symmetricTests n D) testOp_symmetric)
    ⟨fun _ _ h => testOp_injective (congrArg Subtype.val h), by
      intro f
      obtain ⟨T, hT⟩ := exists_testOp f.val f.property
      exact ⟨T, Subtype.ext hT⟩⟩

@[simp] public theorem testOpEquiv_apply {n D : ℕ} (T : OpSpan n D) :
    (testOpEquiv n D T).val = testOp n D T := rfl

/-- The inverse realizes the prescribed coefficients on the tuple action. -/
@[simp] public theorem testOp_testOpEquiv_symm {n D : ℕ} (f : symmetricTests n D) :
    testOp n D ((testOpEquiv n D).symm f) = f.val :=
  congrArg Subtype.val ((testOpEquiv n D).apply_symm_apply f)

end HigherToposTheory.WielandUnstableSquares
