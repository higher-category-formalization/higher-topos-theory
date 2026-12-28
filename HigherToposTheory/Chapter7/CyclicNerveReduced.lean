module

public import HigherToposTheory.Chapter7.CyclicNervePolynomial

/-!
# Top squares on the cyclic nerve

For the reducedness clause of [Strom, Theorem 16](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=13)
at two, §5.1 and footnote 7 on p. 183 characterize reducedness by the absence
of nonzero suspension submodules. We prove the obstruction already for the
full simplicial cohomology module. Top-square injectivity passes to any
submodule, in particular to the kernel of restriction to a vertex.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

/-- In polynomial coordinates the top square has coefficient `n.choose n = 1`,
including in degree zero. -/
theorem nerveModule_topSq_injective (n : ℕ) : Function.Injective (nerveModule.sq n n) := by
  intro x y h
  have e := congrArg (toPolynomial.map (n + n)) h
  rw [toPolynomial.comm_sq, toPolynomial.comm_sq] at e
  apply Function.LeftInverse.injective (fromPolynomial_toPolynomial n)
  change (n.choose n : ZMod 2) • (toPolynomial.map n x : ZMod 2) =
    (n.choose n : ZMod 2) • (toPolynomial.map n y : ZMod 2) at e
  simpa only [Nat.choose_self, Nat.cast_one, one_smul] using e

variable {M : UnstableModule}

/-- A degreewise inclusion into the nerve detects equality after the top square. -/
theorem topSq_injective_of_injective_to_nerveModule (f : M.Hom nerveModule)
    (hf : ∀ n, Function.Injective (f.map n)) (n : ℕ) : Function.Injective (M.sq n n) := by
  intro x y h
  apply hf n
  apply nerveModule_topSq_injective n
  rw [← f.comm_sq, ← f.comm_sq, h]

/-- Every map from a module with vanishing top squares vanishes degreewise. -/
theorem map_to_nerveModule_eq_zero_of_topSq_eq_zero (f : M.Hom nerveModule)
    (htop : ∀ n (x : M.grade n), M.sq n n x = 0) (n : ℕ) : f.map n = 0 := by
  apply LinearMap.ext
  intro x
  apply nerveModule_topSq_injective n
  rw [← f.comm_sq, htop, map_zero, LinearMap.zero_apply, map_zero]

/-- A suspension has trivial degree zero and obeys instability in degree `n`
on its grade `n + 1`. Only these two consequences are needed. -/
theorem map_to_nerveModule_eq_zero_of_desuspended_instability (f : M.Hom nerveModule)
    (hzero : Subsingleton (M.grade 0))
    (hinst : ∀ i n, n < i → ∀ x : M.grade (n + 1), M.sq i (n + 1) x = 0)
    (n : ℕ) : f.map n = 0 := by
  refine map_to_nerveModule_eq_zero_of_topSq_eq_zero f ?_ n
  rintro (_ | k) x
  · exact hzero.elim _ _
  · exact hinst _ k (Nat.lt_succ_self k) x

end HigherToposTheory.WielandUnstableSquares
