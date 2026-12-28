module

public import HigherToposTheory.Chapter7.CyclicNerveBasepoint
public import HigherToposTheory.Chapter7.CyclicNervePositive
public import HigherToposTheory.Chapter7.CyclicNerveReduced
public import HigherToposTheory.Chapter7.WielandRetractExtension

/-!
# The reduced cohomology of the cyclic nerve

For the prime-two input to [Strom, Theorem 16 and §5.1](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=13),
we distinguish the kernel of restriction to a point from reducedness as an unstable
module. The latter excludes every nonzero suspension submodule. The extension
result below takes a solution in the full polynomial module as input.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

open ClassifyingSteenrod SimplicialSteenrod

/-- The positive summand is exactly the kernel of restriction to the given vertex. -/
theorem mem_positiveGrade_iff_basepoint (n : ℕ) (x : Mod2Cohomology B2 n) :
    x ∈ positiveGrade n ↔ mod2CohomologyMap basepoint n x = 0 :=
  (mem_positiveGrade n x).trans (basepoint_kernel_iff n x).symm

/-- The polynomial coordinates of the reduced classes are precisely the
positive-degree part, including the zero vector in degree zero. -/
theorem positive_polynomial_range (n : ℕ) (a : polynomialModule.grade n) :
    (∃ x : positiveNerve.grade n, toPolynomial.map n (positiveInclusion.map n x) = a) ↔
      (n = 0 → a = 0) := by
  constructor
  · rintro ⟨x, rfl⟩ hn
    have hx : positiveInclusion.map n x = 0 :=
      (mem_positiveGrade n _).mp (show positiveInclusion.map n x ∈ positiveGrade n from x.2) hn
    rw [hx, map_zero]
  · intro ha
    have hx : fromPolynomial.map n a ∈ positiveGrade n := by
      apply (mem_positiveGrade n _).mpr
      intro hn
      rw [ha hn, map_zero]
    exact ⟨⟨_, hx⟩, toPolynomial_fromPolynomial n a⟩

/-- The top square on reduced cohomology is injective in every degree. -/
theorem positive_topSq_injective (n : ℕ) : Function.Injective (positiveNerve.sq n n) :=
  topSq_injective_of_injective_to_nerveModule (M := positiveNerve)
    positiveInclusion (fun _ => fun _ _ h => Subtype.ext h) n

/-- In a suspension, degree zero vanishes and the top square of every
positive degree vanishes by instability one degree lower. Hence a suspension
submodule of reduced cohomology has trivial homogeneous pieces. -/
theorem suspension_submodule_trivial {M : UnstableModule} (f : M.Hom positiveNerve)
    (hf : ∀ n, Function.Injective (f.map n))
    (hzero : Subsingleton (M.grade 0))
    (hinst : ∀ i n, n < i → ∀ x : M.grade (n + 1), M.sq i (n + 1) x = 0)
    (n : ℕ) : Subsingleton (M.grade n) := by
  cases n with
  | zero => exact hzero
  | succ k =>
    constructor
    intro x y
    apply hf
    apply positive_topSq_injective
    rw [← f.comm_sq, ← f.comm_sq, hinst _ k (Nat.lt_succ_self k),
      hinst _ k (Nat.lt_succ_self k)]

/-- Transfer a solution of the polynomial extension problem to the actual
basepoint kernel, retaining the prescribed values on the original domain. -/
theorem extendIntoPositiveNerve {M N : UnstableModule} (i : M.Hom N) (f : M.Hom positiveNerve)
    (g : N.Hom polynomialModule)
    (hg : ∀ n x, g.map n (i.map n x) =
      toPolynomial.map n (positiveInclusion.map n (f.map n x))) :
    ∃ e : N.Hom positiveNerve, ∀ n x, e.map n (i.map n x) = f.map n x :=
  extendIntoNerveRetract (M := M) (N := N) (R := positiveNerve) i f
    positiveInclusion positiveProjection positiveProjection_positiveInclusion g hg

end HigherToposTheory.WielandUnstableSquares
