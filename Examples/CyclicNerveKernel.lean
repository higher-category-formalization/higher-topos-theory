module
import HigherToposTheory.Chapter7.CyclicNerveKernel
open HigherToposTheory.ClassifyingSteenrod HigherToposTheory.SimplicialSteenrod
open HigherToposTheory.WielandUnstableSquares

private noncomputable def gen (n : ℕ) : nerveModule.grade n :=
  (Quotient.mk _ (barCocycle2 n) : Mod2Cohomology B2 n)


/-- The unit of the unreduced cohomology is detected at the basepoint. -/
example : mod2CohomologyMap basepoint 0 (gen 0) ≠ 0 := by
  intro h
  exact barCocycle2_class_ne_zero 0 ((basepoint_kernel_iff 0 _).mp h rfl)

/-- The degree-one generator survives in the kernel and has nonzero top square. -/
example : ∃ x : positiveNerve.grade 1,
    positiveInclusion.map 1 x = gen 1 ∧
    mod2CohomologyMap basepoint 1 (positiveInclusion.map 1 x) = 0 ∧
    positiveNerve.sq 1 1 x ≠ 0 := by
  have h : gen 1 ∈ positiveGrade 1 :=
    (mem_positiveGrade 1 _).mpr fun h => by contradiction
  refine ⟨⟨_, h⟩, rfl, (mem_positiveGrade_iff_basepoint 1 _).mp h, ?_⟩
  intro hz
  have hx := positive_topSq_injective 1 (hz.trans (map_zero _).symm)
  exact barCocycle2_class_ne_zero 1 (congrArg (positiveInclusion.map 1) hx |>.trans
    (map_zero _))

/-- The identity on the kernel extends over its inclusion into the full
cohomology. This uses the polynomial comparison on all grades at once. -/
example : ∃ e : nerveModule.Hom positiveNerve,
    ∀ n x, e.map n (positiveInclusion.map n x) = x := by
  let ident : positiveNerve.Hom positiveNerve :=
    ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩
  exact extendIntoPositiveNerve (M := positiveNerve) (N := nerveModule)
    positiveInclusion ident toPolynomial (fun _ _ => rfl)
