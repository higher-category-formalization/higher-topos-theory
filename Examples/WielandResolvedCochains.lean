module

import HigherToposTheory.Chapter7.WielandResolvedCochains

/-!
# A nonzero coboundary on the free resolution

The generator indexed by the zero element in degree two lies in the
augmentation kernel. A map out of the free cover can nevertheless send
this generator to the tensor of the first monomial with the degree-one class.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

example :
    let R := projectiveResolution (single 1)
    ∃ f : (R.P 1).Hom (positivePolynomialTensor (single 1)),
      R.Cycle 1 f ∧ R.Boundary 1 f ∧ ∃ x, f.map 2 x ≠ 0 := by
  let R := projectiveResolution (single 1)
  let T := positivePolynomialTensor (single 1)
  let y : T.grade 2 :=
    ⟨tensorPure (single 1).toSquareAction 2 1 (singleClass 1), by
      rw [mem_positiveTensorGrade, tensorPure, LinearMap.single_apply,
        Pi.single_eq_of_ne (by decide)]⟩
  have hy : y ≠ 0 := by
    intro h
    apply singleClass_ne_zero 1
    have he := congrArg (fun z : T.grade 2 => z.val 1) h
    change tensorPure _ 2 1 (singleClass 1) 1 = 0 at he
    simpa only [tensorPure, LinearMap.single_apply, Pi.single_eq_same] using he
  let d := fun p : Σ n, (single 1).grade n => p.1
  let i : Σ n, (single 1).grade n := ⟨2, 0⟩
  have ha : R.aug.map 2 (freeGen d i) = 0 :=
    freeLift_gen d (single 1) (fun p => p.2) i
  obtain ⟨x, hx⟩ := (R.at_zero 2 _).mp ha
  let v : ∀ p, T.grade (d p) := fun p => if h : 2 = d p then h ▸ y else 0
  let g : (R.P 0).Hom T := freeLift d T v
  let f := BrownGitler.precomp (R.d 0) g
  have hc : R.Cycle 1 f := by
    intro k z
    change g.map k ((R.d 0).map k ((R.d 1).map k z)) = 0
    rw [((R.exact 0 k _).mpr ⟨z, rfl⟩), map_zero]
  refine ⟨f, hc, R.single_boundary (single_above 1) 1 0 f hc, x, ?_⟩
  change g.map 2 ((R.d 0).map 2 x) ≠ 0
  rw [hx]
  exact (freeLift_gen d T v i).trans_ne hy

end HigherToposTheory.WielandUnstableSquares.TensorResolution
