module

public import HigherToposTheory.Chapter7.WielandUnstableQuotient

/-!
# Lifting maps into the kernel of an unstable module map

In the dimension shift for the Wieland example (HTT Warning 7.2.2.31), a
corrected cochain takes values in the kernel of the coefficient projection.
Exactness identifies that kernel with the image of the coefficient inclusion.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- A map killed by `v` factors through the injection `u` of an exact pair.
Injectivity in the output degree forces the linear lifts to commute with squares. -/
theorem lift_exact {A B C D : UnstableModule} (u : A.Hom B) (v : B.Hom C)
    (hu : ∀ k, Function.Injective (u.map k))
    (he : ∀ k, Function.Exact (u.map k) (v.map k))
    (f : D.Hom B) (h : ∀ k x, v.map k (f.map k x) = 0) :
    ∃ g : D.Hom A, ∀ k x, u.map k (g.map k x) = f.map k x := by
  let g (k : ℕ) : D.grade k →ₗ[ZMod 2] A.grade k :=
    (LinearEquiv.ofInjective (u.map k) (hu k)).symm.toLinearMap.comp
      ((f.map k).codRestrict (u.map k).range fun x => (he k _).mp (h k x))
  have hg (k : ℕ) (x : D.grade k) : u.map k (g k x) = f.map k x :=
    LinearEquiv.ofInjective_symm_apply (u.map k) (h := hu k) ⟨_, (he k _).mp (h k x)⟩
  refine ⟨⟨g, ?_⟩, hg⟩
  intro i k x
  apply hu (k + i)
  rw [hg, u.comm_sq, hg, f.comm_sq]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
