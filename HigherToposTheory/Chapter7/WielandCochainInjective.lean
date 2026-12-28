module

public import HigherToposTheory.Chapter7.WielandCochain
public import HigherToposTheory.Chapter7.WielandMapDescent

/-!
# Positive-degree cochains with injective coefficients

In the dimension shift of Strom, Theorem 19 (HTT Warning 7.2.2.31), embedding
the coefficients into an injective target makes every positive-degree cocycle
a coboundary. Exactness identifies the cokernel of the incoming differential
with the image of the outgoing differential, across which we extend the cocycle.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Every positive-degree cocycle with values in an injective target is a coboundary. -/
theorem Resolution.injective_boundary {M I : UnstableModule} (R : Resolution M) (s : ℕ)
    (hI : InjectiveTarget I) (f : (R.P (s + 1)).Hom I) (hf : R.Cycle (s + 1) f) :
    R.Boundary (s + 1) f := by
  obtain ⟨i, hi⟩ := map_out_of_coker (R.d (s + 1)) (R.d s)
    (fun k => (R.exact s k).apply_apply_eq_zero)
  obtain ⟨g, hg⟩ := map_out_of_coker (R.d (s + 1)) f hf
  have hinj (k) : Function.Injective (i.map k) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := quotientMap_surjective (R.d (s + 1)) k y
    rw [hi] at hy
    exact (quotientMap_exact (R.d (s + 1)) k x).mpr ((R.exact s k x).mp hy)
  obtain ⟨p, hp⟩ := hI _ _ i hinj g
  refine ⟨p, fun k x => ?_⟩
  rw [← hi k x, hp, hg]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
