module

public import HigherToposTheory.Chapter7.WielandLocallyFinite
public import HigherToposTheory.Chapter7.WielandProjectiveResolution
import HigherToposTheory.Chapter7.WielandFiniteFreeFamily

/-!
# Degreewise finiteness in the free resolution of an unstable module

For the tower in the Sullivan argument for HTT Warning 7.2.2.31, the generators
at each stage index a product of Eilenberg–MacLane spaces. Their degrees
need not be bounded.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open WielandTower

variable {M : UnstableModule}

private theorem grade_locallyFinite (hM : ∀ k, Finite (M.grade k)) :
    LocallyFinite (fun p : Σ n, M.grade n => p.1) := by
  intro k
  let f : M.grade k → {p : Σ n, M.grade n // p.1 = k} := fun x => ⟨⟨k, x⟩, rfl⟩
  refine Finite.of_surjective f ?_
  rintro ⟨⟨n, x⟩, rfl⟩
  exact ⟨x, rfl⟩

/-- The free cover has one generator per homogeneous element. -/
theorem freeCover_finite (hM : ∀ k, Finite (M.grade k)) (k : ℕ) :
    Finite ((freeCover M).grade k) :=
  freeOn_finite (grade_locallyFinite hM) k

/-- Each successive syzygy embeds degreewise in the preceding free cover. -/
theorem syzygy_finite (hM : ∀ k, Finite (M.grade k)) (s k : ℕ) :
    Finite ((syzygy M s).grade k) := by
  induction s generalizing k with
  | zero => exact hM k
  | succ s ih =>
    have : Finite ((freeCover (syzygy M s)).grade k) := freeCover_finite ih k
    exact Finite.of_injective _ (kerIn_injective (coverMap (syzygy M s)) k)

/-- The generators at each stage index a locally finite family of degrees. -/
theorem syzygy_locallyFinite (hM : ∀ k, Finite (M.grade k)) (s : ℕ) :
    LocallyFinite (fun p : Σ n, (syzygy M s).grade n => p.1) :=
  grade_locallyFinite (syzygy_finite hM s)

/-- Every term of the projective resolution is finite in each degree. -/
theorem projectiveResolution_finite (hM : ∀ k, Finite (M.grade k)) (s k : ℕ) :
    Finite (((projectiveResolution M).P s).grade k) :=
  freeCover_finite (syzygy_finite hM s) k

end HigherToposTheory.WielandUnstableSquares.TensorResolution
