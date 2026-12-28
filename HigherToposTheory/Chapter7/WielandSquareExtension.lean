module

public import HigherToposTheory.Chapter7.WielandFreeCover
public import HigherToposTheory.Chapter7.WielandUnstableKernel
import HigherToposTheory.Chapter7.WielandMapDescent
import HigherToposTheory.Chapter7.WielandMapDifference

/-!
# Simultaneous correction of squares

For the mapping fiber in the Sullivan argument for HTT Warning 7.2.2.31,
the free cover separates the choice of corrections on generators from the
condition that the corrected map descend to the given unstable module.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A graded family can be corrected modulo the image of `p` to commute with
all squares exactly when its free lift on the first syzygy agrees with the
composite of `p` and a map defined on the whole free cover. -/
theorem square_correction_iff_extension {M A B : UnstableModule} (p : A.Hom B)
    (v : ∀ k, M.grade k →ₗ[ZMod 2] B.grade k) :
    (∃ G : M.Hom B, ∀ k a, v k a - G.map k a ∈ LinearMap.range (p.map k)) ↔
    (∃ E : (freeCover M).Hom A, ∀ k z,
      p.map k (E.map k ((kerIn (coverMap M)).map k z)) =
        (freeLift (fun j : Σ k, M.grade k => j.1) B (fun j => v j.1 j.2)).map k
          ((kerIn (coverMap M)).map k z)) := by
  let d := fun j : Σ k, M.grade k => j.1
  let D := freeLift d B (fun j => v j.1 j.2)
  have hD (j) : D.map (d j) (freeGen d j) = v j.1 j.2 :=
    freeLift_gen d B (fun j => v j.1 j.2) j
  have hc (j) : (coverMap M).map (d j) (freeGen d j) = j.2 :=
    freeLift_gen d M (fun j => j.2) j
  constructor
  · rintro ⟨G, hG⟩
    choose x hx using fun j : Σ k, M.grade k => LinearMap.mem_range.mp (hG j.1 j.2)
    let E := freeLift d A x
    have he := free_ext d B (BrownGitler.precomp E p)
      (difference D (BrownGitler.precomp (coverMap M) G)) (by
        intro j
        change p.map (d j) ((freeLift d A x).map (d j) (freeGen d j)) =
          D.map (d j) (freeGen d j) - G.map (d j) ((coverMap M).map (d j) (freeGen d j))
        rw [freeLift_gen, hD, hc]
        exact hx j)
    refine ⟨E, fun k z => ?_⟩
    let y := (kerIn (coverMap M)).map k z
    calc
      _ = D.map k y - G.map k ((coverMap M).map k y) := he k y
      _ = D.map k y := by
        rw [show (coverMap M).map k y = 0 from (kerIn_exact (coverMap M) k).apply_apply_eq_zero z,
          map_zero, sub_zero]
  · rintro ⟨E, hE⟩
    obtain ⟨G, hG⟩ := descend_exact (kerIn (coverMap M)) (coverMap M)
      (kerIn_exact (coverMap M)) (coverMap_onto M) (difference D (BrownGitler.precomp E p))
      (fun k z => sub_eq_zero.mpr (hE k z).symm)
    refine ⟨G, fun k a => ?_⟩
    let j : Σ k, M.grade k := ⟨k, a⟩
    refine ⟨E.map k (freeGen d j), ?_⟩
    have h := hG (d j) (freeGen d j)
    rw [hc, difference_apply, hD] at h
    rw [eq_sub_iff_add_eq, add_comm]
    exact eq_sub_iff_add_eq.mp h

end HigherToposTheory.WielandTower
