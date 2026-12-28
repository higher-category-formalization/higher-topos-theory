module

public import HigherToposTheory.Chapter7.WielandFreeCover
public import HigherToposTheory.Chapter7.WielandUnstableKernel
import HigherToposTheory.Chapter7.WielandMapDescent

/-!
# Square defects on the first syzygy

For the mapping fiber in HTT Warning 7.2.2.31, the image of the base pullback
is stable under squares. Passing to the cokernel tests compatibility modulo
this image without requiring the pullback to be injective.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A graded linear family commutes with squares modulo the image of `p` exactly
when its free extension carries the kernel of the cover into that image. -/
theorem square_defect_iff_kernel {M A B : UnstableModule} (p : A.Hom B)
    (v : ∀ k, M.grade k →ₗ[ZMod 2] B.grade k) :
    (∀ i k a, v (k + i) (M.sq i k a) - B.sq i k (v k a) ∈ LinearMap.range (p.map (k + i))) ↔
    (∀ k z, (freeLift (fun j : Σ k, M.grade k => j.1) B (fun j => v j.1 j.2)).map k
      ((kerIn (coverMap M)).map k z) ∈ LinearMap.range (p.map k)) := by
  let d := fun j : Σ k, M.grade k => j.1
  let q := quotientMap p
  let D := freeLift d B (fun j => v j.1 j.2)
  have defect (i k) (a : M.grade k) :
      v (k + i) (M.sq i k a) - B.sq i k (v k a) ∈ LinearMap.range (p.map (k + i)) ↔
      q.map (k + i) (v (k + i) (M.sq i k a)) = (coker p).sq i k (q.map k (v k a)) := by
    refine (quotientMap_exact p (k + i) _).symm.trans ?_
    rw [map_sub, sub_eq_zero, ← q.comm_sq]
  constructor
  · intro h k z
    let g : M.Hom (coker p) :=
      ⟨fun k => (q.map k).comp (v k), fun i k a => (defect i k a).mp (h i k a)⟩
    have factor := free_ext d (coker p) (BrownGitler.precomp D q)
      (BrownGitler.precomp (coverMap M) g) (by
        intro j
        change q.map (d j) (D.map (d j) (freeGen d j)) =
          g.map (d j) ((coverMap M).map (d j) (freeGen d j))
        unfold D coverMap
        rw [freeLift_gen, freeLift_gen]
        rfl)
    apply (quotientMap_exact p k _).mp
    refine (factor k ((kerIn (coverMap M)).map k z)).trans ?_
    change g.map k ((coverMap M).map k ((kerIn (coverMap M)).map k z)) = 0
    rw [(kerIn_exact (coverMap M) k _).mpr ⟨z, rfl⟩, map_zero]
  · intro h i k a
    obtain ⟨g, hg⟩ := descend_exact (kerIn (coverMap M)) (coverMap M)
      (kerIn_exact (coverMap M)) (coverMap_onto M) (BrownGitler.precomp D q)
      (fun l z => (quotientMap_exact p l _).mpr (h l z))
    have eval (l) (x : M.grade l) : g.map l x = q.map l (v l x) := by
      have e := hg l (freeGen d ⟨l, x⟩)
      change g.map l ((coverMap M).map l (freeGen d ⟨l, x⟩)) =
        q.map l (D.map l (freeGen d ⟨l, x⟩)) at e
      unfold coverMap D at e
      rwa [freeLift_gen d M (fun j => j.2) ⟨l, x⟩,
        freeLift_gen d B (fun j => v j.1 j.2) ⟨l, x⟩] at e
    apply (defect i k a).mpr
    rw [← eval, ← eval, g.comm_sq]

end HigherToposTheory.WielandTower
