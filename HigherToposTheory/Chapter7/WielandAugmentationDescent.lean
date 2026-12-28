module

public import HigherToposTheory.Chapter7.WielandFreeCover
public import HigherToposTheory.Chapter7.WielandUnstableKernel
import HigherToposTheory.Chapter7.WielandMapDescent
import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# Descent of the initial projected evaluation

For HTT Warning 7.2.2.31, the first projection kills the evaluated relations
of the free cover. Restriction to the comparison target detects the remaining
classes without any generation assumption on the ambient module.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The projected evaluation has exactly the augmentation kernel and descends
to a map whose restriction is the given injection. -/
theorem augmentation_descent {M B F Z : UnstableModule}
    (A : (freeCover M).Hom B) (p : B.Hom F) (r : F.Hom Z) (L : M.Hom Z)
    (hL : ∀ k, Function.Injective (L.map k))
    (hr : ∀ k a, r.map k (p.map k (A.map k a)) = L.map k ((coverMap M).map k a))
    (hk : ∀ k a, p.map k (A.map k ((kerIn (coverMap M)).map k a)) = 0) :
    (∀ k a, p.map k (A.map k a) = 0 ↔ (coverMap M).map k a = 0) ∧
      ∃ S : M.Hom F, (∀ k a, S.map k ((coverMap M).map k a) = p.map k (A.map k a)) ∧
        ∀ k x, r.map k (S.map k x) = L.map k x := by
  obtain ⟨S, hS⟩ := descend_exact (kerIn (coverMap M)) (coverMap M)
    (kerIn_exact _) (coverMap_onto M) (BrownGitler.precomp A p) hk
  refine ⟨?_, S, hS, ?_⟩
  · intro k a
    constructor
    · intro ha
      apply hL k
      rw [← hr, ha, map_zero, map_zero]
    · intro ha
      exact (hS k a).symm.trans (by rw [ha, map_zero])
  · intro k x
    obtain ⟨a, rfl⟩ := coverMap_onto M k x
    rw [hS]
    exact hr k a

end HigherToposTheory.WielandTower
