module

public import HigherToposTheory.Chapter7.WielandMapDescent
import HigherToposTheory.Chapter7.BrownGitlerDetection
import HigherToposTheory.Chapter7.WielandUnstableKernel

/-!
# A section of the comparison on the image of base pullback

For HTT Warning 7.2.2.31, let `p` be pullback to the mapping fiber and `r`
restriction to the original target. The kernel condition of Miller (1.6)
allows `p` to descend along the surjective composite, giving one section
compatible with all squares.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Restriction has a section taking values in the image of `p` and recovering
every class in that image from its restriction. -/
theorem comparison_section {A B C : UnstableModule} (p : A.Hom B) (r : B.Hom C)
    (hsur : ∀ k, Function.Surjective ((r.map k).comp (p.map k)))
    (hker : ∀ k a, r.map k (p.map k a) = 0 → p.map k a = 0) :
    ∃ S : C.Hom B, (∀ k a, S.map k (r.map k (p.map k a)) = p.map k a) ∧
      (∀ k z, r.map k (S.map k z) = z) ∧
      ∀ k z, S.map k z ∈ LinearMap.range (p.map k) := by
  let q := BrownGitler.precomp p r
  obtain ⟨S, hS⟩ := descend_exact (kerIn q) q (kerIn_exact q) hsur p
    (fun k x => hker k _ x.property)
  refine ⟨S, hS, ?_, ?_⟩
  · intro k z
    obtain ⟨a, rfl⟩ := hsur k z
    exact congrArg (r.map k) (hS k a)
  · intro k z
    obtain ⟨a, rfl⟩ := hsur k z
    exact ⟨a, (hS k a).symm⟩

end HigherToposTheory.WielandTower
