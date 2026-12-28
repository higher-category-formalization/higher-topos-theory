module

public import HigherToposTheory.Chapter7.WielandCochain

/-!
# Simultaneous correction of relations

For the Sullivan argument in HTT Warning 7.2.2.31, factor the pullback through
its image. Projectivity lifts a single primitive to a correction on all generators.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- The image-valued relation cochain is a boundary precisely when one correction
through `p` agrees with `D` on every relation. Only the inclusion `i` needs to be injective. -/
theorem relation_boundary_iff {M A B I : UnstableModule} (R : Resolution M) (s : ℕ)
    (p : A.Hom B) (q : A.Hom I) (i : I.Hom B)
    (hq : ∀ k, Function.Surjective (q.map k)) (hi : ∀ k, Function.Injective (i.map k))
    (hp : ∀ k x, i.map k (q.map k x) = p.map k x)
    (D : (R.P s).Hom B) (f : (R.P (s + 1)).Hom I)
    (hf : ∀ k x, i.map k (f.map k x) = D.map k ((R.d s).map k x)) :
    R.Boundary (s + 1) f ↔
      ∃ E : (R.P s).Hom A, ∀ k x,
        p.map k (E.map k ((R.d s).map k x)) = D.map k ((R.d s).map k x) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨E, hE⟩ := R.projective s A I q hq g
    refine ⟨E, fun k x => ?_⟩
    rw [← hp, hE, hg, hf]
  · rintro ⟨E, hE⟩
    refine ⟨BrownGitler.precomp E q, fun k x => hi k ?_⟩
    change i.map k (q.map k (E.map k ((R.d s).map k x))) = i.map k (f.map k x)
    rw [hp, hE, hf]

end HigherToposTheory.WielandUnstableSquares.TensorResolution
