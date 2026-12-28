module

public import HigherToposTheory.Chapter7.WielandProjectiveResolution

/-!
# The free resolution differential on generators

In the tower criterion for HTT Warning 7.2.2.31, the cochain comparison
can be checked on the homogeneous elements of the next syzygy. Each such
element indexes a generator and is itself a vector in the preceding free term.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The differential sends a generator of the next cover to the kernel vector
that indexes it, viewed in the current free term. -/
theorem projectiveResolution_d_gen (M : UnstableModule) (s : ℕ)
    (i : Σ k, (syzygy M (s + 1)).grade k) :
    ((projectiveResolution M).d s).map i.1 (freeGen Sigma.fst i) =
      (kerIn (coverMap (syzygy M s))).map i.1 i.2 :=
  congrArg ((kerIn (coverMap (syzygy M s))).map i.1)
    (freeLift_gen Sigma.fst (syzygy M (s + 1)) (fun p => p.2) i)

/-- A cochain agrees with the pullback of the preceding cochain exactly when
its generator values agree with the preceding cochain on the kernel vectors. -/
theorem projectiveResolution_d_eq_iff_gen (M : UnstableModule) (s : ℕ) {T : UnstableModule}
    (b : ((projectiveResolution M).P s).Hom T)
    (a : ((projectiveResolution M).P (s + 1)).Hom T) :
    (∀ k v, b.map k (((projectiveResolution M).d s).map k v) = a.map k v) ↔
      ∀ i : Σ k, (syzygy M (s + 1)).grade k,
        b.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
          a.map i.1 (freeGen Sigma.fst i) := by
  constructor
  · intro h i
    rw [← projectiveResolution_d_gen M s i]
    exact h _ _
  · intro h
    refine free_ext (fun i : Σ k, (syzygy M (s + 1)).grade k => i.1) T
      (BrownGitler.precomp ((projectiveResolution M).d s) b) a ?_
    intro i
    exact (congrArg (b.map i.1) (projectiveResolution_d_gen M s i)).trans (h i)

end HigherToposTheory.WielandTower
