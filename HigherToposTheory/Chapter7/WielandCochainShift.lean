module

public import HigherToposTheory.Chapter7.WielandCochainInjective
public import HigherToposTheory.Chapter7.WielandCochainCorrection
public import HigherToposTheory.Chapter7.WielandMapLift

/-!
# Dimension shifting for cochains of unstable modules

For the vanishing criterion in Strom's Theorem 19 (HTT Warning 7.2.2.31),
first take a primitive in the injective middle term. Its projection is a
cocycle one degree lower. Correcting the primitive without changing its coboundary
allows it to factor through the original coefficient module.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- For a short exact sequence with injective middle term, vanishing in degree
`s` for the quotient implies vanishing in degree `s + 1` for the kernel. -/
theorem Resolution.shift {M A I Q : UnstableModule} (R : Resolution M) (s : ℕ)
    (u : A.Hom I) (v : I.Hom Q) (hu : ∀ k, Function.Injective (u.map k))
    (he : ∀ k, Function.Exact (u.map k) (v.map k))
    (hv : ∀ k, Function.Surjective (v.map k)) (hI : InjectiveTarget I)
    (ih : ∀ g : (R.P s).Hom Q, R.Cycle s g → R.Boundary s g)
    (f : (R.P (s + 1)).Hom A) (hf : R.Cycle (s + 1) f) : R.Boundary (s + 1) f := by
  have huf : R.Cycle (s + 1) (BrownGitler.precomp f u) := by
    intro k x
    change u.map k (f.map k _) = 0
    rw [hf k x, map_zero]
  obtain ⟨g, hg⟩ := R.injective_boundary s hI (BrownGitler.precomp f u) huf
  have hvg : R.Cycle s (BrownGitler.precomp g v) := by
    intro k x
    change v.map k (g.map k _) = 0
    rw [hg k x]
    exact (he k).apply_apply_eq_zero (f.map k x)
  obtain ⟨g₀, hker, hd⟩ := R.correct s v hv g (ih _ hvg)
  obtain ⟨a, ha⟩ := lift_exact u v hu he g₀ hker
  refine ⟨a, fun k x => hu k ?_⟩
  exact (ha k _).trans ((hd k x).trans (hg k x))

end HigherToposTheory.WielandUnstableSquares.TensorResolution
