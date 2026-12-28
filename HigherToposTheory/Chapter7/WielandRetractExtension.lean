module

public import HigherToposTheory.Chapter7.CyclicNervePolynomial

/-!
# Extending maps into a retract of the cyclic nerve cohomology

A solution in the full polynomial module gives a solution in any unstable
module split off from the nerve cohomology by square-preserving maps.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

private def compose {A B C : SquareAction} (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  map n := (g.map n).comp (f.map n)
  comm_sq i n x := by simp only [LinearMap.comp_apply, f.comm_sq, g.comm_sq]

/-- Postcompose a supplied extension with the retraction. The map along
which we extend need not be injective. -/
theorem extendIntoRetract {M N R P : UnstableModule} (i : M.Hom N) (f : M.Hom R)
    (s : R.Hom P) (r : P.Hom R) (h : ∀ n x, r.map n (s.map n x) = x)
    (g : N.Hom P) (hg : ∀ n x, g.map n (i.map n x) = s.map n (f.map n x)) :
    ∃ e : N.Hom R, ∀ n x, e.map n (i.map n x) = f.map n x := by
  refine ⟨compose r g, fun n x => ?_⟩
  change r.map n (g.map n (i.map n x)) = _
  rw [hg, h]

/-- Reconstruct cohomology classes from a polynomial extension and project
them onto the given retract of the cyclic nerve cohomology. -/
theorem extendIntoNerveRetract {M N R : UnstableModule} (i : M.Hom N) (f : M.Hom R)
    (s : R.Hom nerveModule) (r : nerveModule.Hom R) (h : ∀ n x, r.map n (s.map n x) = x)
    (g : N.Hom polynomialModule)
    (hg : ∀ n x, g.map n (i.map n x) = toPolynomial.map n (s.map n (f.map n x))) :
    ∃ e : N.Hom R, ∀ n x, e.map n (i.map n x) = f.map n x := by
  refine extendIntoRetract (P := polynomialModule) i f (compose toPolynomial s)
    (compose r fromPolynomial) ?_ g hg
  intro n x
  exact (congrArg (r.map n) (fromPolynomial_toPolynomial n (s.map n x))).trans (h n x)

end HigherToposTheory.WielandUnstableSquares
