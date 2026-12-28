module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Injectivity from Brown–Gitler representability

On the Sullivan route to HTT Warning 7.2.2.31, the Brown–Gitler module
represents the dual of evaluation in degree `n`. The extension argument
uses only this universal property and applies to any such representative.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- If evaluation at `e` identifies maps into `J` with degree-`n` functionals,
then maps into `J` extend across every degreewise injection. -/
theorem injective_of_bijective (n : ℕ) (J : UnstableModule)
    (e : J.grade n →ₗ[ZMod 2] ZMod 2)
    (h : ∀ M : UnstableModule, Function.Bijective (fun f : M.Hom J => e.comp (f.map n))) :
    ∀ M N : UnstableModule, ∀ i : M.Hom N, (∀ k, Function.Injective (i.map k)) →
      ∀ f : M.Hom J, ∃ g : N.Hom J, ∀ k x, g.map k (i.map k x) = f.map k x := by
  intro M N i hi f
  obtain ⟨r, hr⟩ := (i.map n).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hi n))
  obtain ⟨g, hg⟩ := (h N).surjective ((e.comp (f.map n)).comp r)
  dsimp only at hg
  let gi : M.Hom J := {
    map k := (g.map k).comp (i.map k)
    comm_sq a k x := by simp only [LinearMap.comp_apply, i.comm_sq, g.comm_sq]
  }
  have hgi : gi = f := by
    apply (h M).injective
    change e.comp ((g.map n).comp (i.map n)) = e.comp (f.map n)
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hr, LinearMap.comp_id]
  exact ⟨g, fun k x => congrArg (fun u : M.Hom J => u.map k x) hgi⟩

end HigherToposTheory.WielandUnstableSquares.BrownGitler
