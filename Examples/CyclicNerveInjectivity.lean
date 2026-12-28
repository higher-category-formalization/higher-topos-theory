module

import HigherToposTheory.Chapter7.CyclicNerveInjectivity
import HigherToposTheory.Chapter7.BrownGitlerExtension
import HigherToposTheory.Chapter7.BrownGitlerPairing

open HigherToposTheory.WielandUnstableSquares
open HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- Extend any map out of the positive part across the missing constant term. -/
example (n : ℕ) (f : positiveNerve.Hom (representer n)) :
    ∃ g : nerveModule.Hom (representer n),
      ∀ k x, g.map k (positiveInclusion.map k x) = f.map k x :=
  representer_injective n _ _ positiveInclusion (fun _ => Subtype.val_injective) f

/-- A simultaneous test at arbitrary words, with no admissibility hypothesis. -/
example (k n : ℕ)
    (F : Submodule.span (ZMod 2) (Set.range (word k n)) →ₗ[ZMod 2] ZMod 2) :
    ∃ x : (representer n).grade k, ∀ w, evaluation n (word k n w (representer n) x) =
      F ⟨word k n w, Submodule.subset_span (Set.mem_range_self w)⟩ :=
  ⟨_, operationEquiv_symm_word k n F⟩

/-- An arbitrary endomorphism of the reduced module extends to all cohomology. -/
example (f : positiveNerve.Hom positiveNerve) :
    ∃ g : nerveModule.Hom positiveNerve,
      ∀ k x, g.map k (positiveInclusion.map k x) = f.map k x :=
  positiveNerve_injective _ _ positiveInclusion (fun _ => Subtype.val_injective) f
