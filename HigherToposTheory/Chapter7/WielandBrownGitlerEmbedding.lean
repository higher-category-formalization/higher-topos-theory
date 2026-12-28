module

public import HigherToposTheory.Chapter7.BrownGitlerExtension
public import HigherToposTheory.Chapter7.WielandUnstableProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite Brown–Gitler embeddings

For the Sullivan argument in HTT Warning 7.2.2.31, a bounded unstable module
with finite grades embeds in a finite product of Brown–Gitler modules with
the same degree bound. Indexing by all functionals avoids choosing bases.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- Embed a module supported in degrees at most `B` into a finite product of
`J(n)` with `n ≤ B`. In degree `k ≤ B`, evaluation of the factors indexed by
`k` recovers every linear functional on that grade. -/
theorem exists_brownGitler_embedding (M : UnstableModule) (B : ℕ)
    (h : ∀ k, B < k → Subsingleton (M.grade k)) (hf : ∀ k, Finite (M.grade k)) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℕ), (∀ a, n a ≤ B) ∧
      ∃ i : M.Hom (piModule fun a => BrownGitler.representer (n a)),
        ∀ k, Function.Injective (i.map k) := by
  let ι := Σ k : Fin (B + 1), M.grade k.val →ₗ[ZMod 2] ZMod 2
  have finiteDual (k : ℕ) : Finite (M.grade k →ₗ[ZMod 2] ZMod 2) := by
    have := hf k
    exact Finite.of_injective (fun f : M.grade k →ₗ[ZMod 2] ZMod 2 => ⇑f) DFunLike.coe_injective
  let n : ι → ℕ := fun a => a.1.val
  let J := fun a => BrownGitler.representer (n a)
  let f : ∀ a, M.Hom (J a) := fun a => BrownGitler.classify (n a) M a.2
  refine ⟨ι, inferInstance, n, fun a => Nat.le_of_lt_succ a.1.isLt, piLift f, ?_⟩
  intro k x y hxy
  by_cases hk : B < k
  · exact (h k hk).elim x y
  apply Module.eval_apply_injective (ZMod 2)
  apply LinearMap.ext
  intro φ
  let a : ι := ⟨⟨k, Nat.lt_succ_of_le (Nat.le_of_not_gt hk)⟩, φ⟩
  have ha : (f a).map k x = (f a).map k y := congrFun hxy a
  change φ x = φ y
  rw [← BrownGitler.evaluation_classify k M φ]
  exact congrArg (BrownGitler.evaluation k) ha

end HigherToposTheory.WielandUnstableSquares.TensorResolution
