module

import HigherToposTheory.Chapter7.BrownGitlerExtension
import HigherToposTheory.Chapter7.WielandPolynomialSquares
import HigherToposTheory.Chapter7.WielandPolynomialTensor

/-!
# The constant summand survives in the full polynomial tensor

The identity functional on degree zero of the polynomial module detects
a class in J(0). Tensoring it with the constant monomial preserves it.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open BrownGitler

private def constantMap (d : ℕ) :
    (representer 0).grade d →ₗ[ZMod 2] (polynomialTensor (representer 0)).grade d :=
  tensorPure (representer 0).toSquareAction d (Fin.last d)

private def constantInclusion : (representer 0).Hom (polynomialTensor (representer 0)) where
  map := constantMap
  comm_sq i d x := by
    cases i with
    | zero =>
      rw [(representer 0).sq_zero, (polynomialTensor (representer 0)).sq_zero]
      rfl
    | succ i =>
      cases d with
      | zero =>
        rw [(representer 0).unstable (Nat.succ_pos i), map_zero,
          (polynomialTensor (representer 0)).unstable (Nat.succ_pos i)]
      | succ d =>
        have := subsingleton_grade (n := 0) (Nat.succ_pos d)
        rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]

example :
    (∀ k, 0 < k → Subsingleton ((representer 0).grade k)) ∧
      ∃ f : (representer 0).Hom (polynomialTensor (representer 0)),
        ∃ x : (representer 0).grade 0, f.map 0 x ≠ 0 := by
  let φ : polynomialModule.grade 0 →ₗ[ZMod 2] ZMod 2 := LinearMap.id
  let x := (classify 0 polynomialModule φ).map 0 (1 : ZMod 2)
  have hx : BrownGitler.evaluation 0 x = 1 :=
    LinearMap.congr_fun (evaluation_classify 0 polynomialModule φ) (1 : ZMod 2)
  refine ⟨fun _ => subsingleton_grade, constantInclusion, x, fun h => ?_⟩
  have hz := congrArg (tensorProj (representer 0).toSquareAction 0 (Fin.last 0)) h
  change tensorProj (representer 0).toSquareAction 0 (Fin.last 0) (tensorPure _ 0 (Fin.last 0) x) =
    tensorProj (representer 0).toSquareAction 0 (Fin.last 0) 0 at hz
  rw [map_zero, tensorProj, LinearMap.proj_apply, tensorPure, LinearMap.single_apply,
    Pi.single_eq_same] at hz
  exact one_ne_zero (hx.symm.trans (by rw [hz, map_zero]))

end HigherToposTheory.WielandUnstableSquares.TensorResolution
