module

import HigherToposTheory.Chapter1.SingularKanComplex

open CategoryTheory Convexity Opposite HigherToposTheory
open scoped BigOperators Simplicial

namespace B43Regression

private noncomputable def movingSimplex (a : ℝ) :
    (Δ[2] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of ℝ) :=
  (singularSimplexEquiv (TopCat.of ℝ) 2).symm
    ⟨fun t ↦ a + t.weights 1 + 2 * t.weights 2,
      (continuous_const.add (StdSimplex.continuous_weights_apply ℝ (1 : Fin 3))).add
        (continuous_const.mul (StdSimplex.continuous_weights_apply ℝ (2 : Fin 3)))⟩

private noncomputable def movingFace (a : ℝ) (j : Fin 3) (_ : j ≠ 1) :
    (Δ[1] : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of ℝ) :=
  SSet.stdSimplex.δ j ≫ movingSimplex a

private theorem movingFace_compatible (a : ℝ) :
    SSet.horn.IsCompatible (i := (1 : Fin 3)) (movingFace a) := by
  change SSet.horn.IsCompatible (i := (1 : Fin 3))
    (fun j _ ↦ SSet.stdSimplex.δ j ≫ movingSimplex a)
  simpa only [← Category.assoc, SSet.horn.ι_ι] using
    (SSet.horn.IsCompatible.of_hom (i := (1 : Fin 3)) (Λ[2, 1].ι ≫ movingSimplex a))

private theorem movingFace_value (a : ℝ) (j : Fin 3) (hj : j ≠ 1)
    (t : StdSimplex ℝ (Fin 2)) :
    singularSimplexEquiv (TopCat.of ℝ) 1 (movingFace a j hj) t =
      a + (t.map j.succAbove).weights 1 + 2 * (t.map j.succAbove).weights 2 := by
  rw [movingFace]
  have faceEval :
      singularSimplexEquiv (TopCat.of ℝ) 1 (SSet.stdSimplex.δ j ≫ movingSimplex a) t =
        singularSimplexEquiv (TopCat.of ℝ) 2 (movingSimplex a) (t.map j.succAbove) := by
    change (TopCat.of ℝ).toSSetObjEquiv _
      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ movingSimplex a)) t = _
    rw [← SSet.yonedaEquiv_naturality]
    rfl
  rw [faceEval, movingSimplex, Equiv.apply_symm_apply]
  rfl

private theorem movingFace_continuous (j : Fin 3) (hj : j ≠ 1) :
    Continuous (fun z : ℝ × StdSimplex ℝ (Fin 2) ↦
      singularSimplexEquiv (TopCat.of ℝ) 1 (movingFace z.1 j hj) z.2) := by
  rw [show (fun z : ℝ × StdSimplex ℝ (Fin 2) ↦
      singularSimplexEquiv (TopCat.of ℝ) 1 (movingFace z.1 j hj) z.2) =
      (fun z : ℝ × StdSimplex ℝ (Fin 2) ↦ z.1 +
        (z.2.map j.succAbove).weights 1 + 2 * (z.2.map j.succAbove).weights 2) from
    funext (fun z ↦ movingFace_value z.1 j hj z.2)]
  have hm := (StdSimplex.continuous_map ℝ j.succAbove).comp
    (continuous_snd : Continuous (Prod.snd : ℝ × StdSimplex ℝ (Fin 2) → StdSimplex ℝ (Fin 2)))
  exact (continuous_fst.add ((StdSimplex.continuous_weights_apply ℝ (1 : Fin 3)).comp hm)).add
    (continuous_const.mul ((StdSimplex.continuous_weights_apply ℝ (2 : Fin 3)).comp hm))

/-- Fill the two overlapping retained faces of a moving singular two-horn.
The same filler varies with the parameter and cannot be constant.
Its values lie between the extrema of the faces at the current parameter. -/
theorem movingHorn :
    ∃ g : C(ℝ × StdSimplex ℝ (Fin 3), ℝ),
      (∀ a, g (a, StdSimplex.single 0) = a) ∧
      (∀ a, g (a, StdSimplex.single 1) = a + 1) ∧
      (∀ a, g (a, StdSimplex.single 2) = a + 2) ∧
      g (2, StdSimplex.single 1) ≠ g (5, StdSimplex.single 1) ∧
      (∀ a t, a ≤ g (a, t) ∧ g (a, t) ≤ a + 2) := by
  obtain ⟨g, faces, image⟩ :=
    exists_parametrized_singular_hornFiller (A := ℝ) (TopCat.of ℝ)
      movingFace movingFace_compatible movingFace_continuous
  have v0 (a : ℝ) : g (a, StdSimplex.single 0) = a := by
    have h := faces a (2 : Fin 3) (by decide) (StdSimplex.single (0 : Fin 2))
    rw [movingFace_value, StdSimplex.map_single] at h
    change g (a, StdSimplex.single 0) =
      a + (StdSimplex.single (R := ℝ) (0 : Fin 3)).weights 1 +
        2 * (StdSimplex.single (R := ℝ) (0 : Fin 3)).weights 2 at h
    simpa [StdSimplex.weights_single, Finsupp.single_apply] using h
  have v1 (a : ℝ) : g (a, StdSimplex.single 1) = a + 1 := by
    have h := faces a (2 : Fin 3) (by decide) (StdSimplex.single (1 : Fin 2))
    rw [movingFace_value, StdSimplex.map_single] at h
    change g (a, StdSimplex.single 1) =
      a + (StdSimplex.single (R := ℝ) (1 : Fin 3)).weights 1 +
        2 * (StdSimplex.single (R := ℝ) (1 : Fin 3)).weights 2 at h
    simpa [StdSimplex.weights_single, Finsupp.single_apply] using h
  have v2 (a : ℝ) : g (a, StdSimplex.single 2) = a + 2 := by
    have h := faces a (0 : Fin 3) (by decide) (StdSimplex.single (1 : Fin 2))
    rw [movingFace_value, StdSimplex.map_single] at h
    change g (a, StdSimplex.single 2) =
      a + (StdSimplex.single (R := ℝ) (2 : Fin 3)).weights 1 +
        2 * (StdSimplex.single (R := ℝ) (2 : Fin 3)).weights 2 at h
    simpa [StdSimplex.weights_single, Finsupp.single_apply] using h
  refine ⟨g, v0, v1, v2, ?_, ?_⟩
  · rw [v1, v1]
    norm_num
  · intro a t
    obtain ⟨j, hj, s, h⟩ := image a t
    rw [movingFace_value] at h
    rw [h]
    have ht := (s.map j.succAbove).total_of_fintype
    rw [Fin.sum_univ_three] at ht
    have h0 := (s.map j.succAbove).weights_nonneg 0
    have h1 := (s.map j.succAbove).weights_nonneg 1
    have h2 := (s.map j.succAbove).weights_nonneg 2
    constructor <;> linarith

end B43Regression
