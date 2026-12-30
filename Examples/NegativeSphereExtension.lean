module

import HigherToposTheory.Chapter7.NegativeSphereExtension

/-!
# Examples for the `(-1)`-sphere extension property (HTT 7.2.3.7, `n = -1`)

Regression examples exercising `HigherToposTheory.Chapter7.NegativeSphereExtension`:
- Positive witness (`Empty` and universe-polymorphic `ULift.{u} Empty`): the literal `(-1)`-sphere
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` is empty, `coveringDim Empty = ⊥`, and every
  continuous map from a closed subset of `Empty` into `Sᵐ` (`m : WithBot ℕ`) has a unique
  continuous extension.
- Discriminating control (`Bool`): discrete `Bool` has the sphere extension property for every
  natural-number sphere `Sᵐ` (`m : ℕ`) — witnessed concretely by extending a non-constant map into
  `S⁰` — yet FAILS `HasSphereExtensionPropertyWithBot Bool ⊥` because the unique continuous map
  `∅ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` does not extend to `Bool`.
- Non-Hausdorff control (`Bool` with indiscrete topology `⊤`): `coveringDim_eq_bot_iff_hasSphereExtensionPropertyWithBot_bot`
  and `hasSphereExtensionPropertyWithBot_bot_iff_isEmpty` apply with no separation hypothesis.
-/

open HigherToposTheory

universe u

namespace HigherToposTheory.Examples.NegativeSphereExtension

noncomputable section

/-- The literal `(-1)`-sphere is empty. -/
example : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  isEmpty_sphere_finZero

/-- `Empty` has covering dimension `⊥` and the sphere extension property for every `m : WithBot ℕ`,
including the literal `(-1)`-sphere `⊥` and every natural sphere `(k : ℕ)`. -/
theorem empty_coveringDim_and_sphereExtension :
    coveringDim Empty = ⊥ ∧
      HasSphereExtensionPropertyWithBot Empty ⊥ ∧
      ∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot Empty m := by
  refine ⟨(coveringDim_eq_bot_iff Empty).2 inferInstance,
    (hasSphereExtensionPropertyWithBot_bot_iff_isEmpty Empty).2 inferInstance,
    (forall_hasSphereExtensionPropertyWithBot_iff_isEmpty Empty).2 inferInstance⟩

/-- On `ULift.{u} Empty` at a symbolic universe `u`, every map from a closed subset to any sphere
`Sᵐ` (`m : WithBot ℕ`) admits a unique continuous extension. -/
theorem ulift_empty_unique_extension (m : WithBot ℕ) (A : Set (ULift.{u} Empty))
    (f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim m))) 1) :
    ∃! g : ULift.{u} Empty → Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim m))) 1,
      Continuous g ∧ ∀ a : A, g a = f a :=
  existsUnique_sphereExtension_of_isEmpty m f

/-- Positive witness for `Bool` at `m = 0`: discrete `Bool` extends maps to `S⁰` (indeed any `Sⁿ`
for `n : ℕ`), and there is a genuine non-constant continuous map `Bool → S⁰` extending a map on
`{true}`. -/
theorem bool_nonconstant_zeroSphere_extension :
    ∃ g : Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim (0 : ℕ)))) 1,
      Continuous g ∧ g true ≠ g false := by
  let north : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let south : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 (-1), by simp⟩
  refine ⟨fun b ↦ if b then north else south, continuous_of_discreteTopology, ?_⟩
  intro h
  have h0 : (1 : ℝ) = -1 := by
    have := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ p.1 0) h
    simpa [north, south] using this
  linarith

/-- Discriminating negative control: `Bool` fails `HasSphereExtensionPropertyWithBot Bool ⊥`
(the literal empty sphere) and therefore fails `∀ m ≥ ⊥`, even though `Bool` is discrete,
paracompact, Hausdorff, and extends all maps into `Sⁿ` for every `n : ℕ`. -/
theorem bool_not_negativeOne_sphereExtension :
    ¬ HasSphereExtensionPropertyWithBot Bool ⊥ ∧
      ¬ (∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot Bool m) ∧
      coveringDim Bool ≠ ⊥ := by
  refine ⟨not_hasSphereExtensionPropertyWithBot_bot_of_nonempty,
    fun h ↦ not_hasSphereExtensionPropertyWithBot_bot_of_nonempty (h ⊥ le_rfl),
    fun h ↦ not_hasSphereExtensionPropertyWithBot_bot_of_nonempty
      ((coveringDim_eq_bot_iff_hasSphereExtensionPropertyWithBot_bot Bool).1 h)⟩

/-- No separation hypothesis is required: `Bool` equipped with the indiscrete topology `⊤` still
satisfies the exact equivalence `HasSphereExtensionPropertyWithBot ↔ IsEmpty` (both false). -/
theorem indiscrete_bool_not_negativeOne_sphereExtension :
    letI : TopologicalSpace Bool := ⊤
    ¬ HasSphereExtensionPropertyWithBot Bool ⊥ ∧ coveringDim Bool ≠ ⊥ := by
  let _ : TopologicalSpace Bool := ⊤
  exact ⟨not_hasSphereExtensionPropertyWithBot_bot_of_nonempty,
    fun h ↦ not_hasSphereExtensionPropertyWithBot_bot_of_nonempty
      ((coveringDim_eq_bot_iff_hasSphereExtensionPropertyWithBot_bot Bool).1 h)⟩

end

end HigherToposTheory.Examples.NegativeSphereExtension
