module

import HigherToposTheory

/-!
Root export and downstream `module` visibility check for
`HigherToposTheory.Chapter7.NegativeSphereExtension`.
-/

open HigherToposTheory

universe u

example : List Lean.Name :=
  [``HigherToposTheory.isEmpty_sphere_finZero,
    ``HigherToposTheory.sphere_finZero_eq_empty,
    ``HigherToposTheory.sphereAmbientDim,
    ``HigherToposTheory.sphereAmbientDim_bot,
    ``HigherToposTheory.sphereAmbientDim_coe,
    ``HigherToposTheory.HasSphereExtensionPropertyWithBot,
    ``HigherToposTheory.hasSphereExtensionPropertyWithBot_coe_iff,
    ``HigherToposTheory.hasSphereExtensionPropertyWithBot_bot_iff_literal,
    ``HigherToposTheory.existsUnique_sphereExtension_of_isEmpty,
    ``HigherToposTheory.hasSphereExtensionPropertyWithBot_of_isEmpty,
    ``HigherToposTheory.hasSphereExtensionProperty_of_isEmpty,
    ``HigherToposTheory.isEmpty_of_hasSphereExtensionPropertyWithBot_bot,
    ``HigherToposTheory.not_hasSphereExtensionPropertyWithBot_bot_of_nonempty,
    ``HigherToposTheory.hasSphereExtensionPropertyWithBot_bot_iff_isEmpty,
    ``HigherToposTheory.forall_hasSphereExtensionPropertyWithBot_iff_isEmpty,
    ``HigherToposTheory.coveringDim_eq_bot_iff_hasSphereExtensionPropertyWithBot_bot,
    ``HigherToposTheory.coveringDim_eq_bot_iff_forall_hasSphereExtensionPropertyWithBot]

-- Downstream visibility at a symbolic universe `u`: `HasSphereExtensionPropertyWithBot X ⊥`
-- unfolds directly to the literal empty sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`.
example {X : Type u} [TopologicalSpace X] (h : HasSphereExtensionPropertyWithBot X ⊥)
    {A : Set X} (hA : IsClosed A)
    (f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) (hf : Continuous f) :
    ∃ g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1,
      Continuous g ∧ ∀ a : A, g a = f a :=
  h A hA f hf

-- At `(n : ℕ)` it agrees definitionally with `HasSphereExtensionProperty X n`.
example {X : Type u} [TopologicalSpace X] {n : ℕ}
    (h : HasSphereExtensionPropertyWithBot X n) : HasSphereExtensionProperty X n :=
  h
