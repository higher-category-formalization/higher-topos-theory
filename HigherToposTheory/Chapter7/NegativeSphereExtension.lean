module

public import HigherToposTheory.Chapter7.CoveringDimensionSpheres
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extension of continuous maps to the empty `(-1)`-sphere (HTT 7.2.3.7, `n = -1`)

Completion of the `n = -1` clause of
[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758) (April 9, 2017,
printed p. 740) on the sphere-extension side, following the problem statement and route recorded
by `Yonoha` on
[Hub #5325](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5325)
and the omission noted in
[higher-topos-theory#1321](https://github.com/higher-category-formalization/higher-topos-theory/pull/1321#issuecomment-7929954080).

## How `n = -1` and `m ≥ -1` are modelled

- For `n : WithBot ℕ`, `sphereAmbientDim n` is `0` when `n = ⊥` (representing `n = -1`) and
  `k + 1` when `n = (k : ℕ)`.
- The `(-1)`-sphere is the literal unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`,
  which is empty (`isEmpty_sphere_finZero`, `sphere_finZero_eq_empty`) because every vector in
  `EuclideanSpace ℝ (Fin 0)` is `0` by `PiLp.ext`.
- `HasSphereExtensionPropertyWithBot X n` extends `HasSphereExtensionProperty X k` uniformly to all
  `n : WithBot ℕ`: at `n = (k : ℕ)` it is definitionally `HasSphereExtensionProperty X k`, and at
  `n = ⊥` it is definitionally the extension property for closed subsets into the literal empty
  sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`.

## Main results

- `isEmpty_sphere_finZero` and `sphere_finZero_eq_empty`: the literal `(-1)`-sphere is empty.
- `existsUnique_sphereExtension_of_isEmpty`: for empty `X`, every map from a closed (indeed any)
  subset into `Sᵐ` (`m : WithBot ℕ`) has a unique continuous extension to `X`.
- `hasSphereExtensionPropertyWithBot_bot_iff_isEmpty`: the extension property for the literal
  `(-1)`-sphere is equivalent to `IsEmpty X` (with no separation or paracompactness hypothesis).
- `forall_hasSphereExtensionPropertyWithBot_iff_isEmpty`: the `m ≥ -1` family of extension
  properties is equivalent to `IsEmpty X`, and to `coveringDim X = ⊥`
  (`coveringDim_eq_bot_iff_forall_hasSphereExtensionPropertyWithBot`).
-/

public section

open Set Topology

universe u

namespace HigherToposTheory

noncomputable section

/-- The literal `(-1)`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` is empty: every
vector indexed by `Fin 0` is `0`, whose norm is `0 ≠ 1`. -/
theorem isEmpty_sphere_finZero :
    IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
  have hv0 : v = 0 := PiLp.ext fun i ↦ Fin.elim0 i
  rw [mem_sphere_iff_norm, sub_zero, hv0, norm_zero] at hv
  exact zero_ne_one hv

/-- As a subset of `EuclideanSpace ℝ (Fin 0)`, the literal unit sphere is empty. -/
theorem sphere_finZero_eq_empty :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- Ambient Euclidean dimension for the `n`-sphere `Sⁿ`, where `n : WithBot ℕ` uses `⊥` for
`n = -1` (ambient dimension `0`, giving `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`) and
`(k : ℕ)` for `n = k` (ambient dimension `k + 1`). -/
@[expose]
def sphereAmbientDim : WithBot ℕ → ℕ
  | ⊥ => 0
  | (n : ℕ) => n + 1

@[simp]
theorem sphereAmbientDim_bot : sphereAmbientDim ⊥ = 0 := rfl

@[simp]
theorem sphereAmbientDim_coe (n : ℕ) : sphereAmbientDim (n : WithBot ℕ) = n + 1 := rfl

/-- A space `X` has the *extension property for the `n`-sphere* (`n : WithBot ℕ`, with `⊥`
representing `-1`) if every continuous map from a closed subset `A ⊆ X` to the literal unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim n))) 1` extends continuously to `X`.

At `n = (k : ℕ)` this is definitionally `HasSphereExtensionProperty X k`; at `n = ⊥` it is
definitionally the extension property for `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`. -/
@[expose]
def HasSphereExtensionPropertyWithBot (X : Type u) [TopologicalSpace X] (n : WithBot ℕ) : Prop :=
  ∀ A : Set X, IsClosed A →
    ∀ f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim n))) 1, Continuous f →
      ∃ g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim n))) 1,
        Continuous g ∧ ∀ a : A, g a = f a

@[simp]
theorem hasSphereExtensionPropertyWithBot_coe_iff (X : Type u) [TopologicalSpace X] (n : ℕ) :
    HasSphereExtensionPropertyWithBot X n ↔ HasSphereExtensionProperty X n :=
  Iff.rfl

theorem hasSphereExtensionPropertyWithBot_bot_iff_literal (X : Type u) [TopologicalSpace X] :
    HasSphereExtensionPropertyWithBot X ⊥ ↔
      ∀ A : Set X, IsClosed A →
        ∀ f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1, Continuous f →
          ∃ g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1,
            Continuous g ∧ ∀ a : A, g a = f a :=
  Iff.rfl

section GeneralSpace

variable {X : Type u} [TopologicalSpace X]

/-- On an empty topological space `X`, every map from a subset `A ⊆ X` to any sphere `Sᵐ`
(`m : WithBot ℕ`) has a unique continuous extension to `X`. -/
theorem existsUnique_sphereExtension_of_isEmpty [IsEmpty X] (m : WithBot ℕ) {A : Set X}
    (f : A → Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim m))) 1) :
    ∃! g : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin (sphereAmbientDim m))) 1,
      Continuous g ∧ ∀ a : A, g a = f a := by
  refine ⟨isEmptyElim, ⟨⟨fun s _ ↦ ?_⟩, fun a ↦ isEmptyElim a.1⟩,
    fun g _ ↦ funext fun x ↦ isEmptyElim x⟩
  have hs : (isEmptyElim : X → _) ⁻¹' s = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim x
  rw [hs]
  exact isOpen_empty

/-- An empty topological space has the sphere extension property for every `m : WithBot ℕ`. -/
theorem hasSphereExtensionPropertyWithBot_of_isEmpty [IsEmpty X] (m : WithBot ℕ) :
    HasSphereExtensionPropertyWithBot X m :=
  fun _ _ f _ ↦ (existsUnique_sphereExtension_of_isEmpty m f).exists

/-- An empty topological space has the natural-number sphere extension property for every `m : ℕ`. -/
theorem hasSphereExtensionProperty_of_isEmpty [IsEmpty X] (m : ℕ) :
    HasSphereExtensionProperty X m :=
  hasSphereExtensionPropertyWithBot_of_isEmpty (m : WithBot ℕ)

/-- If every continuous map from a closed subset of `X` into the literal empty sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` extends to `X`, then `X` is empty: testing on the
empty closed subset `∅` yields a map `X → S⁻¹`. -/
theorem isEmpty_of_hasSphereExtensionPropertyWithBot_bot
    (h : HasSphereExtensionPropertyWithBot X ⊥) : IsEmpty X := by
  let f₀ : (∅ : Set X) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
    fun a ↦ a.2.elim
  have hf₀ : Continuous f₀ := ⟨fun s _ ↦ by
    have hs : f₀ ⁻¹' s = ∅ := Set.eq_empty_of_forall_notMem fun a _ ↦ a.2
    rw [hs]
    exact isOpen_empty⟩
  obtain ⟨g, -, -⟩ := h ∅ isClosed_empty f₀ hf₀
  exact ⟨fun x ↦ isEmpty_sphere_finZero.false (g x)⟩

/-- A nonempty topological space does not have the extension property for the literal `(-1)`-sphere. -/
theorem not_hasSphereExtensionPropertyWithBot_bot_of_nonempty [Nonempty X] :
    ¬ HasSphereExtensionPropertyWithBot X ⊥ :=
  fun h ↦ (isEmpty_of_hasSphereExtensionPropertyWithBot_bot h).false (Classical.arbitrary X)

variable (X) in
/-- **HTT Corollary 7.2.3.7, `n = -1` (sphere extension vs. emptiness).** A topological space has
the extension property for the literal `(-1)`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`
iff it is empty. No separation or paracompactness hypothesis is needed. -/
theorem hasSphereExtensionPropertyWithBot_bot_iff_isEmpty :
    HasSphereExtensionPropertyWithBot X ⊥ ↔ IsEmpty X :=
  ⟨isEmpty_of_hasSphereExtensionPropertyWithBot_bot,
    fun _ ↦ hasSphereExtensionPropertyWithBot_of_isEmpty ⊥⟩

variable (X) in
/-- The `m ≥ -1` family of sphere extension properties is equivalent to `IsEmpty X`: emptiness
gives all `m : WithBot ℕ`, while the single test `m = ⊥` already forces emptiness. -/
theorem forall_hasSphereExtensionPropertyWithBot_iff_isEmpty :
    (∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot X m) ↔ IsEmpty X :=
  ⟨fun h ↦ isEmpty_of_hasSphereExtensionPropertyWithBot_bot (h ⊥ le_rfl),
    fun _ m _ ↦ hasSphereExtensionPropertyWithBot_of_isEmpty m⟩

variable (X) in
/-- Covering dimension `⊥` (`-1`) is equivalent to the extension property for the literal
`(-1)`-sphere, with no separation or paracompactness hypothesis. -/
theorem coveringDim_eq_bot_iff_hasSphereExtensionPropertyWithBot_bot :
    coveringDim X = ⊥ ↔ HasSphereExtensionPropertyWithBot X ⊥ :=
  (coveringDim_eq_bot_iff X).trans (hasSphereExtensionPropertyWithBot_bot_iff_isEmpty X).symm

variable (X) in
/-- Covering dimension `⊥` (`-1`) is equivalent to the `m ≥ -1` sphere extension property, with no
separation or paracompactness hypothesis. -/
theorem coveringDim_eq_bot_iff_forall_hasSphereExtensionPropertyWithBot :
    coveringDim X = ⊥ ↔
      ∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot X m :=
  (coveringDim_eq_bot_iff X).trans (forall_hasSphereExtensionPropertyWithBot_iff_isEmpty X).symm

end GeneralSpace

end

end HigherToposTheory
