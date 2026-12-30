module

import Examples.CoherentGlobalSections
import all Examples.CoherentGlobalSections
import HigherToposTheory.Chapter7.CoherentProperGlobalSections
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.QuasiSeparated

/-!
# Base change for the global sections of coherent spaces

For a coherent space `X` and a small space `Y`, the geometric morphism `Γ : Shv(Y) ⟶ 𝒮` gives a
left adjointable square
```
  Shv(X; Shv(Y)) --Γ--> Shv(X; 𝒮)
        |Γ                  |Γ
      Shv(Y)  -----Γ----->  𝒮
```
by the square form of
[HTT Corollary 7.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798) in
`HigherToposTheory.Chapter7.CoherentProperGlobalSections`. We let both spaces vary.

* Every finite space is coherent. The Sierpiński space is finite and not Hausdorff,
  so Corollary 7.3.4.11 for compact Hausdorff spaces does not apply to it.
* An infinite set with the cofinite topology is Noetherian, hence coherent, and not Hausdorff.
* The linear order `WithTop ℕ` with the initial segments as open subsets is coherent but not
  Noetherian: the open subsets `{x | x < n}` form a strictly increasing sequence.

On the other side `Y` ranges over all small spaces, for example the real line, which is neither
compact nor coherent. For finite `X` we also base change along the geometric morphism
`p_* : Shv(Y) ⟶ Shv(Z)` of an arbitrary continuous map of small spaces.
-/

open CategoryTheory TopologicalSpace
open HigherToposTheory HigherToposTheory.Examples.CoherentGlobalSections

namespace HigherToposTheory.Examples.CoherentProperGlobalSections

noncomputable section

/-- **Finite spaces.** For every finite space `X` and every small space `Y`, the square of `Γ` along
`Γ : Shv(Y) ⟶ 𝒮` is left adjointable. -/
theorem isLeftAdjointableSquare_finite (X : Type) [TopologicalSpace X] [Finite X]
    (Y : Type 1) [TopologicalSpace Y] [Small.{0} Y] :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
      (X := ULift.{1} X) (constantSheafFunctor_isLeftAdjoint Y))) :=
  isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor Y

/-- **Finite spaces, along an arbitrary continuous map.** For every finite space `X` and every
continuous map `p : Y ⟶ Z` of small spaces, the square of `Γ` along the geometric morphism
`p_* : Shv(Y) ⟶ Shv(Z)` is left adjointable. No limit hypothesis on the ∞-topoi is needed. -/
theorem isLeftAdjointableSquare_finite_sheafGeometricMorphism (X : Type) [TopologicalSpace X]
    [Finite X] {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] [Small.{0} Y]
    [Small.{0} Z] (p : C(Y, Z)) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
      (X := ULift.{1} X) (sheafGeometricMorphism p).adjunction)) :=
  (sheafGeometricMorphism p).isLeftAdjointableSquare_sheafGlobalSections_of_small

/-- **The Sierpiński space** `Prop`, which is coherent but not Hausdorff. -/
example (Y : Type 1) [TopologicalSpace Y] [Small.{0} Y] :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
      (X := ULift.{1} Prop) (constantSheafFunctor_isLeftAdjoint Y))) :=
  isLeftAdjointableSquare_finite Prop Y

/-- The Sierpiński space is not Hausdorff: every neighbourhood of `False` contains `True`. -/
example : ¬ T2Space Prop := fun h ↦ by
  have hd : Disjoint (nhds True) (nhds False) :=
    t2Space_iff_disjoint_nhds.1 h (show True ≠ False from fun e ↦ cast e trivial)
  rw [nhds_true, nhds_false, disjoint_top] at hd
  exact Filter.NeBot.ne inferInstance hd

/-- **The cofinite topology.** A set with the cofinite topology is Noetherian, hence coherent. If
the set is infinite, then the space is not Hausdorff. -/
theorem isLeftAdjointableSquare_cofinite (α : Type) (Y : Type 1) [TopologicalSpace Y]
    [Small.{0} Y] :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
      (X := ULift.{1} (CofiniteTopology α)) (constantSheafFunctor_isLeftAdjoint Y))) := by
  have h := (Homeomorph.ulift.{1, 0} (X := CofiniteTopology α)).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  exact isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor Y

/-- **A coherent space that is not Noetherian.** The initial segments of `WithTop ℕ`, with values in
sheaves on the real line. -/
example :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
      (X := ULift.{1} (Topology.WithLowerSet (WithTop ℕ)))
      (constantSheafFunctor_isLeftAdjoint.{0} (ULift.{1} ℝ)))) := by
  have h := (Homeomorph.ulift.{1, 0} (X := Topology.WithLowerSet (WithTop ℕ))).isOpenEmbedding
  have := h.quasiSeparatedSpace
  have := h.prespectralSpace
  exact isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor _

/-- The initial segments `{x | x < n}` of `WithTop ℕ` form a strictly increasing sequence of open
subsets, so this coherent space is not Noetherian. -/
example : ¬ NoetherianSpace (ULift.{1} (Topology.WithLowerSet (WithTop ℕ))) := by
  intro hN
  let φ := segments ⟨fun n : ℕ ↦ (n : WithTop ℕ), WithTop.coe_mono⟩
  have hmono : StrictMono fun n : ℕ ↦ φ ⟨n⟩ := strictMono_nat_of_lt_succ fun n ↦ by
    have hle : (⟨n⟩ : CoherentGlobalSections.N) ≤ ⟨n + 1⟩ := Nat.le_succ n
    refine lt_of_le_of_ne (φ.monotone hle) fun he ↦ ?_
    have hx : ULift.up (Topology.WithLowerSet.toLowerSet (n : WithTop ℕ)) ∈ φ ⟨n + 1⟩ :=
      mem_segments.2 (WithTop.coe_lt_coe.2 (Nat.lt_succ_self n))
    exact lt_irrefl _ (mem_segments.1 (he ▸ hx))
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition (α := Opens _)
    ⟨fun n ↦ φ ⟨n⟩, hmono.monotone⟩
  exact (hmono (Nat.lt_succ_self n)).ne (hn (n + 1) (Nat.le_succ n))

end

end HigherToposTheory.Examples.CoherentProperGlobalSections
