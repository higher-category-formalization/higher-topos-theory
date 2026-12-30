module

public import HigherToposTheory.Chapter7.NegativeSphereExtension
public import HigherToposTheory.Chapter7.SphereExtensionHomotopyDimension

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter7.GrothendieckVanishing
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import Mathlib.Tactic.TFAE

/-!
# The `n = -1` clause and full `n ≥ -1` form of HTT Corollary 7.2.3.7

Completion of the `n = -1` clause of
[HTT Corollary 7.2.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=758) (April 9, 2017,
printed pp. 740–741), following the statement and proof route recorded by `Yonoha` on
[Hub #5325](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/5325)
and the omission noted in
[higher-topos-theory#1321](https://github.com/higher-category-formalization/higher-topos-theory/pull/1321#issuecomment-7929954080).

## Overview

For any topological space `X : Type u` (with **no** separation or paracompactness hypothesis),
the three conditions of HTT Corollary 7.2.3.7 at `n = -1` (`⊥ : WithBot ℕ`) are all equivalent to
`IsEmpty X`:
1. `coveringDim X = ⊥` (from `coveringDim_eq_bot_iff`);
2. `HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}) t ⊥` at a chosen final
   object `t` (equivalently at every final object, or at some final object; a final object always
   exists by `exists_isFinal_sheavesOfSpace`);
3. `HasSphereExtensionPropertyWithBot X m` for every `m ≥ ⊥` in `WithBot ℕ` (equivalently at
   `m = ⊥`, for the literal empty sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1`).

For nonempty `X`, the failure of homotopy dimension `≤ -1` is witnessed directly via the actual
bottom open subterminal `openSubterminal (⊥ : Opens (ULift.{u + 1} X))` and global sections
(`GrothendieckVanishing.not_hasHomotopyDimensionLE_bot_sheavesOfSpace`), and also exposed directly
as `nonempty_edge_openSubterminal_bot_iff_isEmpty`.

Combining the `n = ⊥` case with the unchanged natural-number theorem
`coveringDim_homotopyDim_sphereExtension_tfae` yields the full `n : WithBot ℕ` (`n ≥ -1`)
equivalence for every paracompact Hausdorff space (`coveringDim_homotopyDim_sphereExtension_withBot_tfae`).

## Main results

- `nonempty_edge_openSubterminal_bot_iff_isEmpty`: the bottom open subterminal of
  `sheavesOfSpace (ULift X) spaces` admits an edge from a final object `t` iff `IsEmpty X`.
- `hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty`,
  `exists_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty`,
  `forall_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty`: homotopy dimension `≤ -1` at a
  chosen final object, some final object, or every final object is equivalent to `IsEmpty X`.
- `coveringDim_homotopyDim_sphereExtension_bot_tfae` and
  `coveringDim_homotopyDim_sphereExtension_bot_at_tfae`: full `n = -1` TFAE on any topological space.
- `coveringDim_homotopyDim_sphereExtension_withBot_tfae`,
  `exists_hasHomotopyDimensionLE_sheavesOfSpace_withBot_iff`,
  `hasHomotopyDimensionLE_sheavesOfSpace_withBot_iff`,
  `coveringDim_le_iff_hasSphereExtensionPropertyWithBot`,
  `HasHomotopyDimensionLE.hasSphereExtensionPropertyWithBot`: HTT Corollary 7.2.3.7 for every
  `n : WithBot ℕ` (`n ≥ -1`) on a paracompact Hausdorff space.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The `n = -1` clause (no separation or paracompactness hypothesis) -/

section BottomClause

variable {X : Type u} [TopologicalSpace X]

/-- On `Shv(X) = sheavesOfSpace (ULift X) spaces`, the actual bottom open subterminal
`openSubterminal ⊥` receives an edge from a final object `t` iff `X` is empty. -/
theorem nonempty_edge_openSubterminal_bot_iff_isEmpty
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) :
    Nonempty (Edge t (openSubterminal (⊥ : Opens (ULift.{u + 1} X)))) ↔ IsEmpty X := by
  constructor
  · intro h
    have htop : (⊤ : Opens (ULift.{u + 1} X)) ≤ ⊥ :=
      nonempty_sheafSections_openSubterminal_iff.1
        ((nonempty_edge_iff_nonempty_sheafSections_top ht
          (openSubterminal (⊥ : Opens (ULift.{u + 1} X)))).1 h)
    exact ⟨fun x ↦ htop (Set.mem_univ (ULift.up x))⟩
  · intro _
    exact (hasHomotopyDimensionLE_bot_iff ht).1
      (hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty ht) _

/-- At a chosen final object `t` of `Shv(X)`, homotopy dimension `≤ -1` is equivalent to
`IsEmpty X`. No separation or paracompactness hypothesis is needed. -/
theorem hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥ ↔
      IsEmpty X := by
  constructor
  · intro h
    by_contra hNotEmpty
    rw [not_isEmpty_iff] at hNotEmpty
    have : Nonempty (ULift.{u + 1} X) := ⟨ULift.up hNotEmpty.some⟩
    exact not_hasHomotopyDimensionLE_bot_sheavesOfSpace ht h
  · intro _
    exact hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty ht

variable (X) in
/-- Existence of a final object `t` of `Shv(X)` with homotopy dimension `≤ -1` is equivalent to
`IsEmpty X`. -/
theorem exists_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ∧
      HasHomotopyDimensionLE
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥) ↔ IsEmpty X := by
  constructor
  · rintro ⟨_, ht, h⟩
    exact (hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty ht).1 h
  · intro _
    obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace
      (C := spaces.{u}) (X := ULift.{u + 1} X) ⟨_, isFinal_onePointSpace⟩
    exact ⟨t, ht, hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty ht⟩

variable (X) in
/-- Having homotopy dimension `≤ -1` at every final object of `Shv(X)` is equivalent to
`IsEmpty X` (non-vacuously, since `Shv(X)` always has a final object). -/
theorem forall_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty :
    (∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
      HasHomotopyDimensionLE
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥) ↔ IsEmpty X := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace
      (C := spaces.{u}) (X := ULift.{u + 1} X) ⟨_, isFinal_onePointSpace⟩
    exact (hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty ht).1 (h t ht)
  · intro _ _ ht
    exact hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty ht

variable (X) in
/-- **HTT Corollary 7.2.3.7, `n = -1` (general topological space).** For any topological space `X`
(without separation or paracompactness hypotheses), the following are equivalent:
1. `coveringDim X = ⊥`;
2. `Shv(X)` has homotopy dimension `≤ -1` at every final object (and a final object exists);
3. `Shv(X)` has a final object at which it has homotopy dimension `≤ -1`;
4. for every `m : WithBot ℕ` with `⊥ ≤ m`, continuous maps from closed subsets to `Sᵐ` extend to
   `X`;
5. continuous maps from closed subsets to the literal empty sphere
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1` extend to `X`;
6. `IsEmpty X`. -/
theorem coveringDim_homotopyDim_sphereExtension_bot_tfae :
    List.TFAE [
      coveringDim X = ⊥,
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasHomotopyDimensionLE
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥,
      ∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ∧
        HasHomotopyDimensionLE
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥,
      ∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot X m,
      HasSphereExtensionPropertyWithBot X ⊥,
      IsEmpty X] := by
  tfae_have 1 ↔ 6 := coveringDim_eq_bot_iff X
  tfae_have 2 ↔ 6 := forall_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty X
  tfae_have 3 ↔ 6 := exists_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty X
  tfae_have 4 ↔ 6 := forall_hasSphereExtensionPropertyWithBot_iff_isEmpty X
  tfae_have 5 ↔ 6 := hasSphereExtensionPropertyWithBot_bot_iff_isEmpty X
  tfae_finish

/-- **HTT Corollary 7.2.3.7, `n = -1` at a chosen final object.** On any topological space `X` and
any final object `t` of `Shv(X)`, covering dimension `⊥`, homotopy dimension `≤ -1` at `t`,
extension of maps from closed subsets to `Sᵐ` for all `m ≥ -1`, extension to the literal
`(-1)`-sphere, and `IsEmpty X` are all equivalent. -/
theorem coveringDim_homotopyDim_sphereExtension_bot_at_tfae
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) :
    List.TFAE [
      coveringDim X = ⊥,
      HasHomotopyDimensionLE
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ⊥,
      ∀ m : WithBot ℕ, (⊥ : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot X m,
      HasSphereExtensionPropertyWithBot X ⊥,
      IsEmpty X] := by
  tfae_have 1 ↔ 5 := coveringDim_eq_bot_iff X
  tfae_have 2 ↔ 5 := hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty ht
  tfae_have 3 ↔ 5 := forall_hasSphereExtensionPropertyWithBot_iff_isEmpty X
  tfae_have 4 ↔ 5 := hasSphereExtensionPropertyWithBot_bot_iff_isEmpty X
  tfae_finish

end BottomClause

/-! ### Unified `n ≥ -1` (`WithBot ℕ`) form of HTT Corollary 7.2.3.7 -/

section AllDimensions

variable {X : Type u} [TopologicalSpace X]

/-- **HTT Corollary 7.2.3.7, (2) ⇒ (3) for all `n ≥ -1`.** Let `X` be a paracompact Hausdorff space
such that `Shv(X)` has homotopy dimension `≤ n` (`n : WithBot ℕ`) at a final object `t`. Then for
every `m : WithBot ℕ` with `n ≤ m`, every continuous map from a closed subset of `X` to `Sᵐ`
extends continuously to `X`. -/
theorem HasHomotopyDimensionLE.hasSphereExtensionPropertyWithBot [T2Space X] [ParacompactSpace X]
    {n : WithBot ℕ}
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t)
    (h : HasHomotopyDimensionLE
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n)
    {m : WithBot ℕ} (hnm : n ≤ m) : HasSphereExtensionPropertyWithBot X m := by
  cases n with
  | bot =>
    have : IsEmpty X := (hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty ht).1 h
    exact hasSphereExtensionPropertyWithBot_of_isEmpty m
  | coe n =>
    cases m with
    | bot => exact absurd hnm (not_le.2 (WithBot.bot_lt_coe n))
    | coe m => exact h.hasSphereExtensionProperty ht (WithBot.coe_le_coe.1 hnm)

/-- **HTT Corollary 7.2.3.7 (all `n ≥ -1`).** For a paracompact Hausdorff space `X` and any
`n : WithBot ℕ` (with `⊥` representing `-1`), the following are equivalent:
1. `coveringDim X ≤ n` (as `coveringDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞)`);
2. `Shv(X)` has homotopy dimension `≤ n` at every final object (and `Shv(X)` has a final object);
3. for every `m : WithBot ℕ` with `n ≤ m`, every continuous map from a closed subset of `X` to the
   literal unit sphere `Sᵐ` extends continuously to `X`. -/
theorem coveringDim_homotopyDim_sphereExtension_withBot_tfae [T2Space X] [ParacompactSpace X]
    (n : WithBot ℕ) :
    List.TFAE [
      coveringDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞),
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasHomotopyDimensionLE
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n,
      ∀ m : WithBot ℕ, n ≤ m → HasSphereExtensionPropertyWithBot X m] := by
  cases n with
  | bot =>
    have hbot := coveringDim_homotopyDim_sphereExtension_bot_tfae X
    have h12 := hbot.out 1 2
    tfae_have 1 ↔ 2 := le_bot_iff.trans h12
    tfae_have 2 ↔ 3 := hbot.out 2 4
    tfae_finish
  | coe n =>
    have hnat := coveringDim_homotopyDim_sphereExtension_tfae (X := X) n
    have h1 : (coveringDim X ≤ ((n : WithBot ℕ).map fun k : ℕ ↦ (k : ℕ∞))) ↔
        HasCoveringDimLE X n :=
      coveringDim_le_nat_iff X n
    have h3 : (∀ m : WithBot ℕ, (n : WithBot ℕ) ≤ m → HasSphereExtensionPropertyWithBot X m) ↔
        ∀ m : ℕ, n ≤ m → HasSphereExtensionProperty X m := by
      constructor
      · intro h m hnm
        exact h m (WithBot.coe_le_coe.2 hnm)
      · intro h m hnm
        cases m with
        | bot => exact absurd hnm (not_le.2 (WithBot.bot_lt_coe n))
        | coe m => exact h m (WithBot.coe_le_coe.1 hnm)
    tfae_have 1 ↔ 2 := h1.trans (hnat.out 1 2)
    tfae_have 2 ↔ 3 := (hnat.out 2 3).trans h3.symm
    tfae_finish

/-- Condition (2) of HTT Corollary 7.2.3.7 at a single final object, for every `n : WithBot ℕ`. -/
theorem exists_hasHomotopyDimensionLE_sheavesOfSpace_withBot_iff [T2Space X] [ParacompactSpace X]
    (n : WithBot ℕ) :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t ∧
      HasHomotopyDimensionLE
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n) ↔
      coveringDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞) := by
  cases n with
  | bot =>
    simpa [le_bot_iff] using
      (exists_hasHomotopyDimensionLE_bot_sheavesOfSpace_iff_isEmpty X).trans
        (coveringDim_eq_bot_iff X).symm
  | coe n =>
    exact (exists_hasHomotopyDimensionLE_sheavesOfSpace_iff (X := X) n).trans
      (coveringDim_le_nat_iff X n).symm

/-- Condition (2) of HTT Corollary 7.2.3.7 at a chosen final object `t`, for every
`n : WithBot ℕ`. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace_withBot_iff [T2Space X] [ParacompactSpace X]
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) (n : WithBot ℕ) :
    HasHomotopyDimensionLE
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n ↔
      coveringDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞) := by
  constructor
  · intro h
    exact (exists_hasHomotopyDimensionLE_sheavesOfSpace_withBot_iff (X := X) n).1 ⟨t, ht, h⟩
  · intro h
    have e := (coveringDim_homotopyDim_sphereExtension_withBot_tfae (X := X) n).out 1 2
    exact e.1 h t ht

/-- Single-sphere (`m = n`) form of condition (3) in HTT Corollary 7.2.3.7 for every
`n : WithBot ℕ`. -/
theorem coveringDim_le_iff_hasSphereExtensionPropertyWithBot [T2Space X] [ParacompactSpace X]
    (n : WithBot ℕ) :
    (coveringDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞)) ↔ HasSphereExtensionPropertyWithBot X n := by
  cases n with
  | bot =>
    simpa [le_bot_iff] using coveringDim_eq_bot_iff_hasSphereExtensionPropertyWithBot_bot X
  | coe n =>
    exact (coveringDim_le_nat_iff X n).trans
      (hasCoveringDimLE_iff_hasSphereExtensionProperty (X := X) n)

end AllDimensions

end

end HigherToposTheory
