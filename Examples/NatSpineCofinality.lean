module

import HigherToposTheory.Chapter4.NatSpineCofinality
import HigherToposTheory.Chapter5.KappaContinuity
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Examples for the spine of `N(ℤ≥0)`

* **Restricting a sequential diagram.** A cone on a diagram `N(ℤ≥0) ⟶ C` in an ∞-category is a
  colimit diagram exactly when its restriction to the spine `L` is one.
* **The inclusion is not an isomorphism.** The edge `0 → 2` of `N(ℤ≥0)` is not in `L`.
* **The dimension bound is sharp.** The edge `0 → 1` is a nondegenerate simplex of `L`.
* **The size bound is sharp.** `L` is `ℵ₁`-small but not `ℵ₀`-small, since it has infinitely many
  vertices.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace NatSpineCofinalityExamples

/-- A cone on a sequential diagram in an ∞-category is a colimit diagram exactly when its
restriction to the spine is one. -/
example {C : SSet.{u}} [C.Quasicategory] (c : simplicialRightCone (nerve (ULift.{u} ℕ)) ⟶ C) :
    IsColimitDiagram (simplicialRightConeFunctor.map natSpine.ι ≫ c) ↔ IsColimitDiagram c :=
  isCofinal_natSpine_ι.isColimitDiagram_reindex_iff c

/-- The edge `0 → 2` of `N(ℤ≥0)`. -/
abbrev edgeZeroTwo : (nerve (ULift.{u} ℕ)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 (by omega : 0 ≤ 2)))

/-- The edge `0 → 2` is not in the spine. -/
example : edgeZeroTwo.{u} ∉ natSpine.{u}.obj (op ⦋1⦌) := by
  rw [mem_natSpine_iff]
  change ¬ 2 ≤ 0 + 1
  omega

/-- So the spine is a proper simplicial subset of `N(ℤ≥0)`. -/
example : natSpine.{u} ≠ ⊤ := by
  intro h
  have : edgeZeroTwo.{u} ∈ natSpine.{u}.obj (op ⦋1⦌) := by
    rw [h]
    trivial
  rw [mem_natSpine_iff] at this
  change 2 ≤ 0 + 1 at this
  omega

/-- The spine does not have dimension zero: the edge `0 → 1` is nondegenerate in it. -/
example : ¬ (natSpine.{u} : SSet.{u}).HasDimensionLT 1 := by
  intro _
  let e : (natSpine.{u} : SSet.{u}) _⦋1⦌ := ⟨natSuccEdge 0, (mem_natSpine_iff _).2 le_rfl⟩
  have he : e ∈ (natSpine.{u} : SSet.{u}).degenerate 1 := by
    rw [degenerate_eq_univ_of_hasDimensionLT _ 1 1]
    trivial
  rw [Subcomplex.mem_degenerate_iff, mem_degenerate_iff_notMem_nonDegenerate,
    PartialOrder.mem_nerve_nonDegenerate_iff_strictMono] at he
  apply he
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  exact ULift.up_lt.2 Nat.zero_lt_one

/-- The spine is `ℵ₁`-small. -/
example : HasCardinalLT (natSpine.{u} : SSet.{u}).N (Cardinal.aleph.{0} 1) :=
  hasCardinalLT_natSpine Cardinal.aleph0_lt_aleph_one

/-- The spine is not `ℵ₀`-small: its vertices `n` are distinct nondegenerate simplices. -/
example : ¬ HasCardinalLT (natSpine.{u} : SSet.{u}).N Cardinal.aleph0.{0} := by
  rw [hasCardinalLT_aleph0_iff]
  intro _
  let v (n : ℕ) : (natSpine.{u} : SSet.{u}).N :=
    SSet.N.mk (n := 0) ⟨ComposableArrows.mk₀ (ULift.up n), (mem_natSpine_iff _).2 (by simp)⟩
      (by simp)
  have hv : Function.Injective v := fun n m h ↦ by
    have h' : (v n).toS = (v m).toS := congrArg SSet.N.toS h
    have hs := (SSet.S.ext_iff _ _).1 h'
    exact congrArg ULift.down (congrArg (fun z ↦ z.val.obj 0) hs)
  have := Finite.of_injective v hv
  exact not_finite ℕ

end NatSpineCofinalityExamples
