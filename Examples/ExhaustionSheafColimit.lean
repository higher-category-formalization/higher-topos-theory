module

import HigherToposTheory.Chapter7.ExhaustionSheafColimit
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving witness for unconditional open-interior exhaustion sheaf descent

Concrete nonconstant **closed** witness for `HigherToposTheory.ExhaustionSheafColimit`: on the
universe-lifted real line `ULift.{u + 1} ℝ`, the strictly increasing compact closed intervals
`A n = [-(n + 1), n + 1]` satisfy:
* `IsClosed (A n)` (every stage is closed and NOT open in `ℝ`),
* `Monotone A` and `A n ⊂ A (n + 1)` (strictly moving),
* `(⋃ n, A n) = Set.univ`,
* `∀ n, A n ⊆ interior (A (n + 1))` (open-interior exhaustion).

We instantiate:
1. Final topology and sequential colimit in `TopCat` (`isOpen_iff_preimage_of_subset_interior_succ`,
   `nonempty_isColimit_subsetTowerCocone_of_subset_interior_succ`),
2. Cofinal `rTop.{u}` direct-image interleaving (`isColimitDiagram_sheafDirectImageTowerCocone_iff_interior`),
3. Unconditional sheaf descent `Shv(ℝ) ≃ lim_n Shv([-(n + 1), n + 1])` in both `LTop.{u}` and
   `largeCatInfinity.{u}` (`exists_isLimitDiagram_exhaustionSheafCone_LTop`), with cone legs
   `sheafPullback ([-(n + 1), n + 1] ↪ ℝ)` and step transitions homotopic to
   `sheafPullback ([-(n + 1), n + 1] ↪ [-(n + 2), n + 2])`.
-/

open CategoryTheory SSet TopologicalSpace Topology
open scoped Simplicial
open HigherToposTheory HigherToposTheory.OpenCoverSheafTower
open HigherToposTheory.ExhaustionSheafColimit

universe u

namespace Examples.ExhaustionSheafColimit

/-- Universe-lifted real line `ULift.{u + 1} ℝ` (which is `u`-small since `ℝ : Type 0`). -/
abbrev RealSpace : Type (u + 1) := ULift.{u + 1, 0} ℝ

instance : Small.{u} RealSpace.{u} :=
  small_of_injective (β := ULift.{u, 0} ℝ) (f := fun x ↦ ULift.up x.down) fun a b h ↦ by
    cases a; cases b; cases h; rfl

/-- The strictly increasing closed interval `[-(n + 1), n + 1]` in `RealSpace.{u}`. -/
def realClosedStage (n : ℕ) : Set RealSpace.{u} :=
  ULift.down ⁻¹' Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)

theorem isClosed_realClosedStage (n : ℕ) : IsClosed (realClosedStage.{u} n) :=
  isClosed_Icc.preimage continuous_uliftDown

theorem realClosedStage_monotone : Monotone (realClosedStage.{u}) := by
  intro m n hmn x hx
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem realClosedStage_strictlyMoving (n : ℕ) :
    realClosedStage.{u} n ⊂ realClosedStage.{u} (n + 1) := by
  refine Set.ssubset_iff_subset_ne.2 ⟨realClosedStage_monotone (Nat.le_succ n), fun h ↦ ?_⟩
  have hMem : (ULift.up ((n + 1 : ℕ) + 1 : ℝ) : RealSpace.{u}) ∈ realClosedStage.{u} (n + 1) := by
    change -(((n + 1 : ℕ) : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) + 1 ∧
      ((n + 1 : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1
    exact ⟨by linarith, le_rfl⟩
  rw [← h] at hMem
  have hBad : ((n + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := hMem.2
  push_cast at hBad
  linarith

theorem realClosedStage_iUnion : (⋃ n : ℕ, realClosedStage.{u} n) = Set.univ := by
  ext ⟨x⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt (abs x)
  refine ⟨n, ?_⟩
  have hlt : abs x ≤ (n + 1 : ℝ) := le_trans hn.le (by linarith)
  exact ⟨by linarith [(abs_le.1 hlt).1], (abs_le.1 hlt).2⟩

theorem realClosedStage_subset_interior_succ (n : ℕ) :
    realClosedStage.{u} n ⊆ interior (realClosedStage.{u} (n + 1)) := by
  let V : Set RealSpace.{u} :=
    ULift.down ⁻¹' Set.Ioo (-(((n + 1 : ℕ) : ℝ) + 1)) (((n + 1 : ℕ) : ℝ) + 1)
  have hVOpen : IsOpen V := isOpen_Ioo.preimage continuous_uliftDown
  have hVSub : V ⊆ realClosedStage.{u} (n + 1) := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
  have hSubV : realClosedStage.{u} n ⊆ V := fun x hx ↦ by
    have h1 : -(n + 1 : ℝ) ≤ x.down := hx.1
    have h2 : x.down ≤ (n + 1 : ℝ) := hx.2
    change -(((n + 1 : ℕ) : ℝ) + 1) < x.down ∧ x.down < ((n + 1 : ℕ) : ℝ) + 1
    push_cast
    exact ⟨by linarith, by linarith⟩
  exact hSubV.trans (interior_maximal hVSub hVOpen)

/-- Sequential colimit in `TopCat` for `ℝ = colim_n [-(n + 1), n + 1]`. -/
example :
    Nonempty (Limits.IsColimit
      (TopologicalTowerProducts.subsetTowerCocone realClosedStage.{u} realClosedStage_monotone)) :=
  nonempty_isColimit_subsetTowerCocone_of_subset_interior_succ
    realClosedStage_monotone realClosedStage_iUnion realClosedStage_subset_interior_succ

/-- Cofinal `rTop.{u}` interleaving equivalence between `Shv([-(n + 1), n + 1])` and
`Shv(interior [-(n + 1), n + 1])`. -/
example :
    IsColimitDiagram (sheafDirectImageTowerCocone realClosedStage.{u} realClosedStage_monotone) ↔
      IsColimitDiagram (sheafDirectImageTowerCocone
        (fun n ↦ (interiorStage realClosedStage.{u} n : Set RealSpace.{u}))
        (fun _ _ h ↦ monotone_interiorStage realClosedStage_monotone h)) :=
  isColimitDiagram_sheafDirectImageTowerCocone_iff_interior
    realClosedStage_monotone realClosedStage_subset_interior_succ

/-- Unconditional sheaf descent `Shv(ℝ) ≃ lim_n Shv([-(n + 1), n + 1])` in BOTH `LTop.{u}`
and `largeCatInfinity.{u}` for the moving closed exhaustion `A n = [-(n + 1), n + 1]`. -/
example :
    ∃ qA : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u},
      IsLimitDiagram qA ∧
      IsLimitDiagram (qA ≫ LTop.{u}.ι) ∧
      (∀ n : ℕ,
        SSet.yonedaEquiv (leftConeEdge (qA ≫ LTop.{u}.ι) (nerveEquiv.symm (towerStage n))) =
          SSet.yonedaEquiv ((catInfinity.edgeEquiv
            ⟨(sheavesOfSpace RealSpace.{u} spaces.{u} : SSet.{u + 1}), fullSubcategory_quasicategory _⟩
            ⟨(sheavesOfSpace (realClosedStage.{u} n) spaces.{u} : SSet.{u + 1}),
              fullSubcategory_quasicategory _⟩).symm
            (sheafPullback ⟨(Subtype.val : realClosedStage.{u} n → RealSpace.{u}),
              continuous_subtype_val⟩)).val) ∧
      (∀ n : ℕ, ∃ (g : (sheavesOfSpace (realClosedStage.{u} (n + 1)) spaces.{u} : SSet.{u + 1}) ⟶
          (sheavesOfSpace (realClosedStage.{u} n) spaces.{u} : SSet.{u + 1})),
        (simplicialLeftConeDiagram.app (nerve NatTower.{u + 2}) ≫ qA ≫ LTop.{u}.ι).app
            (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ (natTowerStep n)) =
          SSet.yonedaEquiv ((catInfinity.edgeEquiv
            ⟨(sheavesOfSpace (realClosedStage.{u} (n + 1)) spaces.{u} : SSet.{u + 1}),
              fullSubcategory_quasicategory _⟩
            ⟨(sheavesOfSpace (realClosedStage.{u} n) spaces.{u} : SSet.{u + 1}),
              fullSubcategory_quasicategory _⟩).symm
            g).val ∧
        AreHomotopic g (sheafPullback ⟨Set.inclusion (realClosedStage_monotone (Nat.le_succ n)),
          continuous_inclusion (realClosedStage_monotone (Nat.le_succ n))⟩)) :=
  exists_isLimitDiagram_exhaustionSheafCone_LTop
    realClosedStage_monotone realClosedStage_iUnion realClosedStage_subset_interior_succ

end Examples.ExhaustionSheafColimit
