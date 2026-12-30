module

import HigherToposTheory.Chapter7.OpenCoverSheafTower
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving witness for unconditional increasing open-cover sheaf descent

Concrete nonconstant witness for `HigherToposTheory.OpenCoverSheafTower`: on the universe-lifted
real line `ULift.{u + 1} ℝ`, the strictly increasing open intervals `U n = (- (n + 1), n + 1)`
cover `ULift.{u + 1} ℝ`, and the canonical restriction cone `Shv(ℝ) ⟶ Shv((- (n + 1), n + 1))`
is unconditionally a limit diagram in both `largeCatInfinity.{u}` and `LTop.{u}`.
-/

open CategoryTheory SSet TopologicalSpace Topology
open HigherToposTheory HigherToposTheory.OpenCoverSheafTower

universe u

namespace Examples.OpenCoverSheafTower

/-- Universe-lifted real line `ULift.{u + 1} ℝ` (which is `u`-small since `ℝ : Type 0`). -/
abbrev RealSpace : Type (u + 1) := ULift.{u + 1, 0} ℝ

instance : Small.{u} RealSpace.{u} :=
  small_of_injective (β := ULift.{u, 0} ℝ) (f := fun x ↦ ULift.up x.down) fun a b h ↦ by
    cases a; cases b; cases h; rfl

/-- The strictly increasing open interval `(-(n + 1), n + 1)` in `RealSpace.{u}`. -/
def realOpenStage (n : ℕ) : Opens RealSpace.{u} :=
  ⟨{ x : RealSpace.{u} | -(n + 1 : ℝ) < x.down ∧ x.down < (n + 1 : ℝ) },
    isOpen_Ioo.preimage continuous_uliftDown⟩

theorem realOpenStage_monotone : Monotone (realOpenStage.{u}) := by
  intro m n hmn x hx
  have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem realOpenStage_strictlyMoving (n : ℕ) :
    realOpenStage.{u} n < realOpenStage.{u} (n + 1) := by
  refine lt_of_le_of_ne (realOpenStage_monotone (Nat.le_succ n)) fun h ↦ ?_
  have hMem : (ULift.up (n + 1 : ℝ) : RealSpace.{u}) ∈ realOpenStage.{u} (n + 1) := by
    change -(((n + 1 : ℕ) : ℝ) + 1) < (n + 1 : ℝ) ∧ (n + 1 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1
    push_cast
    exact ⟨by linarith, by linarith⟩
  rw [← h] at hMem
  linarith [hMem.2]

theorem realOpenStage_iUnion : (⋃ n : ℕ, (realOpenStage.{u} n : Set RealSpace.{u})) = Set.univ := by
  ext ⟨x⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine ⟨n, ?_⟩
  have hlt : |x| < (n + 1 : ℝ) := lt_trans hn (by linarith)
  exact ⟨by linarith [(abs_lt.1 hlt).1], (abs_lt.1 hlt).2⟩

/-- On the moving open exhaustion `ℝ = ⋃_n (-(n + 1), n + 1)`, the canonical open-restriction
cone `Shv(ℝ) ⟶ Shv((-(n + 1), n + 1))` is a limit diagram in `largeCatInfinity.{u}`. -/
example :
    IsLimitDiagram (strictTowerCone (openCoverSheafTower realOpenStage.{u} realOpenStage_monotone spaces.{u})
      (fun n ↦ fullSubcategory_quasicategory (sheafObjects (realOpenStage.{u} n) spaces.{u}))
      (openCoverSheafCone realOpenStage.{u} realOpenStage_monotone spaces.{u})
      (fullSubcategory_quasicategory (sheafObjects RealSpace.{u} spaces.{u}))) :=
  isLimitDiagram_openCoverSheafCone_largeCatInfinity realOpenStage.{u} realOpenStage_monotone
    realOpenStage_iUnion

/-- On the moving open exhaustion `ℝ = ⋃_n (-(n + 1), n + 1)`, the canonical open-restriction
cone factors through `LTop.{u}` and is unconditionally a limit diagram in `LTop.{u}`. -/
example :
    ∃ q : simplicialLeftCone (nerve NatTower.{u + 2}) ⟶ LTop.{u},
      q ≫ LTop.{u}.ι =
        strictTowerCone (openCoverSheafTower realOpenStage.{u} realOpenStage_monotone spaces.{u})
          (fun n ↦ fullSubcategory_quasicategory (sheafObjects (realOpenStage.{u} n) spaces.{u}))
          (openCoverSheafCone realOpenStage.{u} realOpenStage_monotone spaces.{u})
          (fullSubcategory_quasicategory (sheafObjects RealSpace.{u} spaces.{u})) ∧
      IsLimitDiagram q :=
  exists_isLimitDiagram_openCoverSheafCone_LTop realOpenStage.{u} realOpenStage_monotone
    realOpenStage_iUnion

end Examples.OpenCoverSheafTower
