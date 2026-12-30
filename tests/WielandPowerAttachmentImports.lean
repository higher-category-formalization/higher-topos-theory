module

import HigherToposTheory.Chapter7.WielandPowerAttachment

/-! A map out of the attachment restricts to a disk-extendible map whenever
the target's second homotopy group has no nonidentity class killed by k. -/

open HigherToposTheory HigherToposTheory.WielandPowerAttachment
open scoped Topology

variable {Y : Type u} [TopologicalSpace Y] {y : Y}

example (k : ℕ) (h : ∀ a : π_ 2 Y y, a ^ k = 1 → a = 1)
    (F : C(space k, Y)) (hF : F (bottom k pole) = y) :
    ∃ g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Y),
      g.comp (SphereExtendsToBall.sphereInclusion 2) = F.comp (bottom k) := by
  apply (SpherePower.classAt_eq_one_iff_extends pole _ hF).1
  apply h
  exact (exists_restriction_iff k _).1 ⟨F, hF, rfl⟩
