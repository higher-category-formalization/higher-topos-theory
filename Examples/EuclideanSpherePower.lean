module

import HigherToposTheory.Chapter1.SphereClassExtension
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! The square operation really changes a class. On a winding-one circle
map its square has winding two and cannot extend to the disk. -/

open HigherToposTheory HigherToposTheory.SpherePower
open scoped Topology

namespace HigherToposTheoryExamples.EuclideanSpherePower

example (o : EuclideanSphere 1) :
    ∃ f : C(EuclideanSphere 1, AddCircle (1 : ℝ)),
      ¬ ∃ g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, AddCircle (1 : ℝ)),
        g.comp (SphereExtendsToBall.sphereInclusion 1) = f.comp (powerMap o 2) := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let e : π_ 1 (AddCircle (1 : ℝ)) 0 ≃* Multiplicative ℤ :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := AddCircle (1 : ℝ)) (x := 0)).trans
      (AddCircle.windingNumberIso (p := 1) 0)
  obtain ⟨f, hf, ha⟩ := exists_classAt o (e.symm (Multiplicative.ofAdd 1))
  refine ⟨f, fun h ↦ ?_⟩
  have hz := (classAt_eq_one_iff_extends o (f.comp (powerMap o 2))
    ((congrArg f (powerMap_pole o 2)).trans hf)).2 h
  rw [classAt_comp_powerMap o 2 f hf, ha] at hz
  have hw := congrArg e hz
  rw [map_pow e, e.apply_symm_apply, map_one e] at hw
  exact (by decide : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ≠ 1) hw

end HigherToposTheoryExamples.EuclideanSpherePower
