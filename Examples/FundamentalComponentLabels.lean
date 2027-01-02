module

import HigherToposTheory.Chapter1.FundamentalComponents
import Mathlib.Topology.Connected.TotallyDisconnected

open CategoryTheory HigherToposTheory
open scoped unitInterval

namespace HigherToposTheory.Examples.FundamentalComponentLabels

private def realToTwo : Path (0 : ℝ) 2 where
  toFun t := 2 * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val
  source' := by simp
  target' := by simp

/-- Distinct actual points are joined by a nonconstant real path and their
actual isomorphism classes coincide under the original equivalence. -/
theorem movingRealPath :
    (0 : ℝ) ≠ 2 ∧
      ZerothHomotopy.mk (0 : ℝ) = ZerothHomotopy.mk 2 ∧
        Quotient.mk (isIsomorphicSetoid (FundamentalGroupoid ℝ)) (FundamentalGroupoid.mk 0) =
          Quotient.mk (isIsomorphicSetoid (FundamentalGroupoid ℝ)) (FundamentalGroupoid.mk 2) := by
  have h := ZerothHomotopy.sound realToTwo
  exact ⟨Ne.symm two_ne_zero, h, congrArg (pathComponentsEquivFundamentalGroupoid ℝ) h⟩

section DiscretePair

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

/-- The quotient does not identify the two points of a discrete two-point space. -/
theorem discretePointsSeparate :
    ZerothHomotopy.mk false ≠ ZerothHomotopy.mk true := by
  intro h
  change Quotient.mk (pathSetoid Bool) false = Quotient.mk (pathSetoid Bool) true at h
  have hp : Joined false true := Quotient.exact h
  obtain ⟨p⟩ := hp
  have hc : p 0 = p 1 := p.continuous.isConst_of_preconnectedSpace 0 1
  have he : false = true := p.source.symm.trans (hc.trans p.target)
  cases he

/-- Both the actual image components and actual inverse retain the two distinct labels. -/
theorem movingDiscretePair :
    (pathComponentsEquivFundamentalGroupoid Bool) (ZerothHomotopy.mk false) ≠
      (pathComponentsEquivFundamentalGroupoid Bool) (ZerothHomotopy.mk true) :=
  fun h ↦ discretePointsSeparate ((pathComponentsEquivFundamentalGroupoid Bool).injective h)

theorem actualInverseFalse :
    (pathComponentsEquivFundamentalGroupoid Bool).symm
        (Quotient.mk (isIsomorphicSetoid (FundamentalGroupoid Bool))
          (FundamentalGroupoid.mk false)) = ZerothHomotopy.mk false :=
  (congrArg (pathComponentsEquivFundamentalGroupoid Bool).symm
    (pathComponentsEquivFundamentalGroupoid_mk false)).symm.trans
      ((pathComponentsEquivFundamentalGroupoid Bool).symm_apply_apply _)

theorem actualInverseTrue :
    (pathComponentsEquivFundamentalGroupoid Bool).symm
        (Quotient.mk (isIsomorphicSetoid (FundamentalGroupoid Bool))
          (FundamentalGroupoid.mk true)) = ZerothHomotopy.mk true :=
  (congrArg (pathComponentsEquivFundamentalGroupoid Bool).symm
    (pathComponentsEquivFundamentalGroupoid_mk true)).symm.trans
      ((pathComponentsEquivFundamentalGroupoid Bool).symm_apply_apply _)

end DiscretePair

end HigherToposTheory.Examples.FundamentalComponentLabels
