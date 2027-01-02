module

import HigherToposTheory.Chapter7.BinaryOrderPattern
import Mathlib.Topology.Algebra.Ring.Real

open Set Topology HigherToposTheory.BinaryOrderPattern

namespace HigherToposTheory.Examples.BinaryOrderPatternMoving

-- The forward theorem retains all ordered topological spaces, no density or endpoint assumption.
private theorem comparison_continuous_order_topology {M : Type} [LinearOrder M] [TopologicalSpace M] [OrderTopology M] :
    Continuous (cmp (M := M)) := continuous_cmp

private noncomputable def moveLeft (t : ℝ) : Pattern := cmp (t, 0)
private noncomputable def moveRight (t : ℝ) : Pattern := cmp (0, t)

private theorem moveLeft_continuous : Continuous moveLeft :=
  (continuous_cmp (M := ℝ)).comp (continuous_id.prodMk continuous_const)

private theorem moveRight_continuous : Continuous moveRight :=
  (continuous_cmp (M := ℝ)).comp (continuous_const.prodMk continuous_id)

private theorem moveLeft_less_preimage : moveLeft ⁻¹' {Pattern.less} = Iio 0 := by
  ext t
  exact cmp_less t 0

private theorem moveLeft_greater_preimage : moveLeft ⁻¹' {Pattern.greater} = Ioi 0 := by
  ext t
  exact cmp_greater t 0

private theorem moveRight_less_preimage : moveRight ⁻¹' {Pattern.less} = Ioi 0 := by
  ext t
  exact cmp_less 0 t

private theorem moveRight_greater_preimage : moveRight ⁻¹' {Pattern.greater} = Iio 0 := by
  ext t
  exact cmp_greater 0 t

-- Equality is still the actual middle point; no equality-openness premise.
private theorem moveLeft_equal_preimage : moveLeft ⁻¹' {Pattern.equal} = ({0} : Set ℝ) := by
  ext t
  exact cmp_equal t 0

private theorem orientation_and_middle_point :
    moveLeft (-1) = Pattern.less ∧ moveRight (-1) = Pattern.greater ∧
      moveLeft 0 = Pattern.equal ∧ moveRight 0 = Pattern.equal := by
  exact ⟨(cmp_less _ _).mpr (by norm_num), (cmp_greater _ _).mpr (by norm_num),
    (cmp_equal _ _).mpr rfl, (cmp_equal _ _).mpr rfl⟩

end HigherToposTheory.Examples.BinaryOrderPatternMoving
