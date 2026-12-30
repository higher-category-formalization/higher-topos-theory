module

import HigherToposTheory

open HigherToposTheory.ToposShape

example : List Lean.Name := [
  ``coefficientProjectionPre_post_comm,
  ``coefficientProjectionBaseChangeIso,
  ``coefficientFiberCoreIso,
  ``coefficientFiberCoreIso_natural_pre,
  ``coefficientFiberCoreIso_natural_post,
  ``RightFibrationZigzag,
  ``RightFibrationZigzag.to_leftFibrationCovariantZigzag_op]
