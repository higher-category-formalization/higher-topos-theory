import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``homotopyGroupEquivOfPath_mul,
  ``homotopyGroupMulEquivOfPath,
  ``homotopyGroupMulEquivOfPath_toEquiv,
  ``homotopyGroupMulEquivOfPath_naturality,
  ``homotopyGroupEquivOfPath_pow_eq_one_iff,
  ``pPowerTorsion_of_path,
  ``pPowerTorsion_all_basepoints_iff]
