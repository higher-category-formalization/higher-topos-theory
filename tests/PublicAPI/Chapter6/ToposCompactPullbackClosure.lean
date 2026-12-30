module

import HigherToposTheory

open HigherToposTheory

-- Pullback closure of compact objects in any ∞-topos at all regular ranks ≥ κ₀
example : List Lean.Name :=
  [``IsInfinityTopos.exists_pullbackClosedCompactObjects_threshold]
