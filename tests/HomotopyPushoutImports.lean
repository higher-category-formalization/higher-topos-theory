module

import HigherToposTheory

/-! Check that the homotopy pushout construction and criterion are exported by the Book root. -/

open HigherToposTheory

example : List Lean.Name := [
  ``CofibrantSpanResolution,
  ``CofibrantSpanResolution.ofSpan,
  ``CofibrantSpanResolution.comparison,
  ``CofibrantSpanResolution.inl_comparison,
  ``CofibrantSpanResolution.inr_comparison,
  ``IsHomotopyPushout,
  ``isHomotopyPushout_of_isPushout,
  ``isHomotopyPushout_iff]
