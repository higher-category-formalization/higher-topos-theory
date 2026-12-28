module

import HigherToposTheory

open HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``HigherToposTheory.IsLocalMorphismClass.mem_of_effectiveEpimorphicColimitCover,
  ``HigherToposTheory.exists_common_relativeCompactRank_etaleLocallyConstantCompactArrows
]

example {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (μ : Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ μ ≤ τ ∧
      etaleLocallyConstantCompactArrows Y ⊆ relativelyKappaCompactArrows Y τ :=
  exists_common_relativeCompactRank_etaleLocallyConstantCompactArrows hY μ
