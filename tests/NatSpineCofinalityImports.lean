module

import HigherToposTheory.Chapter4.NatSpineCofinality

/-!
Import regression test: `HigherToposTheory.Chapter4.NatSpineCofinality` exports the spine of
`N(ℤ≥0)`, its inner anodyne, right anodyne and cofinal inclusion, and its size bounds. The
dimension and countability instances are found through the module import.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.natSpine
  , ``HigherToposTheory.mem_natSpine_iff
  , ``HigherToposTheory.natSuccEdge
  , ``HigherToposTheory.natSpine_eq_iSup_ofSimplex
  , ``HigherToposTheory.natSimplex
  , ``HigherToposTheory.natSimplex_app_obj
  , ``HigherToposTheory.mono_natSimplex
  , ``HigherToposTheory.mem_range_natSimplex_iff
  , ``HigherToposTheory.innerAnodyneExtensions_natSpine_ι
  , ``HigherToposTheory.isCategoricalEquivalence_natSpine_ι
  , ``HigherToposTheory.isRightAnodyne_natSpine_ι
  , ``HigherToposTheory.isCofinal_natSpine_ι
  , ``HigherToposTheory.hasDimensionLT_natSpine
  , ``HigherToposTheory.countable_nerve_ulift_nat
  , ``HigherToposTheory.countable_natSpine_N
  , ``HigherToposTheory.hasCardinalLT_natSpine
  ]

example : (HigherToposTheory.natSpine.{0} : SSet.{0}).HasDimensionLT 2 := inferInstance

example : Countable (HigherToposTheory.natSpine.{0} : SSet.{0}).N := inferInstance
