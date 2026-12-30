module

import HigherToposTheory.Chapter7.NisnevichSite

open AlgebraicGeometry CategoryTheory
open HigherToposTheory.NisnevichSite

universe u v

example : List Lean.Name :=
  [ ``fieldLiftingPrecoverage
  , ``ofArrows_mem_fieldLiftingPrecoverage_iff
  , ``nisnevichPrecoverage
  , ``ofArrows_mem_nisnevichPrecoverage_iff
  , ``nisnevichPretopology
  , ``nisnevichTopology
  , ``mem_nisnevichTopology_iff
  , ``fieldPoint_lifts_of_mem_nisnevichTopology
  , ``ofArrows_mem_nisnevichTopology_iff
  , ``zariskiPrecoverage_le_nisnevichPrecoverage
  , ``nisnevichPrecoverage_le_etalePrecoverage
  , ``zariskiPretopology_le_nisnevichPretopology
  , ``nisnevichPretopology_le_etalePretopology
  , ``nisnevichTopology_eq
  , ``zariskiTopology_le_nisnevichTopology
  , ``nisnevichTopology_le_etaleTopology
  ]

example : fieldLiftingPrecoverage.{u}.HasIsos := inferInstance
example : fieldLiftingPrecoverage.{u}.IsStableUnderBaseChange := inferInstance
example : fieldLiftingPrecoverage.{u}.IsStableUnderComposition := inferInstance
example : nisnevichPrecoverage.{u}.HasIsos := inferInstance
example : nisnevichPrecoverage.{u}.IsStableUnderBaseChange := inferInstance
example : nisnevichPrecoverage.{u}.IsStableUnderComposition := inferInstance

example (X : Scheme.{u}) : Sieve.generate (Presieve.singleton (𝟙 X)) ∈ nisnevichTopology X :=
  Precoverage.generate_mem_toGrothendieck (Precoverage.mem_coverings_of_isIso (𝟙 X))
