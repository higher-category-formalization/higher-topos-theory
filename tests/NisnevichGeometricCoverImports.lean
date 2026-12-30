module

import HigherToposTheory.Chapter7.NisnevichGeometricCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherToposTheory.NisnevichGeometricCover

universe u

example : List Lean.Name :=
  [ ``residueFieldMap_isIso_of_surjectiveOnStalks
  , ``exists_factor_fieldPoint_of_surjectiveOnStalks
  , ``exists_factor_fieldPoint_closed
  , ``exists_factor_fieldPoint_open
  , ``closedComplementIdeal
  , ``closedComplement
  , ``closedComplementι
  , ``closedComplementι_isClosedImmersion
  , ``range_closedComplementι
  , ``closedComplement_isReduced
  , ``equal_field_lifts_over_closed
  , ``binary_fieldPoint_lifts
  , ``binary_fieldPoint_lifts_of_closedComplement
  , ``selfOverlapOpenMap
  , ``separating_arrows_cover_points
  , ``separating_sieve_mem_zariskiTopology
  , ``separating_sieve_mem_zariskiTopology_of_closedComplement
  , ``separating_sieve_mem_of_zariskiTopology_le
  ]

example {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    IsReduced (closedComplement j) ∧ IsClosedImmersion (closedComplementι j) ∧
      Set.range (closedComplementι j) = (Set.range j)ᶜ :=
  ⟨inferInstance, inferInstance, range_closedComplementι j⟩

example {U V X : Scheme.{u}} (j : U ⟶ X) (p : V ⟶ X)
    [IsOpenImmersion j] [Etale p] [IsIso (pullback.snd p (closedComplementι j))] :
    Sieve.ofTwoArrows (pullback.diagonal p) (selfOverlapOpenMap j p) ∈
      Scheme.zariskiTopology (pullback p p) :=
  separating_sieve_mem_zariskiTopology_of_closedComplement j p
