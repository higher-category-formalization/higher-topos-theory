module

import HigherToposTheory

-- Idempotent completeness of ordinary categories and of their nerves (HTT §4.4.5)
example : List Lean.Name :=
  [ ``CategoryTheory.Retract.idempotent
  , ``CategoryTheory.Retract.idempotent_comp_idempotent
  , ``CategoryTheory.Retract.isLimitFork
  , ``CategoryTheory.Retract.isColimitCofork
  , ``CategoryTheory.Retract.isoOfIdempotentEq
  , ``CategoryTheory.Retract.isoOfIdempotentEq_hom_i
  , ``CategoryTheory.Retract.r_isoOfIdempotentEq_hom
  , ``CategoryTheory.Retract.eq_isoOfIdempotentEq
  , ``CategoryTheory.Retract.idempotent_eq_iff
  , ``HigherToposTheory.isIdempotentComplete_iff_forall_exists_retract
  , ``HigherToposTheory.isIdempotentComplete_of_hasEqualizers
  , ``HigherToposTheory.isIdempotentComplete_of_hasCoequalizers
  , ``HigherToposTheory.walkingIdempotentFunctor
  , ``HigherToposTheory.walkingIdempotentFunctor_map_idempotent
  , ``HigherToposTheory.walkingRetractFunctor
  , ``HigherToposTheory.idemInclusion_comp_walkingRetractFunctor
  , ``HigherToposTheory.nerveMapOfSmall
  , ``HigherToposTheory.nerveMapOfSmall_app
  , ``HigherToposTheory.nerveMapOfSmall_comp
  , ``HigherToposTheory.exists_nerveMapOfSmall_eq
  , ``HigherToposTheory.nerveMapOfSmall_injective
  , ``HigherToposTheory.nerveIdempotent
  , ``HigherToposTheory.exists_nerveIdempotent_eq
  , ``HigherToposTheory.isEffective_nerveIdempotent_iff
  , ``HigherToposTheory.isIdempotentComplete_nerve_iff
  , ``HigherToposTheory.isIdempotentComplete_nerve_of_hasEqualizers
  , ``HigherToposTheory.isIdempotentComplete_nerve_of_hasCoequalizers
  ]
