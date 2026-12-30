module

import HigherToposTheory

open HigherToposTheory.SpectralValuativeQuotient
open CategoryTheory CategoryTheory.Limits

universe u v w

example : List Lean.Name :=
  [``GenericExists,
    ``genericExists_of_quasiSober,
    ``genericExists_iff_quasiSober,
    ``GenerizationsChain,
    ``gen_irred,
    ``center,
    ``center_spec,
    ``center_self,
    ``center_maximal,
    ``center_unique,
    ``center_eq_of_spec,
    ``center_center,
    ``center_eq_iff,
    ``range_center_eq_maximalGenerizations,
    ``Space,
    ``proj,
    ``proj_eq,
    ``proj_eq_iff,
    ``proj_spec,
    ``proj_cont,
    ``proj_surj,
    ``isQuotientMap_proj,
    ``projMap,
    ``genericOf,
    ``genericOf_proj,
    ``proj_genericOf,
    ``fiber_generic,
    ``lift,
    ``lift_proj,
    ``lift_unique,
    ``continuousMapEquiv,
    ``PatchBasis,
    ``spectral_patchBasis,
    ``common_closed,
    ``spectral_common_closed,
    ``isClosedMap_of_isClosed_relation,
    ``t2Space_of_isClosed_relation,
    ``quotient_compact_t2,
    ``proj_isClosedMap,
    ``spectral_quotient_compact_t2,
    ``spectral_proj_isClosedMap,
    ``homeomorphOfSeparatingSurjective,
    ``homeomorphOfSeparatingSurjective_proj,
    ``contractible_of_generic,
    ``irred_of_generic,
    ``fiber_existsUnique_generic,
    ``contractible_fiber,
    ``irreducible_fiber,
    ``pointMap,
    ``nativeMap,
    ``fiberPointCone,
    ``fiberPointIsLimit,
    ``fiberHomeo,
    ``projPullback_irreducible,
    ``projPullback_contractible,
    ``actualFiber_generic,
    ``actualPullback_irreducible,
    ``actualPullback_contractible]

-- Check `module` consumer transparency of `@[expose]` definitions.
example {X : Type u} [TopologicalSpace X] [T0Space X]
    (H : GenericExists X) (L : GenerizationsChain X)
    {Y : Type v} [TopologicalSpace Y] [T1Space Y] (g : C(X, Y)) (x : X) :
    lift H L g (proj H L x) = g x := rfl

example {X : Type u} [TopologicalSpace X] [SpectralSpace X]
    (L : GenerizationsChain X) :
    CompactSpace (Space (genericExists_of_quasiSober (X := X)) L) ∧
      T2Space (Space (genericExists_of_quasiSober (X := X)) L) :=
  spectral_quotient_compact_t2 L
