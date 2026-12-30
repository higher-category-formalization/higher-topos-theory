module

import HigherToposTheory

open HigherToposTheory.OrdinarySiteSheaves

example : List Lean.Name :=
  [``ordinarySheaf_iff_bijective,
    ``topology,
    ``isTruncatedObject_sieve_source,
    ``sieve_precomp_iff,
    ``isLocal_iff_ordinarySheaf,
    ``localProperty,
    ``AmbientLocalSheaves,
    ``ordinarySheavesFunctor,
    ``ordinarySheavesEquivalence,
    ``ordinarySheavesEquivalence_functor,
    ``transportedTopology_eq_induced,
    ``nerveOrdinaryEquivalence,
    ``ordinaryTopologyOnHomotopy,
    ``topology_ordinary,
    ``ordinarySiteEquivalence]
