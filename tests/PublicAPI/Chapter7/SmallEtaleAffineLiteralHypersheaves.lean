module

import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``nativeAffineRanComparison, ``literalAffineHypersheafRestriction,
    ``literalAffineHypersheafRestriction_categoricalEquivalence,
    ``literalAffineHypersheafRestriction_toPresheaves, ``literalAffineHypersheafRestriction_derived,
    ``literalAffineHypersheafRestriction_vertex, ``literalAffineHypersheafRestriction_arrow,
    ``exists_literalAffineSectionsTransport]
