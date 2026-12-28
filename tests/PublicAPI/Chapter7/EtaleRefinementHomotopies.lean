import HigherToposTheory

open HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``schemeFamilyEquiv, ``schemeFamilyEquiv_parameter, ``schemeRelativeFamilyEquiv,
    ``SchemeRefinementHomotopy, ``nonempty_schemeRefinementHomotopy_iff,
    ``componentMap_eq_iff_schemeHomotopies]
