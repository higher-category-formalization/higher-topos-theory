module

import HigherToposTheory

-- HTT Proposition 5.5.7.11: small κ-filtered colimits in Cat_∞^{Rex(κ)} ⊆ Cat_∞
example : List Lean.Name := [
  ``HigherToposTheory.isInfinityColimit_of_isEdgeDeterminedSubcomplex,
  ``HigherToposTheory.isColimitDiagram_of_isEdgeDeterminedSubcomplex,
  ``HigherToposTheory.isColimitDiagram_comp_ι_of_isColimitDiagram,
  ``HigherToposTheory.catRexKappa_isEdgeDetermined,
  ``HigherToposTheory.isColimitDiagram_of_comp_left_retract,
  ``HigherToposTheory.CatInfinityHasSmallKappaFilteredColimits,
  ``HigherToposTheory.IsClosedUnderSmallKappaFilteredColimitDiagrams,
  ``HigherToposTheory.catRexKappa_isClosedUnderSmallKappaFilteredColimitDiagrams,
  ``HigherToposTheory.isColimitDiagram_catRexKappa_of_catInfinity,
  ``HigherToposTheory.isColimitDiagram_comp_ι_catRexKappa_of_exists,
  ``HigherToposTheory.exists_isColimitDiagram_catRexKappa,
  ``HigherToposTheory.preservesSmallKappaFilteredColimits_catRexKappa_ι,
  ``HigherToposTheory.catRexKappa_hasSmallKappaFilteredColimits_and_preserves]
