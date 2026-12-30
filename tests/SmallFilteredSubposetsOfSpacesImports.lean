module

import HigherToposTheory.Chapter5.SmallFilteredSubposetsOfSpaces

/-!
Narrow imports for the corrected HTT Lemma 5.5.4.4 on equivalences of filtered colimits of spaces,
and for the comparison of compact and essentially small spaces.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``isEssentiallyCardinalSmallSpace_iff_exists_kanModel,
    ``IsEssentiallyCardinalSmallSpace.of_triangle, ``IsEssentiallyCardinalSmallSpace.of_iso,
    ``IsKappaCompactObject.isEssentiallyCardinalSmallSpace,
    ``IsColimitTransformation, ``InducesColimitEquivalence, ``exists_isColimitTransformation,
    ``IsColimitTransformation.inducesColimitEquivalence_iff_of_areHomotopic,
    ``IsColimitTransformation.inducesColimitEquivalence_iff,
    ``inducesColimitEquivalence_iff_spaceColimitFunctor,
    ``strictKanTransformation, ``strictKanTransformation_vertex,
    ``inducesColimitEquivalence_strictKanTransformation_iff, ``restrictTransformation,
    ``exists_smallFilteredSubposet_inducesColimitEquivalence_of_essentiallySmall,
    ``exists_smallFilteredSubposet_inducesColimitEquivalence,
    ``compactSpaceColimitFunctor, ``isIso_homMk_compactSpaceColimitFunctor_iff,
    ``exists_smallFilteredSubposet_isIso_compactSpaceColimitFunctor]
