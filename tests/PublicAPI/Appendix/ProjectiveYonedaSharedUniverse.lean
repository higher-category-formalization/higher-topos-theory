module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``isThin_of_small_combinatorialSimplicial,
    ``subsingleton_enrichedHom_simplex_of_thin,
    ``not_small_skeleton_enrichedPresheaf,
    ``thinCofibrantCoreflector,
    ``thinCofibrantCoreflectorAdjunction,
    ``thinCofibrantCoreflectorAdjunction_counit,
    ``thinFibrantReflector,
    ``thinFibrantReflectorAdjunction,
    ``thinFibrantReflectorAdjunction_unit,
    ``isIso_enrichedHom_cofibrantResolution,
    ``isIso_enrichedHom_fibrantResolution,
    ``thinCofibrantModel,
    ``thinCofibrantCoreflector_isQuillen,
    ``thinCofibrantCoreflector_leftDerived_isEquivalence,
    ``thinCofibrantModel_isSimplicial,
    ``thinCofibrantModel_isQuillenEquivalentTo,
    ``thinCofibrantModel_isCofibrant,
    ``thinFibrantTrivialModel,
    ``weakEquivalence_thinFibrantTrivialModel_iff,
    ``thinFibrantTrivialModel_isSimplicial,
    ``thinFibrantTrivialModel_isQuillenEquivalentTo,
    ``exists_categoricalEquivalence_iff_isJoinedTo_of_thin,
    ``exists_categoricalEquivalence_iff_isJoinedTo_of_combinatorial_small]
