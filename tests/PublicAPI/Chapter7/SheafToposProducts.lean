module

import HigherToposTheory

-- SheafToposProducts: HTT Theorem 7.3.3.9
example : List Lean.Name :=
  [``HigherToposTheory.SheafToposProducts.orderIsoShrinkOpens,
    ``HigherToposTheory.SheafToposProducts.opensNerve,
    ``HigherToposTheory.SheafToposProducts.admitsFiniteColimits_op_opensNerve,
    ``HigherToposTheory.SheafToposProducts.opensNerveTop,
    ``HigherToposTheory.SheafToposProducts.isFinal_opensNerveTop,
    ``HigherToposTheory.SheafToposProducts.topOpenVertex,
    ``HigherToposTheory.SheafToposProducts.nerveOpensOpIsoUlift,
    ``HigherToposTheory.SheafToposProducts.nerveOpensOpIsoUlift_inv_top,
    ``HigherToposTheory.SheafToposProducts.nerveOpensOpIsoUlift_hom_top,
    ``HigherToposTheory.SheafToposProducts.presheavesOnSpaceIso,
    ``HigherToposTheory.SheafToposProducts.presheavesOnSpaceIso_hom_evalAtFinal,
    ``HigherToposTheory.SheafToposProducts.presheavesOnSpaceIso_hom_map,
    ``HigherToposTheory.SheafToposProducts.isInfinityTopos_presheavesOnSpace,
    ``HigherToposTheory.SheafToposProducts.isInitial_top_nerveOpensOp,
    ``HigherToposTheory.SheafToposProducts.isGeometricPushforward_evalAtTop,
    ``HigherToposTheory.SheafToposProducts.isInfinityTopos_and_exists_sheafification_sheavesOfSpace,
    ``HigherToposTheory.SheafToposProducts.isInfinityTopos_sheavesOfSpace_with_topos,
    ``HigherToposTheory.SheafToposProducts.exists_leftExact_leftAdjoint_sheavesOfSpace_ι,
    ``HigherToposTheory.SheafToposProducts.isGeometricPushforward_sheavesOfSpace_ι,
    ``HigherToposTheory.SheafToposProducts.isGeometricPushforward_sheafGlobalSections,
    ``HigherToposTheory.SheafToposProducts.sheafGlobalSectionsGeometricMorphism,
    ``HigherToposTheory.SheafToposProducts.sheavesPostcomp,
    ``HigherToposTheory.SheafToposProducts.sheavesPostcomp_ι,
    ``HigherToposTheory.SheafToposProducts.isGeometricPushforward_sheavesPostcomp,
    ``HigherToposTheory.SheafToposProducts.sheavesPostcompGeometricMorphism,
    ``HigherToposTheory.SheafToposProducts.sheafToposProductComparison,
    ``HigherToposTheory.SheafToposProducts.sheafToposProductComparison_vertex,
    ``HigherToposTheory.SheafToposProducts.categoricalEquivalences_sheafToposProductComparison,
    ``HigherToposTheory.SheafToposProducts.hasSimplicialHomotopyInverse_equivalenceCoreMap_sheafToposProductComparison,
    ``HigherToposTheory.SheafToposProducts.funGeometricMorphismsSheafProductComparison,
    ``HigherToposTheory.SheafToposProducts.categoricalEquivalences_funGeometricMorphismsSheafProductComparison]
