module

import HigherToposTheory

/-!
# Root-import public API check for `HigherToposTheory.Chapter6.BorelMooreSheafExtension`
-/

namespace BorelMooreSheafExtensionPublicAPITest

#check @HigherToposTheory.BorelMooreSheafExtension.admitsPullbacks_modCat
#check @HigherToposTheory.BorelMooreSheafExtension.piChainComplexProj
#check @HigherToposTheory.BorelMooreSheafExtension.piChainComplexLift
#check @HigherToposTheory.BorelMooreSheafExtension.discreteNerveShrinkIso
#check @HigherToposTheory.BorelMooreSheafExtension.piChainComplexCone
#check @HigherToposTheory.BorelMooreSheafExtension.simplicialLeftConeDiagram_piChainComplexCone
#check @HigherToposTheory.BorelMooreSheafExtension.isLimitDiagram_piChainComplexCone
#check @HigherToposTheory.BorelMooreSheafExtension.admitsSmallProducts_modCat
#check @HigherToposTheory.BorelMooreSheafExtension.admitsSmallLimits_modCat
#check @HigherToposTheory.BorelMooreSheafExtension.admitsSmallColimits_modCat_op
#check @HigherToposTheory.BorelMooreSheafExtension.uliftOpensEquiv
#check @HigherToposTheory.BorelMooreSheafExtension.borelMoorePresheaf
#check @HigherToposTheory.BorelMooreSheafExtension.borelMooreCochainPresheaf
#check @HigherToposTheory.BorelMooreSheafExtension.isFinal_borelMoorePresheaf_bot
#check @HigherToposTheory.BorelMooreSheafExtension.isPullbackSquare_borelMoorePresheaf_union
#check @HigherToposTheory.BorelMooreSheafExtension.isLimitDiagram_posetCone_of_finCover
#check @HigherToposTheory.BorelMooreSheafExtension.finSupSieve
#check @HigherToposTheory.BorelMooreSheafExtension.isCoveringSieve_finSupSieve
#check @HigherToposTheory.BorelMooreSheafExtension.finSupSieve_nonempty
#check @HigherToposTheory.BorelMooreSheafExtension.finSupSieve_sup_mem
#check @HigherToposTheory.BorelMooreSheafExtension.isLimitDiagram_posetCone_sieve_iff_finSup
#check @HigherToposTheory.BorelMooreSheafExtension.isLimitDiagram_posetCone_of_directed
#check @HigherToposTheory.BorelMooreSheafExtension.isSheaf_borelMoorePresheaf
#check @HigherToposTheory.BorelMooreSheafExtension.exists_colimitPreserving_sheafExtension
#check @HigherToposTheory.BorelMooreSheafExtension.isFinal_setSheavesInclusion_smallReprOpen_top
#check @HigherToposTheory.BorelMooreSheafExtension.isFinal_limitConeApex_of_forall_isFinal
#check @HigherToposTheory.BorelMooreSheafExtension.exists_coproductDiagram_setSheavesInclusion_reprs
#check @HigherToposTheory.BorelMooreSheafExtension.isFinal_borelMooreComplex_chart
#check @HigherToposTheory.BorelMooreSheafExtension.not_isFinal_borelMooreComplex_hilbertCube_top
#check @HigherToposTheory.BorelMooreSheafExtension.exists_borelMooreSheafExtension_hilbertCube
#check @HigherToposTheory.BorelMooreSheafExtension.not_isFinal_realization_hilbertCubeHypercover
#check @HigherToposTheory.BorelMooreSheafExtension.not_isEffectiveHypercovering_hilbertCubeHypercover
#check @HigherToposTheory.BorelMooreSheafExtension.hypercompletion_sheavesOfSpace_qSpace_ne_top
#check @HigherToposTheory.BorelMooreSheafExtension.htt_6_5_4_8

-- Symbolic universe instantiation checks for headline HTT 6.5.4.8 exports.
universe u

example (X : TopCat.{u}) [CompactSpace X] [T2Space X] (k : Type u) [Field k] :
    HigherToposTheory.IsSheaf
      (HigherToposTheory.BorelMooreSheafExtension.borelMoorePresheaf X k) :=
  HigherToposTheory.BorelMooreSheafExtension.isSheaf_borelMoorePresheaf X k

example (k : Type u) [Field k] :
    HigherToposTheory.PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
      (HigherToposTheory.BorelMooreHypercoverCounterexample.ModCat k).op :=
  HigherToposTheory.BorelMooreSheafExtension.admitsSmallColimits_modCat_op k

example :
    HigherToposTheory.IsHypercovering
        HigherToposTheory.BorelMooreHypercoverCounterexample.hilbertCubeHypercover.{u} ∧
      ¬ HigherToposTheory.IsEffectiveHypercovering
        HigherToposTheory.BorelMooreHypercoverCounterexample.hilbertCubeHypercover.{u} ∧
      (∀ {W : HigherToposTheory.AugmentedSimplicialObjectIn
          (HigherToposTheory.sheavesOfSpace
            HigherToposTheory.BorelMooreHypercoverCounterexample.QSpace.{u}
            HigherToposTheory.spaces.{u} : SSet.{u + 1})},
        HigherToposTheory.IsGeometricRealization
            HigherToposTheory.BorelMooreHypercoverCounterexample.hilbertCubeHypercover.{u} W →
          HigherToposTheory.IsNConnectiveObject ⊤
              (W.app (Opposite.op (SimplexCategory.mk 0)) HigherToposTheory.augmentedEmptyVertex) ∧
            ¬ LeanFormalizations.Quasicategories.IsFinal
              (HigherToposTheory.sheavesOfSpace
                HigherToposTheory.BorelMooreHypercoverCounterexample.QSpace.{u}
                HigherToposTheory.spaces.{u} : SSet.{u + 1})
              (W.app (Opposite.op (SimplexCategory.mk 0)) HigherToposTheory.augmentedEmptyVertex)) ∧
      HigherToposTheory.hypercompletion
          (HigherToposTheory.sheavesOfSpace
            HigherToposTheory.BorelMooreHypercoverCounterexample.QSpace.{u}
            HigherToposTheory.spaces.{u} : SSet.{u + 1}) ≠ ⊤ :=
  HigherToposTheory.BorelMooreSheafExtension.htt_6_5_4_8.{u}

end BorelMooreSheafExtensionPublicAPITest
