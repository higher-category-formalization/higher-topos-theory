module

import HigherToposTheory.Chapter5.FiniteProductEnvelopeSubcategory

/-!
# Public API and module-exposure checks for HTT Notation 5.5.9.4
-/

open CategoryTheory HigherToposTheory HigherToposTheory.FiniteProductEnvelopeSubcategory

namespace HigherToposTheoryTests.FiniteProductEnvelopeSubcategoryImports

-- Verify public name resolution across all sections of HTT Notation 5.5.9.4.
example : List Lean.Name :=
  [ ``HigherToposTheory.FiniteProductEnvelopeSubcategory,
    ``FiniteProductEnvelopeSubcategory.Index,
    ``FiniteProductEnvelopeSubcategory.component,
    ``FiniteProductEnvelopeSubcategory.ofFamily,
    ``FiniteProductEnvelopeSubcategory.Hom,
    ``FiniteProductEnvelopeSubcategory.reindex,
    ``FiniteProductEnvelopeSubcategory.reindex_surjective,
    ``FiniteProductEnvelopeSubcategory.componentMap,
    ``FiniteProductEnvelopeSubcategory.homMk,
    ``FiniteProductEnvelopeSubcategory.isoOfEnvelopeIso,
    ``FiniteProductEnvelopeSubcategory.indexEquivOfIso,
    ``FiniteProductEnvelopeSubcategory.inclusion,
    ``FiniteProductEnvelopeSubcategory.mem_essImage_inclusion_iff,
    ``FiniteProductEnvelopeSubcategory.exists_map_inclusion_iff,
    ``FiniteProductEnvelopeSubcategory.emptyFamily,
    ``FiniteProductEnvelopeSubcategory.isTerminal_emptyFamily,
    ``FiniteProductEnvelopeSubcategory.emptyFamily_not_mem_essImage_inclusion,
    ``FiniteProductEnvelopeSubcategory.theta,
    ``FiniteProductEnvelopeSubcategory.theta_comp_inclusion,
    ``FiniteProductEnvelopeSubcategory.fullyFaithfulTheta,
    ``FiniteProductEnvelopeSubcategory.nonSurjectiveProjection,
    ``FiniteProductEnvelopeSubcategory.not_exists_map_nonSurjectiveProjection,
    ``FiniteProductEnvelopeSubcategory.not_full_inclusion_of_nonempty,
    ``FiniteProductEnvelopeSubcategory.isEmpty_of_isEmpty,
    ``FiniteProductEnvelopeSubcategory.full_inclusion_of_isEmpty,
    ``FiniteProductEnvelopeSubcategory.productFan,
    ``FiniteProductEnvelopeSubcategory.isLimitProductFan,
    ``FiniteProductEnvelopeSubcategory.selfProductFan,
    ``FiniteProductEnvelopeSubcategory.isLimitSelfProductFan,
    ``FiniteProductEnvelopeSubcategory.hasFiniteProducts_envelope,
    ``FiniteProductEnvelopeSubcategory.mapEnvelopePlus,
    ``FiniteProductEnvelopeSubcategory.preservesFiniteProducts_mapEnvelopePlus,
    ``FiniteProductEnvelopeSubcategory.mapEnvelope,
    ``FiniteProductEnvelopeSubcategory.mapEnvelope_comp_inclusion,
    ``FiniteProductEnvelopeSubcategory.phiPlus,
    ``FiniteProductEnvelopeSubcategory.phi,
    ``FiniteProductEnvelopeSubcategory.phiPlus_map_π,
    ``FiniteProductEnvelopeSubcategory.preservesFiniteProducts_phiPlus,
    ``FiniteProductEnvelopeSubcategory.thetaCompPhiPlusIso,
    ``FiniteProductEnvelopeSubcategory.thetaCompPhiIso,
    ``FiniteProductEnvelopeSubcategory.freeFiniteProductsIso,
    ``FiniteProductEnvelopeSubcategory.EPlusObj,
    ``FiniteProductEnvelopeSubcategory.ePlusProjection,
    ``FiniteProductEnvelopeSubcategory.EPlusFunctor,
    ``FiniteProductEnvelopeSubcategory.EObj,
    ``FiniteProductEnvelopeSubcategory.EFunctor,
    ``FiniteProductEnvelopeSubcategory.restrict,
    ``FiniteProductEnvelopeSubcategory.thetaRestrictCompEIso,
    ``FiniteProductEnvelopeSubcategory.EPlusFunctorIsoExtend,
    ``FiniteProductEnvelopeSubcategory.SkeletalEnvPlus,
    ``FiniteProductEnvelopeSubcategory.SkeletalEnv,
    ``FiniteProductEnvelopeSubcategory.ofSkeletalPlus,
    ``FiniteProductEnvelopeSubcategory.ofSkeletal,
    ``FiniteProductEnvelopeSubcategory.ofSkeletal_comp_inclusion,
    ``FiniteProductEnvelopeSubcategory.skeletalEquivalencePlus,
    ``FiniteProductEnvelopeSubcategory.skeletalEquivalence,
    ``FiniteProductEnvelopeSubcategory.essentiallySmall_envelope,
    ``FiniteProductEnvelopeSubcategory.essentiallySmall_subcategory,
    ``FiniteProductEnvelopeSubcategory.LFunctor,
    ``FiniteProductEnvelopeSubcategory.LPlusFunctor,
    ``FiniteProductEnvelopeSubcategory.alphaNat,
    ``FiniteProductEnvelopeSubcategory.alphaNat_app_app,
    ``FiniteProductEnvelopeSubcategory.betaNat,
    ``FiniteProductEnvelopeSubcategory.lanUnit_comp_betaNat_app,
    ``FiniteProductEnvelopeSubcategory.alpha_comp_beta_app_app,
    ``FiniteProductEnvelopeSubcategory.simplicialEPlus,
    ``FiniteProductEnvelopeSubcategory.simplicialE,
    ``FiniteProductEnvelopeSubcategory.simplicialL,
    ``FiniteProductEnvelopeSubcategory.simplicialLPlus,
    ``FiniteProductEnvelopeSubcategory.simplicialAlpha,
    ``FiniteProductEnvelopeSubcategory.simplicialBeta ]

-- Verify `@[expose]` definitional unfolding for `module` consumers.
example {C : Type*} [Category* C] (c : C) :
    (inclusion.{0} C).obj ((theta.{0} C).obj c) = (FiniteProductEnvelope.theta.{0} C).obj c := rfl

example {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    mapEnvelope.{0} F ⋙ inclusion.{0} D = inclusion.{0} C ⋙ mapEnvelopePlus.{0} F := rfl

example {C : Type*} [Category* C] :
    ofSkeletal.{0} C ⋙ inclusion.{0} C = SkeletalEnv.inclusion C ⋙ ofSkeletalPlus.{0} C := rfl

end HigherToposTheoryTests.FiniteProductEnvelopeSubcategoryImports
