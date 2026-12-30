module

import HigherToposTheory.Chapter7.OpenExtensionByZeroUniversal
import HigherToposTheory.Chapter7.OpenExtensionByZeroBoundary

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HigherToposTheory.OpenExtensionByZero

universe u

example : List Lean.Name :=
  [ ``HigherToposTheory.OpenExtensionByZero.locallyConstantOn
  , ``HigherToposTheory.OpenExtensionByZero.locallyConstantOn_iff
  , ``HigherToposTheory.OpenExtensionByZero.supported
  , ``HigherToposTheory.OpenExtensionByZero.supported_locallyConstant
  , ``HigherToposTheory.OpenExtensionByZero.supported_zero_off
  , ``HigherToposTheory.OpenExtensionByZero.restrict
  , ``HigherToposTheory.OpenExtensionByZero.restrict_apply
  , ``HigherToposTheory.OpenExtensionByZero.presheaf
  , ``HigherToposTheory.OpenExtensionByZero.presheaf_map_apply
  , ``HigherToposTheory.OpenExtensionByZero.presheaf_isSheaf
  , ``HigherToposTheory.OpenExtensionByZero.sheaf
  , ``HigherToposTheory.OpenExtensionByZero.unitSection
  , ``HigherToposTheory.OpenExtensionByZero.supportInclusionLinear
  , ``HigherToposTheory.OpenExtensionByZero.supportInclusion
  , ``HigherToposTheory.OpenExtensionByZero.supportInclusionLinear_injective
  , ``HigherToposTheory.OpenExtensionByZero.supportInclusion_mono
  , ``HigherToposTheory.OpenExtensionByZero.supportInclusion_unit
  , ``HigherToposTheory.OpenExtensionByZero.fiberOpen
  , ``HigherToposTheory.OpenExtensionByZero.mem_fiberOpen
  , ``HigherToposTheory.OpenExtensionByZero.fiberOpen_le
  , ``HigherToposTheory.OpenExtensionByZero.fiberOpen_le_support_of_ne_zero
  , ``HigherToposTheory.OpenExtensionByZero.iSup_fiberOpen
  , ``HigherToposTheory.OpenExtensionByZero.Sections
  , ``HigherToposTheory.OpenExtensionByZero.sectionRestrict
  , ``HigherToposTheory.OpenExtensionByZero.sectionRestrict_comp
  , ``HigherToposTheory.OpenExtensionByZero.sectionRestrict_refl
  , ``HigherToposTheory.OpenExtensionByZero.assemble
  , ``HigherToposTheory.OpenExtensionByZero.assemble_on_zero
  , ``HigherToposTheory.OpenExtensionByZero.assemble_on_constant
  , ``HigherToposTheory.OpenExtensionByZero.reconstruct
  , ``HigherToposTheory.OpenExtensionByZero.evaluate
  , ``HigherToposTheory.OpenExtensionByZero.evaluate_id
  , ``HigherToposTheory.OpenExtensionByZero.evaluate_reconstruct
  , ``HigherToposTheory.OpenExtensionByZero.reconstruct_evaluate
  , ``HigherToposTheory.OpenExtensionByZero.openFreeEquiv
  , ``HigherToposTheory.OpenExtensionByZero.openFreeEquiv_apply
  , ``HigherToposTheory.OpenExtensionByZero.openFreeEquiv_symm_apply
  , ``HigherToposTheory.OpenExtensionByZero.reconstruct_app
  , ``HigherToposTheory.OpenExtensionByZero.openFreeEquiv_natural
  , ``HigherToposTheory.OpenExtensionByZero.openFreeEquiv_natural_open
  , ``HigherToposTheory.OpenExtensionByZero.boundarySpace
  , ``HigherToposTheory.OpenExtensionByZero.boundaryInclusion
  , ``HigherToposTheory.OpenExtensionByZero.boundaryOpen
  , ``HigherToposTheory.OpenExtensionByZero.boundarySheaf
  , ``HigherToposTheory.OpenExtensionByZero.includeSupportLinear
  , ``HigherToposTheory.OpenExtensionByZero.includeSupport
  , ``HigherToposTheory.OpenExtensionByZero.boundaryRestrictLinear
  , ``HigherToposTheory.OpenExtensionByZero.boundaryRestriction
  , ``HigherToposTheory.OpenExtensionByZero.constantSection
  , ``HigherToposTheory.OpenExtensionByZero.boundaryRestrictLinear_include
  , ``HigherToposTheory.OpenExtensionByZero.boundaryRestrictLinear_eq_zero_iff
  , ``HigherToposTheory.OpenExtensionByZero.exact_on_opens
  , ``HigherToposTheory.OpenExtensionByZero.boundaryRestrictLinear_local_lift
  , ``HigherToposTheory.OpenExtensionByZero.boundaryRestriction_locallySurjective
  , ``HigherToposTheory.OpenExtensionByZero.boundaryRestriction_epi
  , ``HigherToposTheory.OpenExtensionByZero.includeSupportLinear_injective
  , ``HigherToposTheory.OpenExtensionByZero.moduleSheaf_hom_ext
  , ``HigherToposTheory.OpenExtensionByZero.includeSupport_mono
  , ``HigherToposTheory.OpenExtensionByZero.includeSupport_comp_boundaryRestriction
  , ``HigherToposTheory.OpenExtensionByZero.liftToSupport
  , ``HigherToposTheory.OpenExtensionByZero.intoKernel
  , ``HigherToposTheory.OpenExtensionByZero.kernelOfBoundaryRestriction
  , ``HigherToposTheory.OpenExtensionByZero.cokernelOfIncludeSupport
  , ``HigherToposTheory.OpenExtensionByZero.boundaryShortComplex
  , ``HigherToposTheory.OpenExtensionByZero.boundaryShortComplex_shortExact
  , ``HigherToposTheory.OpenExtensionByZero.globalSection_constant
  , ``HigherToposTheory.OpenExtensionByZero.puncturedOpen
  , ``HigherToposTheory.OpenExtensionByZero.boundarySeparatingSection
  , ``HigherToposTheory.OpenExtensionByZero.puncturedBoundary_not_surjective
  ]

-- The same supported functions, restrictions and universal property work
-- for integral coefficients in the actual module-valued sheaf category.
example {X : TopCat.{u}} (W : Opens X) (U : Opens X) (s : supported (ULift.{u} ℤ) W U) :
    (presheaf (ULift.{u} ℤ) W).map (𝟙 (op U)) s = s := by
  exact ConcreteCategory.congr_hom ((presheaf (ULift.{u} ℤ) W).map_id (op U)) s

example {X : TopCat.{u}} {R : Type u} [CommRing R] (W : Opens X)
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (η : sheaf R W ⟶ F) :
    openFreeEquiv F W η = η.hom.app (op W) (unitSection R W) :=
  openFreeEquiv_apply F W η

example {X : TopCat.{u}} {R : Type u} [CommRing R] (V W : Opens X) (h : V ≤ W)
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) (η : sheaf R W ⟶ F) :
    openFreeEquiv F V (supportInclusion R h ≫ η) =
      sectionRestrict F h (openFreeEquiv F W η) :=
  openFreeEquiv_natural_open F V h η

example {X : TopCat.{u}} {R : Type u} [CommRing R] (W : Opens X) :
    (boundaryShortComplex R W).ShortExact := boundaryShortComplex_shortExact R W
