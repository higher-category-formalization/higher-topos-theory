module

import HigherToposTheory

open HigherToposTheory

-- Unconditional generated groupoid resolutions for presentable ∞-categories (HTT Remark 6.1.4.4)
example : List Lean.Name :=
  [ ``hasSimplicialRealizations_of_simplicialColimits
  , ``hasSimplicialRealizations_of_admitsSmallColimits
  , ``hasSimplicialRealizations_of_isPresentable
  , ``hasZeroTruncationLimits_of_admitsSmallLimits
  , ``hasZeroTruncationLimits_of_isPresentable_max
  , ``hasZeroTruncationLimits_of_isPresentable
  , ``isReflectiveSubcategory_groupoidObjectProperty_of_presentable_simplicialObjects
  , ``hasGroupoidLocalizations_of_presentable_simplicialObjects
  , ``generatesGroupoidResolutions_of_presentable_simplicialObjects
  , ``exists_exhibitsGroupoidResolution_of_presentable_simplicialObjects
  , ``exists_exhibitsGroupoidResolution_with_lemmas_of_presentable_simplicialObjects
  , ``isReflectiveSubcategory_groupoidObjectProperty_of_isPresentable
  , ``hasGroupoidLocalizations_of_isPresentable
  , ``generatesGroupoidResolutions_of_isPresentable
  , ``exists_exhibitsGroupoidResolution_of_isPresentable
  , ``exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable
  , ``simplicialResolutionProperty_eq_resolutionObjects
  , ``simplicialResolutions_eq_fullSubcategory_resolutionObjects
  , ``simplicialResolutionsForget
  , ``trivialKanFibrations_simplicialResolutionsForget_of_hasSimplicialRealizations
  , ``trivialKanFibrations_simplicialResolutionsForget_of_isPresentable
  , ``groupoidResolutionProperty
  , ``groupoidResolutions
  , ``mem_groupoidResolutions_obj_zero_iff
  , ``groupoidResolutionProperty_mk_iff_forget
  , ``groupoidResolutionProperty_eq_preimage
  , ``groupoidResolutionsForget
  , ``groupoidResolutionsForget_ι
  , ``groupoidResolutionsForget_ι_assoc
  , ``trivialKanFibrations_groupoidResolutionsForget
  , ``isLocalizationMorphism_groupoidResolutionProperty_iff
  , ``HasGroupoidResolutionLocalizations
  , ``isReflectiveSubcategory_groupoidResolutionProperty_iff
  , ``generatesGroupoidResolutions_iff_isReflectiveSubcategory_groupoidResolutionProperty
  , ``isReflectiveSubcategory_groupoidResolutionProperty_of_groupoidObjectProperty
  , ``isReflectiveSubcategory_groupoidResolutionProperty_iff_groupoidObjectProperty
  , ``isPresentableQuasicategory_simplicialResolutions_of_presentable_simplicialObjects
  , ``isStronglyReflective_groupoidResolutionProperty_of_presentable_simplicialObjects
  , ``isPresentableQuasicategory_simplicialResolutions
  , ``isStronglyReflectiveSubcategory_groupoidResolutionProperty
  , ``isReflectiveSubcategory_groupoidResolutionProperty_of_isPresentable
  , ``hasGroupoidResolutionLocalizations_of_isPresentable
  ]
