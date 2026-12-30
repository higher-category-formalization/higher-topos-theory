module

import HigherToposTheory

-- The umbrella import alone must expose the fibrant simplicial categories API (HTT Remark 1.1.4.3).
example : List Lean.Name := [
  ``HigherToposTheory.IsLocallyQuasicategorical,
  ``HigherToposTheory.IsFibrantSimplicialCategory,
  ``HigherToposTheory.IsFibrantSimplicialCategory.isLocallyQuasicategorical,
  ``HigherToposTheory.isFibrantSimplicialCategory_singularEnrichment,
  ``HigherToposTheory.simplicialNerve_quasicategory_of_isFibrant,
  ``HigherToposTheory.isLocallyQuasicategorical_nerveEnrichedCat,
  ``HigherToposTheory.not_isFibrantSimplicialCategory_nerveEnrichedCat,
  ``HigherToposTheory.NerveTwoCatObj,
  ``HigherToposTheory.nerveTwoCatCat,
  ``HigherToposTheory.instEnrichedCategoryNerveTwoCatObj,
  ``HigherToposTheory.nerveEnrichedTwoCat,
  ``HigherToposTheory.isLocallyQuasicategorical_nerveEnrichedTwoCat,
  ``HigherToposTheory.not_isFibrantSimplicialCategory_nerveEnrichedTwoCat,
  ``HigherToposTheory.exists_locallyQuasicategorical_not_fibrant]
