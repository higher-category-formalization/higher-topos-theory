module

public import HigherToposTheory.Chapter1.FibrantSimplicialCategories
public import HigherToposTheory.Chapter1.TopologicalEquivalences

/-!
# Examples of fibrant and non-fibrant locally quasicategorical simplicial categories

Contrasts the fibrant singular enrichment of the non-discrete topological category
`TopologicalCategory.unitIntervalMonoid` (whose hom space is `[0, 1]`) with the
locally quasicategorical, non-fibrant small simplicial category `nerveEnrichedTwoCat`.
-/

@[expose] public section

open CategoryTheory HigherToposTheory

namespace HigherToposTheory.FibrantSimplicialCategories.Examples

/-- The singular enrichment of the non-discrete topological monoid `[0, 1]` is fibrant
and hence locally quasicategorical. -/
theorem unitIntervalMonoid_singular_fibrant :
    IsFibrantSimplicialCategory.{0, 0}
        (singularEnrichment TopologicalCategory.unitIntervalMonoid.{0, 0}) ∧
      IsLocallyQuasicategorical.{0, 0}
        (singularEnrichment TopologicalCategory.unitIntervalMonoid.{0, 0}) :=
  let hf := isFibrantSimplicialCategory_singularEnrichment
    TopologicalCategory.unitIntervalMonoid.{0, 0}
  ⟨hf, hf.isLocallyQuasicategorical⟩

/-- The small simplicial category `nerveEnrichedTwoCat` separates the two notions:
every hom is a quasicategory, yet it is not fibrant. -/
theorem nerveEnrichedTwoCat_separates :
    IsLocallyQuasicategorical.{0, 0} nerveEnrichedTwoCat.{0} ∧
      ¬ IsFibrantSimplicialCategory.{0, 0} nerveEnrichedTwoCat.{0} :=
  ⟨isLocallyQuasicategorical_nerveEnrichedTwoCat.{0},
    not_isFibrantSimplicialCategory_nerveEnrichedTwoCat.{0}⟩

end HigherToposTheory.FibrantSimplicialCategories.Examples
