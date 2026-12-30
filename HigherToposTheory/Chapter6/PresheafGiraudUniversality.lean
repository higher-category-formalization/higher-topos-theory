module

public import HigherToposTheory.Chapter6.PresheafDisjointCoproducts
public import HigherToposTheory.Chapter6.SpacesDisjointCoproducts
public import HigherToposTheory.Chapter6.PresheafGiraudLimits
public import HigherToposTheory.Chapter6.PresheafGiraudColimits

public section

universe u

namespace HigherToposTheory

/-- The printed presheaves have disjoint coproducts by the original spaces
theorem and pointwise evaluation. -/
theorem hasDisjointCoproducts_printedPresheaves_original (A : SSet.{u}) :
    DisjointCoproductPullback.HasDisjointCoproducts (printedPresheaves A) :=
  hasDisjointCoproducts_functorSpaces _ spaces_hasDisjointCoproducts_original

end HigherToposTheory
