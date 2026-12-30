module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonSpineRestriction
public import HigherToposTheory.Chapter4.WeakExponentialLimit.WalkingArrowFactors

/-!
# The mapping-space end comparison

The prism proves the comparison for one arrow. Gluing arrows, restricting to
spines and then applying skeletal induction gives the same canonical map for
every indexing simplicial set. This step towards HTT A.3.6.15 does not need a
choice of readback on the fibers of the end.
-/

public section

set_option autoImplicit false

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

/-- The end formula of GHN Proposition 5.1, for the strict section model of
the end and the right mapping space of the functor quasicategory. -/
theorem endComparisonEquivalence (K : SSet.{u}) : EndComparisonEquivalence K :=
  endComparisonEquivalence_of_stdSimplex_one endComparisonEquivalence_stdSimplex_one K

variable {K C : SSet.{u}} [C.Quasicategory]

/-- Evaluating transformations on twisted arrows is a simplicial homotopy
equivalence. The indexing simplicial set need not be a quasicategory. -/
theorem hasSimplicialHomotopyInverse_rightTransformationsToEnd (Z E : K ⟶ C) :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) :=
  endComparisonEquivalence K C Z E

/-- The identity of `E` is final in the right fibration of ends with target `E`. -/
theorem endOverDiagrams_isFinal (E : K ⟶ C) :
    IsFinal (endOverDiagrams E) (SSet.yonedaEquiv (endOverDiagramsIdentity E)) :=
  (endOverDiagrams_isFinal_iff E).2 fun Z ↦
    hasSimplicialHomotopyInverse_rightTransformationsToEnd Z E

/-- Every classified section of the original end agrees up to homotopy over
the lifted product base with the evaluation of a diagram edge. -/
theorem exists_classifiedEndSectionMatchesEdge [K.Quasicategory] {Z E : K ⟶ C}
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e :=
  exists_classifiedEndSectionMatchesEdge_of_endComparisonEquivalence (endComparisonEquivalence K) s

end HigherToposTheory.WeakExponentialLimit
