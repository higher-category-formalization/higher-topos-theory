module

import HigherToposTheory.Chapter3.EnrichedModel.CartesianMultiplication
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory

/-!
# Multiplication of simplicial categories and homotopy colimits

For `S = sSet` with the Kan model structure, which is excellent and Cartesian, the tensor product
of simplicial categories is their product in `Cat_Δ`. For the simplicial walking arrow `[1]`, the
product `[1] × [1]` (the simplicial category of the commutative square) has the pairs of objects
of `[1]` as objects. It presents a homotopy product, and multiplication in `Cat_Δ` preserves
homotopy colimits in the sense of HTT Definition A.3.6.5, as used for condition (iii) in the proof
of HTT Proposition A.3.6.16.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace CartesianMultiplicationExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

local instance : ModelCategory SmallSimplicialCategory.{0} :=
  isExcellentModelCategory_kan.{0}.enrichedModel

private abbrev interval : SmallSimplicialCategory.{0} := walkingArrow (𝟙_ SSet.{0})

/-- The first projection of `[1] × [1]` forgets the second coordinate. -/
example (x y : interval) :
    (tensorFst interval interval).obj (⟨x, y⟩ : EnrichedTensor interval interval) = x :=
  rfl

/-- The pairing of the two identities is the diagonal `[1] ⟶ [1] × [1]`. -/
example (x : interval) :
    (tensorLift (𝟙 interval) (𝟙 interval)).obj x = (⟨x, x⟩ : EnrichedTensor interval interval) :=
  rfl

/-- The chosen product `[1] ⨯ [1]` in `Cat_Δ` presents a homotopy product. -/
example : PresentsHomotopyProduct (prod.fst : interval ⨯ interval ⟶ interval) prod.snd :=
  isExcellentModelCategory_kan.{0}.presentsHomotopyProduct_prod _ _

/-- Multiplication in `Cat_Δ` preserves homotopy colimits (HTT Definition A.3.6.5), for every
object, in particular for `[1]`. -/
example :
    letI := isExcellentModelCategory_kan.{0}.isLocallyPresentable_enrichedCat
    MultiplicationPreservesHomotopyColimits.{0} interval :=
  isExcellentModelCategory_kan.{0}.multiplicationPreservesHomotopyColimits interval

end

end CartesianMultiplicationExamples
