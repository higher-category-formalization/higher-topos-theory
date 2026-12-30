module

import HigherToposTheory.Chapter4.KanTensorHomotopyColimit

/-!
# HTT Theorem A.3.5.15 for a sequence of simplicial categories

Let `p : ℕ ⥤ Cat_Δ` be the constant sequence on the simplicial walking arrow `[1]`. HTT Lemma
A.3.5.13 provides a projectively cofibrant diagram `Q` with a pointwise weak equivalence
`Q ⟶ p`. HTT Theorem A.3.5.15 then says that `colim Q ⊗ [1]`, with the legs `ι_n ⊗ [1]`, is a
homotopy colimit of the sequence `n ↦ Q(n) ⊗ [1]`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace KanTensorHomotopyColimitExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

local instance : ModelCategory SmallSimplicialCategory.{0} :=
  isExcellentModelCategory_kan.{0}.enrichedModel

local instance : HasColimitsOfSize.{0, 0} SmallSimplicialCategory.{0} :=
  isExcellentModelCategory_kan.{0}.hasColimitsOfSize_enrichedCat

private abbrev interval : SmallSimplicialCategory.{0} := walkingArrow (𝟙_ SSet.{0})

example : ∃ Q : ProjectiveCofibrantReplacement ((Functor.const ℕ).obj interval),
    IsHomotopyColimit ((enrichedTensorRight interval).mapCocone (colimit.cocone Q.diagram)) := by
  let h := factorizationData (cofibrations SmallSimplicialCategory.{0})
    (trivialFibrations SmallSimplicialCategory.{0}) (walkingArrowToIsomorphism SSet.{0})
  have : Cofibration h.i := (cofibration_iff _).2 h.hi
  have : WeakEquivalence h.p := (weakEquivalence_iff _).2 h.hp.2
  obtain ⟨Q, -, hQ⟩ := isExcellentModelCategory_kan.{0}.grothLocalization_homotopyColimit
    ((Functor.const ℕ).obj interval) h.i h.p h.fac
  exact ⟨⟨Q.diagram, _, hQ, Q.cofibrant⟩,
    isHomotopyColimit_tensorRight_sSet Q.diagram Q.cofibrant interval⟩

end

end KanTensorHomotopyColimitExamples
