module

import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter6.LocalModelStructure.Main
import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter7.HypercoverAugmentation
import Examples.SplitHypercoverResolution

/-!
# Localizing the augmentation of the two-open cover

The split refinement of the two-open cover of `Bool` has no map back from the terminal
representable. Its original augmentation has a commuting fibrant replacement square, and the
edge given by that square becomes an equivalence under the chosen sheafification and
hypercompletion.
-/

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HypercoverAugmentationExample

open HypercoverFiniteRefinement HypercoverFiniteRefinementExample
  LocalModelStructure SplitHypercoverResolutionExample

local notation "J" => Opens.grothendieckTopology Bool
local notation "Psh" => (Opens Bool)ᵒᵖ ⥤ SSet
local notation "Shv" => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))

attribute [local instance] kanQuillenModelCategory

private theorem twoOpenAugmentation :
    ∃ (M I : ModelCategory Psh)
      (hMcof : letI := M; cofibrations Psh = injectiveCofibrations (Opens Bool)ᵒᵖ SSet)
      (hMw : letI := M; weakEquivalences Psh = localEquivalences J)
      (hIcof : letI := I; cofibrations Psh = injectiveCofibrations (Opens Bool)ᵒᵖ SSet)
      (hIw : letI := I; weakEquivalences Psh = diagramWeakEquivalences (Opens Bool)ᵒᵖ SSet)
      (a : presheaves (nerve (Opens Bool)) ⟶ Shv)
      (L : Shv ⟶ SSet.Subcomplex.toSSet (hypercompletion Shv)),
      IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι ∧
      IsQuasicategoryLeftAdjoint L (hypercompletion Shv).ι ∧
      (letI := M
       ∃ (W : Psh) (p : W ⟶ G), IsSplitHypercover J p ∧ IsEmpty (G ⟶ W) ∧
         ∃ (A B : Psh) (i : W ⟶ A) (j : G ⟶ B) (q : A ⟶ B)
           (hA : BifibrantFor M A) (hB : BifibrantFor M B),
           i ≫ q = p ≫ j ∧ trivialCofibrations Psh i ∧ trivialCofibrations Psh j ∧
             trivialFibrations Psh q ∧
             IsEquivalenceEdge
               (strictBifibrantArrow I (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hA)
                 (bifibrantFor_injective_of_local J M I hMcof hMw hIcof hIw hB) q ≫
                   injectivePresheafComparison (Opens Bool) I hIcof hIw ≫ a ≫ L)) := by
  obtain ⟨M, hMcof, hMw, _, _, _⟩ := exists_localModelStructure J
  let : IsLocallyPresentable.{0} SSet.{0} := KanModelStructure.combinatorial.1
  let : IsSmall.{0} SSet.modelCategoryQuillen.I.{0} := KanModelStructure.combinatorial.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{0} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨I, _, _, _, _, hIcof, hIw, _, _, _, _⟩ := exists_injectiveDiagramModelCategory
    (Opens Bool)ᵒᵖ SSet.{0} SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
    hI SSet.modelCategoryQuillen.fibrations_eq.symm
  obtain ⟨a, ha, _⟩ := exists_topologicalLocalization_sheavesOnSite (nerveTopology J)
  let : (Shv : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨L, hL⟩ := (isInfinityTopos_sheavesOnSite
    (nerveTopology J)).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨W, p, _, lift, hp, _, _, _⟩ := refinement_exists
  obtain ⟨_, _, _, A, B, i, j, q, hA, hB, square, hi, hj, hq, image, equiv⟩ :=
    exists_hypercompletionAugmentation J M I hMcof hMw hIcof hIw hp.1
  refine ⟨M, I, hMcof, hMw, hIcof, hIw, a, L, ha.adjunction, hL.adjunction,
    W, p, hp, ⟨refinement_no_global_section lift⟩, A, B, i, j, q, hA, hB, square, hi, hj, hq, ?_⟩
  simpa only [Category.assoc] using
    (compare_sheafification_hypercompletion J ha.adjunction hL.adjunction image equiv).1

end HigherToposTheory.HypercoverAugmentationExample
