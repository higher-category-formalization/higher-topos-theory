module

import HigherToposTheory.Appendix.ProjectiveYonedaOriginalQuillenSpan
import HigherToposTheory.Chapter1.HomotopyColimitMultiplicationCounterexample
import HigherToposTheory.Chapter1.HomotopyLeftKanReplacement
import HigherToposTheory.Chapter4.ModelStructureChange
import HigherToposTheory.Chapter4.GeometricUniverseLift
import Mathlib.CategoryTheory.Presentable.Adjunction
import all Examples.DerivedQuillenAdjunction
import all Examples.ModelStructureChange

/-!
Two models on the walking arrow have disjoint bifibrant objects. Their
actual weighted span has endpoints in object universe zero and a strict
presheaf middle in universe one. The reverse comparison returns to
simplicial universe zero and sends the bottom vertex to the top.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra SSet
open HigherToposTheory.ModelStructureChange HigherToposTheory.ProjectiveYoneda
open HigherToposTheory.EnrichedPresheafWeightedRealization
open scoped Simplicial SimplicialSelfEnrichment

noncomputable section

set_option backward.isDefEq.respectTransparency false in
example :
    letI : ModelCategory (Underlying (Fin 2)) := few
    letI : ModelCategory (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := many
    let A : SimplicialModelCat.{0, 0} :=
      SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) fewModel
    let B : SimplicialModelCat.{0, 0} :=
      SimplicialModelCat.ofEnrichedOrdinaryModel
        (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) manyModel
    ∃ (K : SSet.{0}) (P : SimplicialModelCat.{0, 1}),
      P.carrier = EnrichedPresheaf SSet.{0} (realizationSingularCategory K) ∧
      Nonempty (P.QuillenEquivalence A) ∧ Nonempty (P.QuillenEquivalence B) ∧
      ∃ f : A.bifibrantNerve ⟶ B.bifibrantNerve, categoricalEquivalences f ∧
        ∀ x, (show Fin 2 from
          (simplicialNerveVertexEquiv _ (f.app (Opposite.op ⦋0⦌) x)).val) = 1 := by
  let : ModelCategory (Underlying (Fin 2)) := few
  let : ModelCategory (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := many
  let : IsLocallyPresentable.{0} (Fin 2) :=
    HomotopyLeftKanReplacement.isLocallyPresentable_of_finite (Fin 2)
  let hPres : IsLocallyPresentable.{0} (Underlying (Fin 2)) :=
    (originalEquivalence (Fin 2)).symm.isLocallyPresentable
  let : IsLocallyPresentable.{0} (Underlying (Fin 2)) := hPres
  let : IsLocallyPresentable.{0} (ForgetEnrichment SSet.{0} (WithModel Arrow₂ many)) := hPres
  have hCombA := isCombinatorialModelCategory_of_small (C := Underlying (Fin 2))
  have hCombB := isCombinatorialModelCategory_of_small
    (C := ForgetEnrichment SSet.{0} (WithModel Arrow₂ many))
  obtain ⟨f, hf, _⟩ := exists_nerve_equivalence_of_modelStructures (C := Arrow₂) (I := many)
    fewModel manyModel (fun _ _ _ _ ↦ trivial) rfl
  obtain ⟨K, P, hP, ⟨qA⟩, ⟨qB⟩⟩ :=
    exists_originalQuillenSpan_of_categoricalEquivalence fewModel manyModel hCombA hCombB hf
  obtain ⟨g, hg⟩ := SimplicialModelCat.exists_categoricalEquivalence_of_quillenSpan qA qB
  exact ⟨K, P, hP, ⟨qA⟩, ⟨qB⟩, g, hg, fun _ ↦ eq_one _⟩

namespace IndependentOriginalEndpoints

open CategoryTheory.Limits SplitUniverseQuillen SplitUniverseQuillen.ObjectPresentation MorphismProperty

private abbrev OriginalRight := WithModel Arrow₂ many

private abbrev Right := ForgetEnrichment SSet.{0} (Objects.{1} OriginalRight)

private local instance : ModelCategory Right := model OriginalRight

private theorem rightSimplicial : IsSimplicialModelCategory.{0} Right :=
  isSimplicialModelCategory_objects manyModel

private def left : SimplicialModelCat.{0, 0} :=
  letI : ModelCategory (Underlying (Fin 2)) := few
  SimplicialModelCat.ofEnrichedOrdinaryModel (Underlying (Fin 2)) fewModel

private def right : SimplicialModelCat.{0, 1} :=
  SimplicialModelCat.ofEnrichedOrdinaryModel Right rightSimplicial

private abbrev liftLeft := SSet.uliftFunctor.{1, 0}
private abbrev liftRight := SSet.uliftFunctor.{1, 1}

set_option backward.isDefEq.respectTransparency false in
/-- The right input keeps its level-one carrier. The comparison recovered from
the weighted span through a chain at level two sends the original bottom vertex
to the presented top. -/
example :
    ∃ (K : SSet.{0}) (P : SimplicialModelCat.{0, 1}),
      P.carrier = EnrichedPresheaf SSet.{0} (realizationSingularCategory K) ∧
      Nonempty (P.QuillenEquivalence left) ∧ Nonempty (P.QuillenEquivalence right) ∧
      ∃ e : liftLeft.obj left.bifibrantNerve ⟶ liftRight.obj right.bifibrantNerve,
        categoricalEquivalences e ∧
          ∃ x : (liftLeft.obj left.bifibrantNerve) _⦋0⦌,
            (show Fin 2 from (simplicialNerveVertexEquiv _ x.down).val) = 0 ∧
            (show Fin 2 from
              (simplicialNerveVertexEquiv _ (e.app (Opposite.op ⦋0⦌) x).down).val.down) = 1 := by
  let : ModelCategory (Underlying (Fin 2)) := few
  let : IsLocallyPresentable.{0} (Fin 2) :=
    HomotopyLeftKanReplacement.isLocallyPresentable_of_finite (Fin 2)
  let : IsLocallyPresentable.{0} (Underlying (Fin 2)) :=
    (originalEquivalence (Fin 2)).symm.isLocallyPresentable
  let : IsLocallyPresentable.{0} (ForgetEnrichment SSet.{0} OriginalRight) :=
    (originalEquivalence (Fin 2)).symm.isLocallyPresentable
  let : IsLocallyPresentable.{0} Right := (ordinary OriginalRight).isLocallyPresentable
  let : Small.{0} Right := show Small.{0} (ULift.{1} (Fin 2)) from inferInstance
  let : IsSmall.{0} (cofibrations Right) := ⟨inferInstance⟩
  let : IsSmall.{0} (trivialCofibrations Right) := ⟨inferInstance⟩
  have hCombLeft := isCombinatorialModelCategory_of_small (C := Underlying (Fin 2))
  have hCombRight := IsCombinatorialModelCategory.of_rlp (cofibrations_rlp Right)
    (trivialCofibrations_rlp Right)
  obtain ⟨e, he, _⟩ := exists_nerve_equivalence_of_modelStructures (C := Arrow₂) (I := many)
    fewModel manyModel (fun _ _ _ _ ↦ trivial) rfl
  let B : SimplicialModelCat.{0, 0} := ⟨OriginalRight, manyModel⟩
  let i := SimplicialModelCat.liftObjectsBifibrantNerveIso.{0, 0, 1} B
  let j := simplifyNerveLift right.bifibrantNerve
  have hf : categoricalEquivalences ((liftLeft.map e ≫ i.hom) ≫ j.inv) :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map he)
        (categoricalEquivalences.of_isIso _)) (categoricalEquivalences.of_isIso _)
  let criterion := exists_liftedCategoricalEquivalence_iff_exists_originalQuillenSpan
    fewModel rightSimplicial hCombLeft hCombRight
  obtain ⟨K, P, hP, ⟨qL⟩, ⟨qR⟩⟩ := criterion.1 ⟨_, hf⟩
  let chainCriterion := exists_liftedCategoricalEquivalence_iff_isJoinedTo_in_larger_universe.{0, 0, 1, 2}
    fewModel rightSimplicial hCombLeft hCombRight
  have chain := chainCriterion.1 (criterion.2 ⟨K, P, hP, ⟨qL⟩, ⟨qR⟩⟩)
  obtain ⟨f, hf⟩ := chainCriterion.2 chain
  let b : BifibrantCategory Arrow₂ := ⟨⊥_ (Underlying (Fin 2)), inferInstance, ⟨trivial⟩⟩
  let x : (liftLeft.obj left.bifibrantNerve) _⦋0⦌ := ULift.up ((simplicialNerveVertexEquiv _).symm b)
  refine ⟨K, P, hP, ⟨qL⟩, ⟨qR⟩, f, hf, x, eq_zero _, ?_⟩
  let z := simplicialNerveVertexEquiv _ (f.app (Opposite.op ⦋0⦌) x).down
  exact eq_one ⟨z.val.down, (isCofibrant_iff OriginalRight z.val).1 z.property.1,
    (isFibrant_iff OriginalRight z.val).1 z.property.2⟩

end IndependentOriginalEndpoints
