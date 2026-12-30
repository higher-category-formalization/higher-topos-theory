module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSimplicial
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerRealization
import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories

/-!
# Localization of the presheaf presentation for HTT A.3.6.15

Specialize the realization criterion to the cofibrant replacement used by
`DuggerSimplicial` and apply the localization theorem on printed p. 903.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty SSet

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

variable {C : Type u} [SmallCategory C] {M : Type v} [Category.{u} M]
  (F : C × SimplexCategory ⥤ M)

variable [HasColimits.{u} M] [ModelCategory M]

section Projective

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory
attribute [local instance] projectiveLocallyPresentable smallBoundary
theorem projectiveLeftProper (C : Type u) [SmallCategory C] :
    IsLeftProper (Cᵒᵖ ⥤ SSet.{u}) := by
  apply isLeftProper_diagramModel _ (projectiveKanQuillenModelCategory_weakEquivalences _)
  · rw [projectiveKanQuillenModelCategory_cofibrations]
    exact projectiveCofibrations_le_injectiveCofibrations
  · apply isLeftProper_of_all_cofibrant
    intro X
    rw [isCofibrant_iff, cofibration_iff]
    change Mono (initial.to X)
    infer_instance

/-- The density test is equivalent to the exact derived counit condition
used by `exists_simplicialLocalizedQuillenEquivalence`. -/
theorem homotopicallySurjective_iff (q : IsQuillenAdjunction (adjunction F)) :
    HomotopicallySurjective (projectiveBoundary_rlp C) (adjunction F) ↔ HomotopyDense F := by
  let hI := projectiveBoundary_rlp C
  exact (homotopyDense_iff_derivedCounit F q
    (fun Y ↦ (cofReplacement hI).obj ((singular F).obj Y))
    (fun Y ↦ (cofProjection hI).app ((singular F).obj Y))
    (fun _ ↦ cofReplacement_cofibrant hI _)
    (fun _ ↦ (mem_trivialFibrations_iff _).2 (cofProjection_trivial hI _))).symm

/-- Localization of the presheaf presentation. The original target need not
be enriched or proper. The tensor, cotensor and their compatibility are for
the *unlocalized* projective model. -/
theorem exists_localizedPresentation [IsLocallyPresentable.{u} M]
    [EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u})]
    {D J : MorphismProperty M} [IsSmall.{u} D] [IsSmall.{u} J]
    (hD : D.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    (T : SimplicialTensorCotensor (C := Cᵒᵖ ⥤ SSet.{u})) (hT : T.IsModelCompatible)
    (hi : ∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
      cofibrations M ((fiberRealization F c).map i))
    (hj : ∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.J i →
      trivialCofibrations M ((fiberRealization F c).map i))
    (hd : HomotopyDense F) :
    let N := Cᵒᵖ ⥤ SSet.{u}
    let W := presentationEquivalences (projectiveBoundary_rlp C) (realization F)
    ∃ m : ModelCategory N, letI := m
      IsLeftProper N ∧ T.IsModelCompatible ∧
      cofibrations N = projectiveCofibrations Cᵒᵖ SSet.{u} ∧ weakEquivalences N = W ∧
      (projectiveGenerators Cᵒᵖ modelCategoryQuillen.I.{u}).rlp = trivialFibrations N ∧
      (∃ R : MorphismProperty N, IsSmall.{u} R ∧ R.rlp = fibrations N) ∧
      ∃ q : IsQuillenAdjunction (adjunction F), q.WeakEquivalenceCriterion := by
  let q := isQuillenAdjunction F hi hj
  obtain ⟨m, hp, ht, hc, hw, h⟩ := exists_simplicialLocalizedQuillenEquivalence q
    (projectiveBoundary_rlp C) hD hJ T hT (projectiveLeftProper C)
    ((homotopicallySurjective_iff F q).2 hd)
  exact ⟨m, hp, ht, hc.trans (projectiveKanQuillenModelCategory_cofibrations _), hw, h⟩

end Projective

end

end HigherToposTheory.WeakExponentialLimit.Dugger
