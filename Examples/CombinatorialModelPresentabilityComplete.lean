module

import HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete
import HigherToposTheory.Chapter5.PresentablePosets

/-!
# Examples for unconditional `(2) ⇒ (1)` and sharp `(1) ⇒ (2)` reduction of HTT Proposition A.3.7.6

Concrete positive, moving, and negative/contrapositive witnesses exercising
`HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete`:

1. **Positive witness — unconditional `(2) ⇒ (1)` for `KanModelSSet.{0}` and `spaces.{0}`**:
   applies `isIndAccessible_and_admitsSmallColimits_bifibrantNerve_of_combinatorialSimplicial`
   and `isPresentableQuasicategory_of_combinatorialSimplicialModel` directly to `KanModelSSet.{0}`
   and `kanBifibrantNerveIsoSpaces.{0}`.
2. **Moving positive witness — non-discrete ordinary category `Fin 2` (walking arrow)**:
   applies `exists_categoricalEquivalence_projectivePresheafNerve_printedPresheaves (Fin 2)` and
   `isPresentableQuasicategory_projectivePresheafBifibrantNerve (Fin 2)` to the projective
   Kan–Quillen model category `(Fin 2)ᵒᵖ ⥤ SSet.{0}`.
3. **Moving positive witness — nontrivial Bousfield localization presentability**:
   localizes `U KanModelSSet.{0}` at the single boundary inclusion `∂Δ[1] ⟶ Δ[1]` (a nontrivial
   localization inverting the 2-point boundary into a contractible interval) and applies
   `isPresentableQuasicategory_bousfieldLocalization_bifibrantNerve` directly to prove that the
   localized bifibrant nerve is presentable.
4. **Positive witness — simplicial Dugger equivalence and sharp `(1) ⇒ (2)` reduction**:
   applies `exists_simplicialDuggerEquivalence_of_combinatorialSimplicial` to `KanModelSSet.{0}`,
   `exists_smallEdgeSet_presheafLocalization_of_isPresentable` to `spaces.{0}`, and
   `exists_combinatorialSimplicialModel_of_presentable_ordinaryPresheafLocalization (Fin 2)` to
   `printedPresheaves (CategoryTheory.nerve (Fin 2))`.
5. **Negative / contrapositive control — `nerve (ULift.{1} ℕ)` has NO combinatorial simplicial model**:
   proves via `isPresentableQuasicategory_nerve_ulift_iff_isLUB` that `CategoryTheory.nerve (ULift.{1} ℕ)`
   is not presentable (since `Set.univ : Set ℕ` has no upper bound), and hence by contrapositive
   of `isPresentableQuasicategory_of_combinatorialSimplicialModel`, there is no categorical
   equivalence `CategoryTheory.nerve (ULift.{1} ℕ) ⟶ nerve (BifibrantCategory A)` for ANY
   combinatorial simplicial model category `A : Type 1`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MorphismProperty Opposite SSet
open HigherToposTheory.CombinatorialModelPresentability
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace CombinatorialModelPresentabilityCompleteExamples

/-! ### 1. Positive witness: unconditional `(2) ⇒ (1)` for `KanModelSSet.{0}` and `spaces.{0}` -/

theorem kanBifibrantNerve_literalPresentable :
    letI : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
    letI : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
    letI : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
    IsIndAccessible.{0}
      (SplitUniverseQuillen.ObjectPresentation.nerve
        (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0})) ∧
    PresheafAmbient.AdmitsSmallColimits.{0, 1}
      (SplitUniverseQuillen.ObjectPresentation.nerve
        (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0})) := by
  let : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
  let : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
  let : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
  obtain ⟨hComb, -, hTM⟩ := kanQuillenForgetModel_properties.{0}
  exact isIndAccessible_and_admitsSmallColimits_bifibrantNerve_of_combinatorialSimplicial
    KanModelSSet.{0} hComb ⟨_, hTM⟩

theorem spaces_literalPresentable_from_model :
    IsIndAccessible.{0} spaces.{0} ∧ PresheafAmbient.AdmitsSmallColimits.{0, 1} spaces.{0} := by
  let : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
  let : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
  let : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
  obtain ⟨hComb, -, hTM⟩ := kanQuillenForgetModel_properties.{0}
  exact isPresentableQuasicategory_of_combinatorialSimplicialModel KanModelSSet.{0} hComb ⟨_, hTM⟩
    (SSet.categoricalEquivalences.of_isIso kanBifibrantNerveIsoSpaces.{0}.inv)

/-! ### 2. Moving positive witness: walking arrow `Fin 2` projective presheaves -/

theorem walkingArrow_projectivePresheaf_equiv_and_presentable :
    letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory (Fin 2)ᵒᵖ
    letI := @transportModelToForgetEnrichment.{0, 1} ((Fin 2)ᵒᵖ ⥤ SSet.{0}) _
      (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory (Fin 2)ᵒᵖ)
      (projectiveKanQuillenModelCategory (Fin 2)ᵒᵖ)
    (∃ f : SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory ((Fin 2)ᵒᵖ ⥤ SSet.{0})) ⟶
        printedPresheaves (CategoryTheory.nerve (Fin 2)),
      SSet.categoricalEquivalences f) ∧
    IsPresentableQuasicategory.{0, 1}
      (SplitUniverseQuillen.ObjectPresentation.nerve
        (SplitUniverseQuillen.BifibrantCategory ((Fin 2)ᵒᵖ ⥤ SSet.{0}))) :=
  ⟨exists_categoricalEquivalence_projectivePresheafNerve_printedPresheaves (Fin 2),
   isPresentableQuasicategory_projectivePresheafBifibrantNerve (Fin 2)⟩

/-! ### 3. Moving positive witness: nontrivial Bousfield localization at `∂Δ[1] ⟶ Δ[1]` is presentable -/

theorem nontrivialBousfieldLocalization_presentable :
    letI : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
    letI : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
    letI : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
    ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} KanModelSSet.{0}),
      IsCombinatorialModelCategory.{0}
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      IsSimplicialModelCategory.{0}
        (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel KanModelSSet.{0} loc.model)) ∧
      IsPresentableQuasicategory.{0, 1}
        (SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory
            (ModelStructureChange.WithModel KanModelSSet.{0} loc.model))) := by
  let : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
  let : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
  let : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
  obtain ⟨hComb, hLP, hTM⟩ := kanQuillenForgetModel_properties.{0}
  let T := transportTensorCotensorToForgetEnrichment.{0, 1} KanModelSSet.{0}
    simplicialSetTensorCotensor.{0}
  let i : ForgetEnrichment.of SSet.{0} ((∂Δ[1] : SSet.{0}) : KanModelSSet.{0}) ⟶
      ForgetEnrichment.of SSet.{0} ((Δ[1] : SSet.{0}) : KanModelSSet.{0}) :=
    (forgetEnrichmentEquiv.{0, 1} KanModelSSet.{0}).inverse.map (boundary.{0} 1).ι
  let S : MorphismProperty (ForgetEnrichment SSet.{0} KanModelSSet.{0}) :=
    MorphismProperty.ofHoms (fun _ : PUnit.{1} ↦ i)
  have : IsSmall.{0} S := isSmall_ofHoms _
  obtain ⟨loc, hCombM, hSimpM, -, -, -, -, -⟩ :=
    exists_smallBousfieldModelLocalization T hTM hComb hLP S
  have hPresKan : IsPresentableQuasicategory.{0, 1}
      (SplitUniverseQuillen.ObjectPresentation.nerve
        (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0})) :=
    isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial KanModelSSet.{0}
      hComb ⟨T, hTM⟩
  exact ⟨loc, hCombM, hSimpM,
    isPresentableQuasicategory_bousfieldLocalization_bifibrantNerve KanModelSSet.{0}
      hLP ⟨T, hTM⟩ hPresKan loc hCombM hSimpM⟩

/-! ### 4. Positive witnesses: Dugger equivalence and sharp `(1) ⇒ (2)` reduction -/

theorem spaces_duggerEquivalence_and_smallEdgeReduction :
    (letI : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
     letI : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
     letI : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
     ∃ (C : Type 0) (sC : SmallCategory C),
       letI := sC
       letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
       letI := @transportModelToForgetEnrichment.{0, 1} (Cᵒᵖ ⥤ SSet.{0}) _
         (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ)
         (projectiveKanQuillenModelCategory Cᵒᵖ)
       ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} (Cᵒᵖ ⥤ SSet.{0})),
         IsCombinatorialModelCategory.{0}
           (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel (Cᵒᵖ ⥤ SSet.{0}) loc.model)) ∧
         IsSimplicialModelCategory.{0}
           (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel (Cᵒᵖ ⥤ SSet.{0}) loc.model)) ∧
         IsLeftProper
           (ForgetEnrichment SSet.{0} (ModelStructureChange.WithModel (Cᵒᵖ ⥤ SSet.{0}) loc.model)) ∧
         ∃ f : (SSet.uliftFunctor.{1, 1}).obj
             (SplitUniverseQuillen.ObjectPresentation.nerve
               (SplitUniverseQuillen.BifibrantCategory
                 (ModelStructureChange.WithModel (Cᵒᵖ ⥤ SSet.{0}) loc.model))) ⟶
             (SSet.uliftFunctor.{1, 1}).obj
               (SplitUniverseQuillen.ObjectPresentation.nerve
                 (SplitUniverseQuillen.BifibrantCategory KanModelSSet.{0})),
           SSet.categoricalEquivalences f) ∧
    (∃ (A : SSet.{0}) (_ : A.Quasicategory)
       (S₀ : Set ((Δ[1] : SSet.{1}) ⟶ printedPresheaves A)) (_ : Small.{0} S₀)
       (e : spaces.{0} ⟶ (localObjectsSubcategory S₀ : SSet.{1})),
       SSet.categoricalEquivalences e) := by
  constructor
  · let : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
    let : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
    let : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
    obtain ⟨hComb, -, hTM⟩ := kanQuillenForgetModel_properties.{0}
    exact exists_simplicialDuggerEquivalence_of_combinatorialSimplicial KanModelSSet.{0}
      hComb ⟨_, hTM⟩
  · exact exists_smallEdgeSet_presheafLocalization_of_isPresentable
      spaces_literalPresentable_from_model

theorem walkingArrow_presheaf_combinatorialModel_from_presentable :
    letI := WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory (Fin 2)ᵒᵖ
    letI := @transportModelToForgetEnrichment.{0, 1} ((Fin 2)ᵒᵖ ⥤ SSet.{0}) _
      (WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory (Fin 2)ᵒᵖ)
      (projectiveKanQuillenModelCategory (Fin 2)ᵒᵖ)
    ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} ((Fin 2)ᵒᵖ ⥤ SSet.{0})),
      IsCombinatorialModelCategory.{0}
        (ForgetEnrichment SSet.{0}
          (ModelStructureChange.WithModel ((Fin 2)ᵒᵖ ⥤ SSet.{0}) loc.model)) ∧
      IsSimplicialModelCategory.{0}
        (ForgetEnrichment SSet.{0}
          (ModelStructureChange.WithModel ((Fin 2)ᵒᵖ ⥤ SSet.{0}) loc.model)) ∧
      IsLeftProper
        (ForgetEnrichment SSet.{0}
          (ModelStructureChange.WithModel ((Fin 2)ᵒᵖ ⥤ SSet.{0}) loc.model)) ∧
      ∃ f : printedPresheaves (CategoryTheory.nerve (Fin 2)) ⟶
          SplitUniverseQuillen.ObjectPresentation.nerve
            (SplitUniverseQuillen.BifibrantCategory
              (ModelStructureChange.WithModel ((Fin 2)ᵒᵖ ⥤ SSet.{0}) loc.model)),
        SSet.categoricalEquivalences f := by
  have : (printedPresheaves (CategoryTheory.nerve (Fin 2))).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hPres : IsIndAccessible.{0} (printedPresheaves (CategoryTheory.nerve (Fin 2))) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1} (printedPresheaves (CategoryTheory.nerve (Fin 2))) :=
    isPresentableQuasicategory_iff_isIndAccessible.1
      (isPresentableQuasicategory_printedPresheaves (CategoryTheory.nerve (Fin 2)))
  have hAdj : IsQuasicategoryLeftAdjoint
      (𝟙 (printedPresheaves (CategoryTheory.nerve (Fin 2))))
      (𝟙 (printedPresheaves (CategoryTheory.nerve (Fin 2)))) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Category.id_comp]; exact .refl _) (by rw [Category.id_comp]; exact .refl _)
  have hFF : SimplicialMap.IsFullyFaithful
      (𝟙 (printedPresheaves (CategoryTheory.nerve (Fin 2)))) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 _))).1
  exact exists_combinatorialSimplicialModel_of_presentable_ordinaryPresheafLocalization
    (Fin 2) hPres hAdj hFF

/-! ### 5. Negative / contrapositive control: `nerve (ULift.{1} ℕ)` admits NO combinatorial simplicial model -/

theorem not_presentable_nerve_ulift_nat :
    ¬ (IsIndAccessible.{0} (CategoryTheory.nerve (ULift.{1} ℕ)) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1} (CategoryTheory.nerve (ULift.{1} ℕ))) := by
  intro h
  have hP : IsPresentableQuasicategory.{0, 1} (CategoryTheory.nerve (ULift.{1} ℕ)) :=
    isPresentableQuasicategory_iff_isIndAccessible.2 h
  obtain ⟨a, ha⟩ := (isPresentableQuasicategory_nerve_ulift_iff_isLUB.{0} (A := ℕ)).1 hP Set.univ
  have hle : a + 1 ≤ a := ha.1 (Set.mem_univ (a + 1))
  omega

/-- By the contrapositive of unconditional `(2) ⇒ (1)` (`isPresentableQuasicategory_of_combinatorialSimplicialModel`),
no combinatorial simplicial model category `A : Type 1` can have bifibrant nerve categorically
equivalent to `nerve (ULift.{1} ℕ)`. -/
theorem no_combinatorialSimplicialModel_for_nerve_ulift_nat
    (A : Type 1) [EnrichedCategory SSet.{0} A] [ModelCategory (ForgetEnrichment SSet.{0} A)]
    (hComb : IsCombinatorialModelCategory.{0} (ForgetEnrichment SSet.{0} A))
    (hSimp : IsSimplicialModelCategory.{0} (ForgetEnrichment SSet.{0} A))
    (e : CategoryTheory.nerve (ULift.{1} ℕ) ⟶
      SplitUniverseQuillen.ObjectPresentation.nerve (SplitUniverseQuillen.BifibrantCategory A)) :
    ¬ SSet.categoricalEquivalences e :=
  fun he ↦ not_presentable_nerve_ulift_nat
    (isPresentableQuasicategory_of_combinatorialSimplicialModel A hComb hSimp he)

end CombinatorialModelPresentabilityCompleteExamples
