module

import HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence
import HigherToposTheory.Chapter5.AdjointPreservationConverse
import LeanFormalizations.Quasicategories.ExInfinityFibrant

/-!
# Examples for unconditional HTT Proposition A.3.7.6

Concrete positive, moving (non-ordinary quasicategory), satisfiability, symbolic-universe, and
negative controls exercising
`HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence`:

1. **Satisfiability & strict projective presheaf model on a non-ordinary quasicategory**:
   instantiates `strictPresheafModel_isCombinatorial_leftProper_simplicial`,
   `strictPresheafBifibrantNerveIso`, and
   `exists_categoricalEquivalence_strictPresheafBifibrantNerve_printedPresheaves` on
   `K := exInfinity.obj (∂Δ[3] : SSet.{u})` (a small Kan complex modeling the 2-sphere `S²`, not
   equivalent to the nerve of any 1-category).
2. **Moving positive witness — unconditional `(1) ⇒ (2)` and `(1) ⇔ (2)` on `printedPresheaves K`
   at symbolic universe `u`**:
   applies `exists_leftProperCombinatorialSimplicialModel_of_isPresentable` and
   `isPresentable_iff_exists_combinatorialSimplicialModel` to `printedPresheaves (exInfinity.obj ∂Δ[3])`
   for arbitrary universe `u` (verifying both non-ordinary base handling and symbolic universe
   polymorphism).
3. **Moving positive witness — nontrivial Bousfield localization**:
   localizes `U KanModelSSet.{0}` at the boundary inclusion `∂Δ[1] ⟶ Δ[1]` (inverting a
   non-equivalence) and applies `isPresentable_iff_exists_combinatorialSimplicialModel` in both
   directions to the resulting localized bifibrant nerve.
4. **Negative controls (showing neither half of presentability can be dropped)**:
   - `CategoryTheory.nerve (ULift.{1} (ULift.{0} ℕ))` is locally small and accessible yet lacks
     small colimits (`not_isPresentableQuasicategory_nerve_nat`), so by
     `isPresentableQuasicategory_iff_exists_combinatorialSimplicialModel` it is NOT equivalent to
     `N(A°)` for any combinatorial simplicial model category `A : Type 1`.
   - `CategoryTheory.nerve (Ordinal.{0})` is locally small and admits all small colimits yet is
     not accessible (`not_isPresentableQuasicategory_nerve_ordinal`), so it likewise admits NO
     combinatorial simplicial model presentation `N(A°)`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.CombinatorialModelPresentability
open HigherToposTheory.PresheafModels
open scoped Simplicial SSet.modelCategoryQuillen SimplicialSelfEnrichment

noncomputable section

universe u

namespace PresentableCombinatorialModelEquivalenceExamples

/-- The small Kan complex `Ex∞(∂Δ[3])` modeling the 2-sphere `S²`, a non-ordinary small
quasicategory at arbitrary universe `u`. -/
abbrev sphere2Kan : SSet.{u} := exInfinity.obj (∂Δ[3] : SSet.{u})

/-! ### 1. Satisfiability: strict projective model on `C[Ex∞(∂Δ[3])]` -/

theorem sphere2_strictPresheafModel_combinatorial_leftProper_simplicial :
    let B := coherentRealization.obj sphere2Kan.{u}
    letI := kanQuillenModelCategory.{u}
    letI := (strictPresheafModel B).model
    IsCombinatorialModelCategory.{u}
        (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) ∧
      IsLeftProper
        (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) ∧
      IsSimplicialModelCategory.{u}
        (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) :=
  strictPresheafModel_isCombinatorial_leftProper_simplicial (coherentRealization.obj sphere2Kan.{u})

theorem sphere2_strictPresheafBifibrantNerve_iso_and_equiv_printedPresheaves :
    let B := coherentRealization.obj sphere2Kan.{u}
    letI := kanQuillenModelCategory.{u}
    letI := (strictPresheafModel B).model
    letI := transportModelToForgetEnrichment.{u, u + 1}
      (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})
    Nonempty (SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory
            (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})) ≅
        StrictSimplicialDiagrams.enrichedNerve
          (StrictSimplicialDiagrams.bifibrantDiagrams (NativeCoherentOpposite.O B)
            (⊤ : ObjectProperty SSet.{u})).FullSubcategory) ∧
    ∃ p : SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory
            (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})) ⟶
        printedPresheaves sphere2Kan.{u},
      SSet.categoricalEquivalences p :=
  ⟨⟨strictPresheafBifibrantNerveIso (coherentRealization.obj sphere2Kan.{u})⟩,
    exists_categoricalEquivalence_strictPresheafBifibrantNerve_printedPresheaves sphere2Kan.{u}⟩

/-! ### 2. Moving positive witness at symbolic universe `u`: `printedPresheaves (Ex∞(∂Δ[3]))` -/

theorem sphere2Presheaves_has_leftProperCombinatorialSimplicialModel :
    ∃ (A : Type (u + 1)) (_ : EnrichedCategory SSet.{u} A)
      (_ : ModelCategory (ForgetEnrichment SSet.{u} A)),
      IsCombinatorialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
      IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
      IsLeftProper (ForgetEnrichment SSet.{u} A) ∧
      ∃ e : printedPresheaves sphere2Kan.{u} ⟶
          SplitUniverseQuillen.ObjectPresentation.nerve
            (SplitUniverseQuillen.BifibrantCategory A),
        SSet.categoricalEquivalences e := by
  let : (printedPresheaves sphere2Kan.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact exists_leftProperCombinatorialSimplicialModel_of_isPresentable
    (isPresentableQuasicategory_iff_isIndAccessible.1
      (isPresentableQuasicategory_printedPresheaves sphere2Kan.{u}))

theorem sphere2Presheaves_iff_roundTrip :
    letI : (printedPresheaves sphere2Kan.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    IsIndAccessible.{u} (printedPresheaves sphere2Kan.{u}) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (printedPresheaves sphere2Kan.{u}) := by
  let : (printedPresheaves sphere2Kan.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hMod := isPresentable_iff_exists_combinatorialSimplicialModel.1
    (isPresentableQuasicategory_iff_isIndAccessible.1
      (isPresentableQuasicategory_printedPresheaves sphere2Kan.{u}))
  exact isPresentable_iff_exists_combinatorialSimplicialModel.2 hMod

/-! ### 3. Moving positive witness: nontrivial Bousfield localization at `∂Δ[1] ⟶ Δ[1]` -/

theorem nontrivialBousfieldLocalization_iff_presentable :
    letI : Category.{0} KanModelSSet.{0} := kanModelSSetCategory.{0}
    letI : EnrichedOrdinaryCategory SSet.{0} KanModelSSet.{0} := kanModelSSetEnriched.{0}
    letI : ModelCategory (ForgetEnrichment SSet.{0} KanModelSSet.{0}) := kanQuillenForgetModel.{0}
    ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} KanModelSSet.{0}),
      IsIndAccessible.{0}
        (SplitUniverseQuillen.ObjectPresentation.nerve
          (SplitUniverseQuillen.BifibrantCategory
            (ModelStructureChange.WithModel KanModelSSet.{0} loc.model))) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1}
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
  let N := SplitUniverseQuillen.ObjectPresentation.nerve
    (SplitUniverseQuillen.BifibrantCategory
      (ModelStructureChange.WithModel KanModelSSet.{0} loc.model))
  have : N.Quasicategory := bifibrantNerve_quasicategory _ hSimpM
  refine ⟨loc, ?_⟩
  exact isPresentable_iff_exists_combinatorialSimplicialModel.2
    ⟨ModelStructureChange.WithModel KanModelSSet.{0} loc.model, inferInstance, inferInstance,
      hCombM, hSimpM, 𝟙 _, SSet.categoricalEquivalences.id_mem _⟩

/-! ### 4. Negative controls: neither accessibility nor small colimits can be dropped -/

/-- `nerve (ULift ℕ)` is accessible but lacks small colimits, hence has NO combinatorial
simplicial model category presentation. -/
theorem not_exists_combinatorialSimplicialModel_nerve_nat :
    ¬ ∃ (A : Type 1) (_ : EnrichedCategory SSet.{0} A)
        (_ : ModelCategory (ForgetEnrichment SSet.{0} A)),
        IsCombinatorialModelCategory.{0} (ForgetEnrichment SSet.{0} A) ∧
        IsSimplicialModelCategory.{0} (ForgetEnrichment SSet.{0} A) ∧
        ∃ e : CategoryTheory.nerve (ULift.{1} (ULift.{0} ℕ)) ⟶
            SplitUniverseQuillen.ObjectPresentation.nerve
              (SplitUniverseQuillen.BifibrantCategory A),
          SSet.categoricalEquivalences e := by
  intro h
  exact AdjointPreservationConverse.not_isPresentableQuasicategory_nerve_nat.{0}
    (isPresentableQuasicategory_iff_exists_combinatorialSimplicialModel.2 h)

/-- `nerve (Ordinal.{0})` admits all small colimits but fails accessibility, hence also has NO
combinatorial simplicial model category presentation. -/
theorem not_exists_combinatorialSimplicialModel_nerve_ordinal :
    ¬ ∃ (A : Type 1) (_ : EnrichedCategory SSet.{0} A)
        (_ : ModelCategory (ForgetEnrichment SSet.{0} A)),
        IsCombinatorialModelCategory.{0} (ForgetEnrichment SSet.{0} A) ∧
        IsSimplicialModelCategory.{0} (ForgetEnrichment SSet.{0} A) ∧
        ∃ e : CategoryTheory.nerve (Ordinal.{0}) ⟶
            SplitUniverseQuillen.ObjectPresentation.nerve
              (SplitUniverseQuillen.BifibrantCategory A),
          SSet.categoricalEquivalences e := by
  intro h
  exact AdjointPreservationConverse.not_isPresentableQuasicategory_nerve_ordinal.{0}
    (isPresentableQuasicategory_iff_exists_combinatorialSimplicialModel.2 h)

end PresentableCombinatorialModelEquivalenceExamples
