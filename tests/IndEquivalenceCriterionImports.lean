module

import HigherToposTheory.Chapter5.IndEquivalenceCriterion

/-!
Import regression test for HTT Propositions 5.3.5.10 and 5.3.5.11
(`IndEquivalenceCriterion`).
-/

open CategoryTheory HigherToposTheory HigherToposTheory.IndCanonicalRepresentative
  HigherToposTheory.IndEquivalenceCriterion Opposite SSet
open scoped Simplicial

universe u v

/-- Multi-step narrow-import derivation 1: combining `categoricalEquivalences_iff_of_kappaContinuous`
with `exists_kappaContinuous_extension` and `areHomotopic_of_printedIndYoneda_comp`, any
`κ`-continuous categorical equivalence `F : Ind_κ(C) ⟶ D` is homotopic to the extension
produced by Proposition 5.3.5.10 and its restriction along `printedIndYoneda C hκ` factors
through `kappaCompactObjects D κ`. -/
example (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hEq : categoricalEquivalences F) :
    (∃ F' : (indObjects C κ : SSet.{u + 1}) ⟶ D,
      IsSmallKappaContinuous.{u + 1, v, u} F' κ ∧ AreHomotopic F' F) ∧
      (∃ f₀ : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
          (kappaCompactObjects.{u + 1, v, u} D κ : SSet.{u + 1}),
        f₀ ≫ (kappaCompactObjects.{u + 1, v, u} D κ).ι = printedIndYoneda C hκ ≫ F) := by
  obtain ⟨F', hF'Cont, hF'Hom⟩ :=
    exists_kappaContinuous_extension C hκ hD (printedIndYoneda C hκ ≫ F)
  have hHom := areHomotopic_of_printedIndYoneda_comp C hκ hD hF'Cont hF hF'Hom
  have hFac := ((categoricalEquivalences_iff_factors_kappaCompactObjects_of_kappaContinuous
    C hκ hD hF).1 hEq).2.1
  exact ⟨⟨F', hF'Cont, hHom⟩, hFac⟩

/-- Multi-step narrow-import derivation 2: from full faithfulness, factorization through
`kappaCompactObjects D κ`, and generation under `smallKappaFilteredShapes κ`, deduce both
full faithfulness of `F` (via part (1)) and categorical equivalence of `F` (via part (2)). -/
example (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hff : SimplicialMap.IsFullyFaithful (printedIndYoneda C hκ ≫ F))
    (hfac : ∃ f₀ : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
        (kappaCompactObjects.{u + 1, v, u} D κ : SSet.{u + 1}),
      f₀ ≫ (kappaCompactObjects.{u + 1, v, u} D κ).ι = printedIndYoneda C hκ ≫ F)
    (hgen : IsGeneratedUnderColimits (smallKappaFilteredShapes.{u, v, u + 1} κ)
      (printedIndYoneda C hκ ≫ F)) :
    SimplicialMap.IsFullyFaithful F ∧ categoricalEquivalences F := by
  have hcomp : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} κ
      ((printedIndYoneda C hκ ≫ F).app (op ⦋0⦌) (ULift.up c)) :=
    fun c ↦ (exists_factor_kappaCompactObjects_iff (printedIndYoneda C hκ ≫ F)).1 hfac (ULift.up c)
  exact ⟨isFullyFaithful_of_kappaContinuous C hκ hF hff hcomp,
    (categoricalEquivalences_iff_factors_kappaCompactObjects_of_kappaContinuous
      C hκ hD hF).2 ⟨hff, hfac, hgen⟩⟩

def exportedDeclarations : List Lean.Name := [
  ``HigherToposTheory.IndEquivalenceCriterion.isKappaCompactObject_iff_corepresentedPreservesColimits,
  ``HigherToposTheory.IndEquivalenceCriterion.exists_factor_kappaCompactObjects_iff,
  ``HigherToposTheory.IndEquivalenceCriterion.isKappaCompactObject_map_categoricalEquivalence,
  ``HigherToposTheory.IndEquivalenceCriterion.isGeneratedUnderColimits_printedIndYoneda,
  ``HigherToposTheory.IndEquivalenceCriterion.categoricalEquivalences_printedIndYonedaRestriction,
  ``HigherToposTheory.IndEquivalenceCriterion.exists_kappaContinuous_extension,
  ``HigherToposTheory.IndEquivalenceCriterion.areHomotopic_of_printedIndYoneda_comp,
  ``HigherToposTheory.IndEquivalenceCriterion.extensionSpace_printedIndYoneda_contractibleKan,
  ``HigherToposTheory.IndEquivalenceCriterion.isFullyFaithful_of_kappaContinuous,
  ``HigherToposTheory.IndEquivalenceCriterion.categoricalEquivalences_iff_of_kappaContinuous,
  ``HigherToposTheory.IndEquivalenceCriterion.categoricalEquivalences_iff_factors_kappaCompactObjects_of_kappaContinuous]
