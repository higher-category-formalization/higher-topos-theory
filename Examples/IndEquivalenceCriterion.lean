module

import HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal

/-!
# Witnesses for HTT Propositions 5.3.5.10 and 5.3.5.11 (`IndEquivalenceCriterion`)

1. **Positive witness 1 (identity on `Ind_ω(Δ[1])`)**:
   `𝟙 (indObjects Δ[1] ℵ₀)` is `ℵ₀`-continuous and a categorical equivalence; applying
   `categoricalEquivalences_iff_of_kappaContinuous` verifies full faithfulness,
   `ℵ₀`-compactness of representables, and filtered colimit generation.
2. **Positive witness 2 (non-isomorphic thickened equivalence)**:
   `altSection : Ind_ω(Δ[1]) ⟶ Ind_ω(Δ[1]) ⊗ coherentIso` is `ℵ₀`-continuous, a
   categorical equivalence, and not an isomorphism (`¬ IsIso altSection`). Its composite
   with `printedIndYoneda Δ[1] hκ₀` is fully faithful, factors through
   `kappaCompactObjects`, and generates the thickened target; moreover,
   `exists_kappaContinuous_extension` and `areHomotopic_of_printedIndYoneda_comp` recover
   `altSection` uniquely up to homotopy.
3. **Sharpness negative control (full faithfulness without generation, 5.3.5.11 (1) vs (2))**:
   The inclusion `(indObjects Δ[1] ℵ₀).ι : Ind_ω(Δ[1]) ⟶ printedPresheaves Δ[1]` is
   `ℵ₀`-continuous, its restriction along `printedIndYoneda Δ[1] hκ₀` is the fully faithful
   Yoneda embedding landing in `ℵ₀`-compact presheaves, and hence `(indObjects Δ[1] ℵ₀).ι`
   is fully faithful by `isFullyFaithful_of_kappaContinuous` (5.3.5.11 (1)). However, it is
   not a categorical equivalence because the empty presheaf is not an Ind-object, so
   condition (iii) (generation under `ℵ₀`-filtered colimits) fails.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.IndCanonicalRepresentative
  HigherToposTheory.IndEquivalenceCriterion
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.IndEquivalenceCriterion

noncomputable section

private abbrev κ₀ : Cardinal.{0} := Cardinal.aleph0.{0}
private lemma hκ₀ : κ₀.IsRegular := Cardinal.isRegular_aleph0

private abbrev arrow₀ : SSet.{0} := Δ[1]
private abbrev Lift₀₁ := SSet.uliftFunctor.{1, 0}

private lemma arrow₀_quasicategory : arrow₀.Quasicategory :=
  (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0, 0} hκ₀).quasicategory

attribute [local instance] arrow₀_quasicategory

private abbrev indArrow : SSet.{1} := (indObjects arrow₀ κ₀ : SSet.{1})
private abbrev indArrowYoneda : Lift₀₁.obj arrow₀ ⟶ indArrow :=
  printedIndYoneda arrow₀ hκ₀

/-! ### 1. Positive witness: identity equivalence on `Ind_ω(Δ[1])` -/

theorem id_indArrow_satisfies_criterion :
    SimplicialMap.IsFullyFaithful (indArrowYoneda ≫ 𝟙 indArrow) ∧
      (∀ c : arrow₀ _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} κ₀
          ((indArrowYoneda ≫ 𝟙 indArrow).app (op ⦋0⦌) (ULift.up c))) ∧
      IsGeneratedUnderColimits (smallKappaFilteredShapes.{0, 0, 1} κ₀)
        (indArrowYoneda ≫ 𝟙 indArrow) := by
  have hInd := hasSmallKappaFilteredColimits_indObjects arrow₀ hκ₀
  have hCont : IsSmallKappaContinuous.{1, 0, 0} (𝟙 indArrow) κ₀ :=
    (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff hInd (𝟙 indArrow)).1
      (PreservesColimitsIndexedBy.id _ _)
  exact (categoricalEquivalences_iff_of_kappaContinuous arrow₀ hκ₀ hInd hCont).1
    (categoricalEquivalences.of_isIso _)

/-! ### 2. Positive witness: non-isomorphic categorical equivalence to thickened `Ind_ω(Δ[1])` -/

private abbrev altIndArrow : SSet.{1} := indArrow ⊗ SSet.coherentIso.{1}

private abbrev altSection : indArrow ⟶ altIndArrow :=
  lift (𝟙 indArrow) (SSet.const SSet.coherentIso.x₀)

private lemma altIndArrow_quasicategory : altIndArrow.Quasicategory := by
  let : SSet.coherentIso.{1}.Quasicategory := inferInstance
  exact quasicategory_of_innerFibration (snd indArrow SSet.coherentIso.{1})

theorem altSection_categoricalEquivalence_criterion :
    let : altIndArrow.Quasicategory := altIndArrow_quasicategory
    ¬ IsIso altSection ∧
      SimplicialMap.IsFullyFaithful (indArrowYoneda ≫ altSection) ∧
      (∃ f₀ : Lift₀₁.obj arrow₀ ⟶
          (kappaCompactObjects.{1, 0, 0} altIndArrow κ₀ : SSet.{1}),
        f₀ ≫ (kappaCompactObjects.{1, 0, 0} altIndArrow κ₀).ι = indArrowYoneda ≫ altSection) ∧
      IsGeneratedUnderColimits (smallKappaFilteredShapes.{0, 0, 1} κ₀)
        (indArrowYoneda ≫ altSection) := by
  let : altIndArrow.Quasicategory := altIndArrow_quasicategory
  have hInd := hasSmallKappaFilteredColimits_indObjects arrow₀ hκ₀
  have hEq : categoricalEquivalences altSection :=
    SSet.coherentIso.categoricalEquivalence_cylinder_endpoint indArrow SSet.coherentIso.x₀
  have hAlt : HasSmallKappaFilteredColimits.{1, 0, 0} altIndArrow κ₀ :=
    (admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ₀).1
      (((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ₀).2
        hInd).of_categoricalEquivalences hEq)
  have hCont : IsSmallKappaContinuous.{1, 0, 0} altSection κ₀ :=
    (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff hInd altSection).1
      (PreservesColimitsIndexedBy.of_categoricalEquivalences _ hEq)
  have hNotIso : ¬ IsIso altSection := by
    intro hIso
    have hsurj := (ConcreteCategory.bijective_of_isIso (altSection.app (op ⦋0⦌))).2
    let y : indArrow _⦋0⦌ := indArrowYoneda.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))
    obtain ⟨x, hx⟩ := hsurj (y, SSet.coherentIso.x₁)
    exact coherentIso_x₀_ne_x₁ (congrArg Prod.snd hx)
  exact ⟨hNotIso,
    (categoricalEquivalences_iff_factors_kappaCompactObjects_of_kappaContinuous
      arrow₀ hκ₀ hAlt hCont).1 hEq⟩

theorem altSection_recovered_by_universal_property :
    let : altIndArrow.Quasicategory := altIndArrow_quasicategory
    ∃ F : indArrow ⟶ altIndArrow,
      IsSmallKappaContinuous.{1, 0, 0} F κ₀ ∧ AreHomotopic F altSection := by
  let : altIndArrow.Quasicategory := altIndArrow_quasicategory
  have hInd := hasSmallKappaFilteredColimits_indObjects arrow₀ hκ₀
  have hEq : categoricalEquivalences altSection :=
    SSet.coherentIso.categoricalEquivalence_cylinder_endpoint indArrow SSet.coherentIso.x₀
  have hAlt : HasSmallKappaFilteredColimits.{1, 0, 0} altIndArrow κ₀ :=
    (admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ₀).1
      (((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ₀).2
        hInd).of_categoricalEquivalences hEq)
  have hCont : IsSmallKappaContinuous.{1, 0, 0} altSection κ₀ :=
    (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff hInd altSection).1
      (PreservesColimitsIndexedBy.of_categoricalEquivalences _ hEq)
  obtain ⟨F, hFCont, hFHom⟩ :=
    exists_kappaContinuous_extension arrow₀ hκ₀ hAlt (indArrowYoneda ≫ altSection)
  exact ⟨F, hFCont, areHomotopic_of_printedIndYoneda_comp arrow₀ hκ₀ hAlt hFCont hCont hFHom⟩

/-! ### 3. Sharpness negative control: `Ind_ω(N(Fin 2)) ↪ P(N(Fin 2))` satisfies (i)-(ii), fails (iii) -/

private abbrev fin2Nerve : SSet.{0} := nerve (Fin 2)
private abbrev κ₁ : Cardinal.{1} := Cardinal.aleph0.{1}
private lemma hκ₁ : κ₁.IsRegular := Cardinal.isRegular_aleph0

private def emptyDiscretePresheaf : (printedPresheaves fin2Nerve) _⦋0⦌ :=
  discretePresheaf ((Functor.const (Fin 2)ᵒᵖ).obj PEmpty.{1})

private lemma not_isIndObject_emptyDiscretePresheaf :
    ¬ IsIndObject fin2Nerve κ₁ emptyDiscretePresheaf := by
  intro hInd
  have h := (isIndObject_discretePresheaf_iff ((Functor.const (Fin 2)ᵒᵖ).obj PEmpty.{1})).1 hInd
  obtain ⟨⟨p⟩⟩ := h
  obtain ⟨j⟩ := IsFiltered.nonempty (C := p.I)
  exact ((p.ι.app j).app (op (p.F.obj j)) (𝟙 (p.F.obj j))).elim

/-- The inclusion `(indObjects (nerve (Fin 2)) ℵ₀).ι : Ind_ω(N(Fin 2)) ⟶ P(N(Fin 2))` is
`ℵ₀`-continuous, satisfies conditions (i) and (ii) of HTT Proposition 5.3.5.11 (so is fully
faithful by part (1)), yet is not a categorical equivalence and fails condition (iii)
(generation under `ℵ₀`-filtered colimits). -/
theorem indInclusion_sharpness_control :
    IsSmallKappaContinuous.{1, 1, 0} (indObjects fin2Nerve κ₁).ι κ₁ ∧
      SimplicialMap.IsFullyFaithful (indObjects fin2Nerve κ₁).ι ∧
      ¬ categoricalEquivalences (indObjects fin2Nerve κ₁).ι ∧
      ¬ IsGeneratedUnderColimits (smallKappaFilteredShapes.{0, 1, 1} κ₁)
          (printedIndYoneda fin2Nerve hκ₁ ≫ (indObjects fin2Nerve κ₁).ι) := by
  let : (printedPresheaves fin2Nerve).Quasicategory := functorSimplicialSet_quasicategory _ spaces
  have hInd := hasSmallKappaFilteredColimits_indObjects fin2Nerve hκ₁
  have hP₀ : HasSmallKappaFilteredColimits.{1, 0, 0} (printedPresheaves fin2Nerve) κ₀ :=
    PresheafPresentabilityUniversal.hasSmallKappaFilteredColimits_printedPresheaves fin2Nerve hκ₀
  have hP : HasSmallKappaFilteredColimits.{1, 1, 0} (printedPresheaves fin2Nerve) κ₁ :=
    ⟨hP₀.quasicategory, hκ₁, fun {K} _ hK p ↦ by
      have hK' : IsKappaFiltered K κ₀ := by
        have h := isKappaFiltered_lift_iff.{1, 0, 1} K Cardinal.aleph0
        rw [Cardinal.lift_aleph0] at h
        exact h.1 hK
      exact hP₀.exists_colimit hK' p⟩
  have hCont : IsSmallKappaContinuous.{1, 1, 0} (indObjects fin2Nerve κ₁).ι κ₁ :=
    ⟨hInd, inferInstance, fun hK c hc ↦ isColimitDiagram_indObjects_inclusion hK c hc⟩
  have hff_j : SimplicialMap.IsFullyFaithful
      (printedIndYoneda fin2Nerve hκ₁ ≫ (indObjects fin2Nerve κ₁).ι) := by
    rw [printedIndYoneda_ι]
    exact printedYonedaEmbedding_isFullyFaithful fin2Nerve
  have hcomp_j : ∀ c : fin2Nerve _⦋0⦌,
      IsKappaCompactObject.{1, 1, 0} κ₁
        ((printedIndYoneda fin2Nerve hκ₁ ≫ (indObjects fin2Nerve κ₁).ι).app (op ⦋0⦌)
          (ULift.up c)) := by
    intro c
    rw [printedIndYoneda_ι]
    exact (isCompactObject_iff_isKappaCompactObject _).1
      ((isCompactObject_iff_isKappaCompactObject _).2
        (PresheafPresentabilityUniversal.isKappaCompactObject_printedYonedaVertex
          fin2Nerve hκ₀ c))
  have hff : SimplicialMap.IsFullyFaithful (indObjects fin2Nerve κ₁).ι :=
    isFullyFaithful_of_kappaContinuous fin2Nerve hκ₁ hCont hff_j hcomp_j
  have hNotEq : ¬ categoricalEquivalences (indObjects fin2Nerve κ₁).ι := by
    intro hEq
    have hEss := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      (indObjects fin2Nerve κ₁).ι).1 hEq).1
    obtain ⟨x, ⟨e⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk emptyDiscretePresheaf)
    have hIndX : IsIndObject fin2Nerve κ₁ (HomotopyCategory.objEquiv x).val :=
      (mem_indObjects_obj_zero fin2Nerve κ₁ _).1 (HomotopyCategory.objEquiv x).property
    have hIndEmpty : IsIndObject fin2Nerve κ₁ emptyDiscretePresheaf :=
      (isIndObject_iff_of_iso e).1 hIndX
    exact not_isIndObject_emptyDiscretePresheaf hIndEmpty
  have hNotGen : ¬ IsGeneratedUnderColimits (smallKappaFilteredShapes.{0, 1, 1} κ₁)
      (printedIndYoneda fin2Nerve hκ₁ ≫ (indObjects fin2Nerve κ₁).ι) := by
    intro hGen
    exact hNotEq ((categoricalEquivalences_iff_of_kappaContinuous fin2Nerve hκ₁ hP hCont).2
      ⟨hff_j, hcomp_j, hGen⟩)
  exact ⟨hCont, hff, hNotEq, hNotGen⟩

end

end HigherToposTheory.Examples.IndEquivalenceCriterion
