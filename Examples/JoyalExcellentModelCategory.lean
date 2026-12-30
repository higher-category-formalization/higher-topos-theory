module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.EnrichedModel.JoyalExcellentModelCategory

/-!
# Examples for HTT Example A.3.2.23 (Joyal model structure is excellent)

Concrete positive and negative/boundary witnesses for
`HigherToposTheory.JoyalExcellentModelCategory`:
1. Instantiating `isExcellentModelCategory_joyal` on concrete simplicial sets (`Δ[0]`,
   `Δ[1]`, `Λ[2, 1]`, `coherentIso`) and verifying monoidal compatibility (A4) on
   `Δ[1] ◁ coherentIso.sourceInclusion`.
2. Instantiating the strong monoidal left Quillen equivalence `flat : SSet ⥤ MarkedSSet`
   (`flatMonoidal`, `isQuillenAdjunction_flat`) on `Δ[1] ⊗ Δ[1]` and
   `coherentIso.sourceInclusion` into `MarkedCartesianExcellentModel.absoluteCartesianModelCategory`.
3. Applying `invertibilityHypothesis_joyal` to a cofibrant replacement of
   `walkingArrowToIsomorphism SSet.{0}` in `joyalEnrichedModel`.
4. Joyal vs. Kan fibrancy boundary: `Δ[1]` is Joyal-fibrant (`(Δ[1] : SSet.{0}).Quasicategory`),
   whereas `Λ[2, 1]` is not a quasicategory, so `walkingArrow (Λ[2, 1] : SSet.{0})` is not
   fibrant in `joyalEnrichedModel` (`quasicategory_hom_of_isFibrant_joyal`).
5. Necessity of the equivalence hypothesis in `InvertibilityHypothesis` for Joyal: the
   identity `𝟙 (walkingArrow (𝟙_ SSet.{0}))` is an enriched cofibration whose pushout
   along `walkingArrowToIsomorphism SSet.{0}` is `walkingArrowToIsomorphism SSet.{0}`,
   which is not a Joyal-enriched weak equivalence because `⊥_ SSet.{0} ⟶ 𝟙_ SSet.{0}` is
   not a categorical equivalence.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory HomotopicalAlgebra
  MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.MarkedSSet
  HigherToposTheory.MarkedCartesianExcellentModel
  HigherToposTheory.JoyalExcellentModelCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace JoyalExcellentExamples

attribute [local instance] enrichedCategory joyalModelCategory
  isMonoidal_weakEquivalences_joyal preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

/-- Positive witness 1: concrete objects are cofibrant in `joyalModelCategory` and
whiskering `coherentIso.sourceInclusion` by `Δ[1]` is a Joyal trivial cofibration. -/
example :
    IsExcellentModelCategory SSet.{0} ∧
    IsCofibrant (Δ[0] : SSet.{0}) ∧
    IsCofibrant (Δ[1] : SSet.{0}) ∧
    IsCofibrant (Λ[2, 1] : SSet.{0}) ∧
    trivialCofibrations SSet.{0} ((Δ[1] : SSet.{0}) ◁ coherentIso.sourceInclusion.{0}) := by
  have hExc := isExcellentModelCategory_joyal.{0}
  refine ⟨hExc, hExc.allCofibrant _, hExc.allCofibrant _, hExc.allCofibrant _, ?_⟩
  have hMono : Mono coherentIso.sourceInclusion.{0} := stdSimplex.isTerminalObj₀.mono_from _
  have hW : weakEquivalences SSet.{0} coherentIso.sourceInclusion.{0} := by
    rw [joyalModelCategory_classes.{0}.2.1]
    exact coherentIso.categoricalEquivalence_sourceInclusion
  have hMonoW : Mono ((Δ[1] : SSet.{0}) ◁ coherentIso.sourceInclusion.{0}) := by
    refine ⟨fun {Z} f g hfg ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) hfg
      simpa only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst] using h1
    · have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hfg
      simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd] at h2
      exact (cancel_mono coherentIso.sourceInclusion.{0}).1
        (by simpa only [Category.assoc] using h2)
  refine ⟨?_, ?_⟩
  · rw [joyalModelCategory_classes.{0}.1]
    exact hMonoW
  · exact isMonoidal_weakEquivalences_joyal.{0}.whiskerLeft (Δ[1] : SSet.{0}) _ hW

/-- Positive witness 2: `flat` is strong monoidal (`flatMonoidal`) with underlying tensor
comparison `𝟙 _` on `Δ[1] ⊗ Δ[1]`, and sends the Joyal trivial cofibration
`coherentIso.sourceInclusion : Δ[0] ⟶ J` to a trivial cofibration in
`MarkedCartesianExcellentModel.absoluteCartesianModelCategory`. -/
example :
    (letI := flatMonoidal.{0};
      (Functor.LaxMonoidal.μ flat.{0} (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})).hom =
        𝟙 ((Δ[1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}))) ∧
    (letI := absoluteCartesianModelCategory.{0};
      trivialCofibrations MarkedSSet.{0} (flat.map coherentIso.sourceInclusion.{0})) := by
  refine ⟨rfl, ?_⟩
  let _ := absoluteCartesianModelCategory.{0}
  have hMono : Mono coherentIso.sourceInclusion.{0} := stdSimplex.isTerminalObj₀.mono_from _
  have hTriv : trivialCofibrations SSet.{0} coherentIso.sourceInclusion.{0} := by
    refine ⟨?_, ?_⟩
    · rw [joyalModelCategory_classes.{0}.1]
      exact hMono
    · rw [joyalModelCategory_classes.{0}.2.1]
      exact coherentIso.categoricalEquivalence_sourceInclusion
  exact isQuillenAdjunction_flat.{0}.map_trivialCofibration _ hTriv

/-- Positive witness 3: in `joyalEnrichedModel`, any cofibrant replacement `i : [1] ⟶ E`
of `walkingArrowToIsomorphism SSet.{0}` classifies a Joyal-enriched equivalence and its
pushout along `walkingArrowToIsomorphism SSet.{0}` is a Joyal-enriched weak equivalence. -/
example :
    ∃ (E : EnrichedCat.{0, 1, 0} SSet.{0})
      (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (P : EnrichedCat.{0, 1, 0} SSet.{0})
      (h : walkingIsomorphism SSet.{0} ⟶ P)
      (j : E ⟶ P),
      enrichedCofibrations SSet.{0} i ∧
      IsEnrichedEquivalence (homotopyBase SSet.{0})
        (i.map WalkingArrow.Obj.source WalkingArrow.Obj.target) ∧
      IsPushout (walkingArrowToIsomorphism SSet.{0}) i h j ∧
      enrichedWeakEquivalences SSet.{0} j := by
  let _ := joyalEnrichedModel.{0}
  have hC : HomotopicalAlgebra.cofibrations (EnrichedCat.{0, 1, 0} SSet.{0}) =
      enrichedCofibrations SSet.{0} :=
    isExcellentModelCategory_joyal.{0}.enrichedModel_cofibrations
  have hW : weakEquivalences (EnrichedCat.{0, 1, 0} SSet.{0}) =
      enrichedWeakEquivalences SSet.{0} :=
    isExcellentModelCategory_joyal.{0}.enrichedModel_weakEquivalences
  let fac := MorphismProperty.factorizationData
    (HomotopicalAlgebra.cofibrations (EnrichedCat.{0, 1, 0} SSet.{0}))
    (trivialFibrations (EnrichedCat.{0, 1, 0} SSet.{0}))
    (walkingArrowToIsomorphism SSet.{0})
  have hiCof : enrichedCofibrations SSet.{0} fac.i := hC ▸ fac.hi
  have hpW : WeakEquivalence fac.p := (weakEquivalence_iff _).2 fac.hp.2
  have hiEq : IsEnrichedEquivalence (homotopyBase SSet.{0})
      (fac.i.map WalkingArrow.Obj.source WalkingArrow.Obj.target) := by
    rw [isEnrichedEquivalence_iff_localizedClassifiedEdge]
    have hComp : IsIso (localizedClassifiedEdge (fac.i ≫ fac.p)) :=
      fac.fac.symm ▸ isIso_localizedClassifiedEdge_walkingArrowToIsomorphism (V := SSet.{0})
    exact (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW fac.i fac.p).1 hComp
  exact ⟨fac.Z, fac.i, pushout (walkingArrowToIsomorphism SSet.{0}) fac.i,
    pushout.inl _ _, pushout.inr _ _, hiCof, hiEq, IsPushout.of_hasPushout _ _,
    invertibilityHypothesis_joyal.{0} fac.i hiCof hiEq _ _ (IsPushout.of_hasPushout _ _)⟩

/-- Positive/negative boundary witness 4: `Δ[1]` is Joyal-fibrant (unlike the Kan model
structure where `Δ[1]` is not a Kan complex), whereas `Λ[2, 1]` is not a quasicategory,
so `walkingArrow (Λ[2, 1] : SSet.{0})` is not fibrant in `joyalEnrichedModel`. -/
example :
    IsFibrant (Δ[1] : SSet.{0}) ∧
    (letI := joyalEnrichedModel.{0}; ¬ IsFibrant (walkingArrow (Λ[2, 1] : SSet.{0}))) := by
  refine ⟨?_, ?_⟩
  · rw [isFibrant_iff, fibration_iff, joyalModelCategory_classes.{0}.2.2]
    exact (SSet.quasicategory_iff_categoricalFibrations_terminal_from (Δ[1] : SSet.{0})).1
      (quasicategory_stdSimplex 1)
  · intro hFib
    exact not_quasicategory_horn_two_one
      (quasicategory_hom_of_isFibrant_joyal (walkingArrow (Λ[2, 1] : SSet.{0})) hFib
        WalkingArrow.Obj.source WalkingArrow.Obj.target)

private theorem initial_to_unit_not_categoricalEquivalence :
    ¬ categoricalEquivalences (initial.to (𝟙_ SSet.{0})) := by
  intro h
  have hEmpty : ∀ x : (⊥_ SSet.{0}) _⦋0⦌, False := fun x ↦
    ((initial.to ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).app (op ⦋0⦌) x).property.elim
  let _ : (⊥_ SSet.{0}).Quasicategory :=
    SSet.Quasicategory.mk fun {n i} σ h₀ _ ↦ by
      have h0i : (0 : Fin (n + 3)) ≠ i := ne_of_lt h₀
      let v : (Λ[n + 2, i] : SSet.{0}) _⦋0⦌ :=
        (horn.ι i 0 h0i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      exact (hEmpty (σ.app (op ⦋0⦌) v)).elim
  have hCat : SimplicialMap.IsCategoricalEquivalence (initial.to (𝟙_ SSet.{0})) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h
  obtain ⟨r, -⟩ := hCat.exists_retraction
  exact hEmpty (r.app (op ⦋0⦌) PUnit.unit)

/-- Negative/boundary witness 5: the equivalence hypothesis on `f` in
`InvertibilityHypothesis` is essential for `joyalModelCategory`. The identity on the
walking arrow is an enriched cofibration, yet its pushout along
`walkingArrowToIsomorphism SSet.{0}` is `walkingArrowToIsomorphism SSet.{0}`, which fails
to be a Joyal-enriched weak equivalence because `⊥_ SSet.{0} ⟶ 𝟙_ SSet.{0}` is not a
categorical equivalence. -/
example :
    ∃ (P : EnrichedCat.{0, 1, 0} SSet.{0})
      (h : walkingIsomorphism SSet.{0} ⟶ P)
      (j : walkingArrow (𝟙_ SSet.{0}) ⟶ P),
      enrichedCofibrations SSet.{0} (𝟙 (walkingArrow (𝟙_ SSet.{0}))) ∧
      IsPushout (walkingArrowToIsomorphism SSet.{0}) (𝟙 _) h j ∧
      ¬ enrichedWeakEquivalences SSet.{0} j := by
  refine ⟨walkingIsomorphism SSet.{0}, 𝟙 _, walkingArrowToIsomorphism SSet.{0},
    (enrichedCells SSet.{0}).rlp.llp.id_mem _,
    IsPushout.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩, ?_⟩
  intro hW
  have hMap : WeakEquivalence ((walkingArrowToIsomorphism SSet.{0}).map
      WalkingArrow.Obj.target WalkingArrow.Obj.source) :=
    hW.1 WalkingArrow.Obj.target WalkingArrow.Obj.source
  have hCat : categoricalEquivalences (initial.to (𝟙_ SSet.{0})) := by
    rw [← joyalModelCategory_classes.{0}.2.1, ← weakEquivalence_iff]
    exact hMap
  exact initial_to_unit_not_categoricalEquivalence hCat

end JoyalExcellentExamples
