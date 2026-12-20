module

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.SmallCartesianTotal

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory (snd)
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial

universe u v

private abbrev I : SSet.{u} := Δ[1]

/-- Projection from a square to its second factor has an interval as the
actual strict fiber at either vertex. The construction gives a small model
of the original square for any uncountable regular cardinal. -/
example {κ : Cardinal.{v}} (hReg : κ.IsRegular) (hκ : Cardinal.aleph0 < κ) :
    ∃ (Q : SSet.{u}) (g : Q ⟶ I ⊗ I),
      Q.Quasicategory ∧ IsKappaSmall Q κ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  have hI : IsKappaSmall (I : SSet.{u}) κ := hasCardinalLT_of_finite _ κ hκ.le
  have hId : IsBifibration (𝟙 ((I : SSet.{u}) ⊗ I)) := by
    refine ⟨(isCartesianFibration_of_isIso _).innerFibration, ?_, ?_⟩
    all_goals
      intro n a f sq _
      exact CommSq.HasLift.mk' ⟨f, by simpa only [Category.comp_id] using sq.w.symm, Category.comp_id _⟩
  have hp : IsCartesianFibration (snd (I : SSet.{u}) I) :=
    by simpa only [Category.id_comp] using hId.isCartesianFibration_snd
  refine exists_smallCategoricalModel_of_cartesianFibration hp hReg hκ
    ⟨I, 𝟙 I, inferInstance, hI, .of_categoricalEquivalences _
      (SSet.categoricalEquivalences.of_isIso _)⟩ ?_
  intro s
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
  let e := productFiberIso (I : SSet.{u}) i
  exact ⟨I, e.hom, inferInstance, hI, .of_categoricalEquivalences _
    (SSet.categoricalEquivalences.of_isIso _)⟩
