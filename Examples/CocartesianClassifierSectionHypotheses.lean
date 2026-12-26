module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.CocartesianClassifierSectionHypotheses
import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors
import LeanFormalizations.Quasicategories.InitialObjects

/-!
# Examples for HTT Remark 5.4.7.12 (`CocartesianClassifierSectionHypotheses`)

Concrete moving positive, moving negative, and non-replete refutation witnesses for
`HigherToposTheory.Chapter5.CocartesianClassifierSectionHypotheses`:

1. **Moving positive witness over `N(Fin 2)`**:
   For the non-constant diagram `movingGoodDiagram : Fin 2 ⥤ SSet.{0}` sending `0 ↦ Δ[0]`,
   `1 ↦ Δ[1]`, and the unique non-identity arrow `0 ≤ 1` to `stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]`
   (picking the initial vertex `0` of `Δ[1]`, which preserves empty colimits), the coCartesian
   fibration `relativeNerveProjection movingGoodDiagram` is classified by
   `strictQuasicategoryDiagramNerve movingGoodDiagram _` (`RelativeNerve`), which factors through
   `(colimitSubcategory emptyShape).subcomplex`. Applying
   `ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_of_factorsThrough` and
   `ClassifiesCocartesianFibration.colimitSubcategory_locallyCocartesianSections_of_factorsThrough`
   yields `SatisfiesSectionLimitHypotheses` and proves that its section category
   `edgeCocartesianSections (relativeNerveProjection movingGoodDiagram) ∅` admits empty colimits.
2. **Moving negative control over `N(Fin 2)` (same fibers, fails hypothesis `(iii)`)**:
   For `movingBadDiagram : Fin 2 ⥤ SSet.{0}` with the exact same fibers `Δ[0]` and `Δ[1]` (both in
   `colimitSubcategory emptyShape`) but sending `0 ≤ 1` to `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]`
   (picking the non-initial vertex `1` of `Δ[1]`), its classifying functor does NOT factor through
   `(colimitSubcategory emptyShape).subcomplex`, and by
   `ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_iff_factorsThrough` its relative
   nerve projection fails `SatisfiesSectionLimitHypotheses`.
3. **Concrete `u = 0` non-replete refutation witness**:
   On `doubleExponentialSpec.{0}`, `counterexamplePointProjection.{0} : eightPoints.{0} ⟶ Δ[0]` is
   classified by `counterexampleClassifier.{0}` (under both corrected and literal printed HTT
   Definition 3.3.2.2) which factors through `doubleExponentialSubcategory.{0}`, yet both its
   section-space fiber `vertexSections` and strict fiber `fiber` over `0 ∈ Δ[0]` fail
   `DoubleExponentialObj`, witnessing `not_printedCocartesianClassifierSectionHypothesesStatement.{0}`.
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.LocallyCocartesianSectionsNonRepleteCounterexample
open HigherToposTheory.CocartesianClassifierNonRepleteCounterexample
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

namespace CocartesianClassifierSectionHypothesesExamples

noncomputable section

private abbrev emptyShape : ObjectProperty SSet.{0} :=
  indexedShapes (fun _ : PUnit.{1} ↦ (⊥_ SSet.{0}))

private abbrev emptyColimSubcat : CatInfinitySubcategory.{0} :=
  colimitSubcategory emptyShape

private abbrev pt0 : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev arr0 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev arr1 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem point_isInitial (x : (Δ[0] : SSet.{0}) _⦋0⦌) : IsInitial (Δ[0] : SSet.{0}) x :=
  isInitial_iff_boundary.2 fun _ f _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ f⟩

private theorem arrow_zero_isInitial : IsInitial (Δ[1] : SSet.{0}) arr0 :=
  (SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero

private theorem arrow_one_not_isInitial : ¬ IsInitial (Δ[1] : SSet.{0}) arr1 := fun h ↦
  not_isHInitial_stdSimplex_one (SimplicialMap.IsHInitial.of_isInitial h)

private theorem admitsEmptyColimits_iff (X : SSet.{0}) :
    AdmitsColimitsIndexedBy emptyShape X ↔ ∃ c : X _⦋0⦌, IsInitial X c := by
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{0})) (Δ[0] : SSet.{0})
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := h (K := (⊥_ SSet.{0})) ⟨PUnit.unit, rfl⟩ (initial.to X)
    let c : X _⦋0⦌ := SSet.yonedaEquiv (e.hom ≫ q)
    have hconst : e.hom ≫ q = SSet.const c := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
    have hq_eq : q = e.inv ≫ SSet.const c := by
      rw [← hconst]
      exact (Iso.inv_hom_id_assoc e q).symm
    rw [hq_eq] at hq
    exact ⟨c, (isInitial_iff_isColimitDiagram_empty c).2 hq⟩
  · rintro ⟨c, hc⟩ K ⟨_, rfl⟩ p
    exact ⟨e.inv ≫ SSet.const c, initial.hom_ext _ _, (isInitial_iff_isColimitDiagram_empty c).1 hc⟩

private theorem preservesEmptyColimits_const_iff {X : SSet.{0}} (c : X _⦋0⦌) :
    PreservesColimitsIndexedBy emptyShape (SSet.const c : (Δ[0] : SSet.{0}) ⟶ X) ↔
      IsInitial X c := by
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{0})) (Δ[0] : SSet.{0})
  constructor
  · intro h
    have hq0 : IsColimitDiagram (e.inv ≫ (SSet.const pt0 : (Δ[0] : SSet.{0}) ⟶ Δ[0])) :=
      (isInitial_iff_isColimitDiagram_empty pt0).1 (point_isInitial pt0)
    have hqc := h (K := (⊥_ SSet.{0})) ⟨PUnit.unit, rfl⟩ _ hq0
    have hEq : (e.inv ≫ (SSet.const pt0 : (Δ[0] : SSet.{0}) ⟶ Δ[0])) ≫ SSet.const c =
        e.inv ≫ SSet.const c := by
      rw [Category.assoc, SSet.comp_const]
    rw [hEq] at hqc
    exact (isInitial_iff_isColimitDiagram_empty c).2 hqc
  · intro hc K hK q _
    rcases hK with ⟨_, rfl⟩
    have hEq : q ≫ SSet.const c = e.inv ≫ SSet.const c := by
      have h1 : q ≫ SSet.const c = SSet.const c := SSet.comp_const _ _
      have h2 : e.inv ≫ SSet.const c = SSet.const c := SSet.comp_const _ _
      exact h1.trans h2.symm
    exact (congrArg IsColimitDiagram hEq).mpr ((isInitial_iff_isColimitDiagram_empty c).1 hc)

private theorem point_mem_emptyColim : emptyColimSubcat.obj (Δ[0] : SSet.{0}) :=
  (admitsEmptyColimits_iff Δ[0]).2 ⟨pt0, point_isInitial pt0⟩

private theorem arrow_mem_emptyColim : emptyColimSubcat.obj (Δ[1] : SSet.{0}) :=
  (admitsEmptyColimits_iff Δ[1]).2 ⟨arr0, arrow_zero_isInitial⟩

private theorem delta_one_eq_const_arr0 :
    (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) = SSet.const arr0 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  decide

private theorem delta_zero_eq_const_arr1 :
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) = SSet.const arr1 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  decide

/-- A functor `F : Fin 2 ⥤ SSet.{0}` sending `0 ↦ Δ[0]`, `1 ↦ Δ[1]`, and `0 ≤ 1` to `g`. -/
private def intervalDiagram (g : (Δ[0] : SSet.{0}) ⟶ Δ[1]) : Fin 2 ⥤ SSet.{0} where
  obj
    | ⟨0, _⟩ => (Δ[0] : SSet.{0})
    | ⟨1, _⟩ => (Δ[1] : SSet.{0})
  map {a b} f :=
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => 𝟙 (Δ[0] : SSet.{0})
    | ⟨0, _⟩, ⟨1, _⟩ => g
    | ⟨1, _⟩, ⟨0, _⟩ => absurd (leOfHom f) (by simp)
    | ⟨1, _⟩, ⟨1, _⟩ => 𝟙 (Δ[1] : SSet.{0})
  map_id a := by
    fin_cases a <;> rfl
  map_comp {a b c} f₁ f₂ := by
    have h₁ := leOfHom f₁
    have h₂ := leOfHom f₂
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem intervalDiagram_quasicategory (g : (Δ[0] : SSet.{0}) ⟶ Δ[1]) (i : Fin 2) :
    ((intervalDiagram g).obj i).Quasicategory := by
  fin_cases i
  · exact quasicategory_stdSimplex 0
  · exact quasicategory_stdSimplex 1

private theorem strictQuasicategoryDiagramNerve_edge_eq {C : Type 0} [SmallCategory C]
    (F : C ⥤ SSet.{0}) (hF : ∀ a, (F.obj a).Quasicategory) {a b : C} (f : a ⟶ b) :
    SSet.yonedaEquiv.symm
        (show (SSet.uliftFunctor.{1, 0}).obj (nerve C) _⦋1⦌ from ULift.up (ComposableArrows.mk₁ f)) ≫
        RelativeNerve.strictQuasicategoryDiagramNerve F hF =
      catInfinityEdgeOf (C := ⟨F.obj a, hF a⟩) (D := ⟨F.obj b, hF b⟩) (F.map f) := by
  have h := RelativeNerve.strictQuasicategoryDiagramNerve_edge F hF f
  have h' := congrArg (fun k ↦ ((catInfinity.edgeEquiv ⟨F.obj a, hF a⟩ ⟨F.obj b, hF b⟩).symm k).val) h
  rw [Equiv.symm_apply_apply] at h'
  exact h'

private theorem factorsThrough_strictQuasicategoryDiagramNerve_iff {C : Type 0} [SmallCategory C]
    (D : CatInfinitySubcategory.{0}) (F : C ⥤ SSet.{0}) (hF : ∀ a, (F.obj a).Quasicategory) :
    FactorsThroughSubcategory (RelativeNerve.strictQuasicategoryDiagramNerve F hF) D.subcomplex ↔
      (∀ a : C, D.obj (F.obj a)) ∧ ∀ {a b : C} (f : a ⟶ b), D.hom (F.map f) := by
  rw [D.factorsThrough_subcomplex_iff_edge]
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun {a b} f ↦ ?_⟩
    · have hmem := h (SSet.yonedaEquiv.symm
        (show (SSet.uliftFunctor.{1, 0}).obj (nerve C) _⦋1⦌ from ULift.up (ComposableArrows.mk₁ (𝟙 a))))
      rw [strictQuasicategoryDiagramNerve_edge_eq F hF (𝟙 a),
        D.mem_subcomplex_catInfinityEdgeOf_iff] at hmem
      exact hmem.1
    · have hmem := h (SSet.yonedaEquiv.symm
        (show (SSet.uliftFunctor.{1, 0}).obj (nerve C) _⦋1⦌ from ULift.up (ComposableArrows.mk₁ f)))
      rw [strictQuasicategoryDiagramNerve_edge_eq F hF f,
        D.mem_subcomplex_catInfinityEdgeOf_iff] at hmem
      exact hmem.2.2
  · rintro ⟨hobj, hmor⟩ e
    let u : ULift.{1, 0} (ComposableArrows C 1) := SSet.yonedaEquiv e
    let σ : ComposableArrows C 1 := u.down
    have hσ : σ = ComposableArrows.mk₁ (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) :=
      ComposableArrows.ext₁ rfl rfl (by simp)
    have he : e = SSet.yonedaEquiv.symm
        (show (SSet.uliftFunctor.{1, 0}).obj (nerve C) _⦋1⦌ from
          ULift.up (ComposableArrows.mk₁ (σ.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))))) := by
      rw [← hσ]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv e).symm
    rw [he, strictQuasicategoryDiagramNerve_edge_eq F hF,
      D.mem_subcomplex_catInfinityEdgeOf_iff]
    exact ⟨hobj _, hobj _, hmor _⟩

private abbrev movingGoodDiagram : Fin 2 ⥤ SSet.{0} :=
  intervalDiagram (stdSimplex.δ (1 : Fin 2))

private abbrev movingBadDiagram : Fin 2 ⥤ SSet.{0} :=
  intervalDiagram (stdSimplex.δ (0 : Fin 2))

/-! ### 1. Moving positive witness over `N(Fin 2)` -/

/-- Positive moving witness: `relativeNerveProjection movingGoodDiagram` is a non-constant
coCartesian fibration over `N(Fin 2)` whose genuine classifying functor factors through
`emptyColimSubcat.subcomplex`; it satisfies `SatisfiesSectionLimitHypotheses` and its section
category `edgeCocartesianSections _ ∅` admits empty colimits. -/
example :
    FactorsThroughSubcategory
      (RelativeNerve.strictQuasicategoryDiagramNerve movingGoodDiagram
        (intervalDiagram_quasicategory _))
      emptyColimSubcat.subcomplex ∧
    SatisfiesSectionLimitHypotheses emptyColimSubcat
      (relativeNerveProjection movingGoodDiagram) ∧
    AdmitsColimitsIndexedBy emptyShape
      (edgeCocartesianSections (relativeNerveProjection movingGoodDiagram) ∅ :
        SSet.{0}) := by
  have hQ := intervalDiagram_quasicategory (stdSimplex.δ (1 : Fin 2))
  have hclass := RelativeNerve.classifiesCocartesianFibration_relativeNerveProjection
    movingGoodDiagram hQ
  have hfac : FactorsThroughSubcategory
      (RelativeNerve.strictQuasicategoryDiagramNerve movingGoodDiagram hQ)
      emptyColimSubcat.subcomplex := by
    rw [factorsThrough_strictQuasicategoryDiagramNerve_iff]
    refine ⟨fun a ↦ ?_, fun {a b} f ↦ ?_⟩
    · fin_cases a
      · exact point_mem_emptyColim
      · exact arrow_mem_emptyColim
    · let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
      let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
      fin_cases a <;> fin_cases b
      · exact emptyColimSubcat.hom_id (Δ[0] : SSet.{0}) point_mem_emptyColim
      · change PreservesColimitsIndexedBy emptyShape (stdSimplex.δ (1 : Fin 2))
        rw [delta_one_eq_const_arr0, preservesEmptyColimits_const_iff]
        exact arrow_zero_isInitial
      · exact absurd (leOfHom f) (by decide)
      · exact emptyColimSubcat.hom_id (Δ[1] : SSet.{0}) arrow_mem_emptyColim
  have hsat := hclass.satisfiesSectionLimitHypotheses_of_factorsThrough emptyColimSubcat hfac
  have hsmall : ∀ n : SimplexCategoryᵒᵖ, Small.{0} ((nerve (Fin 2)).obj n) := fun _ ↦ inferInstance
  have hsec := hclass.colimitSubcategory_locallyCocartesianSections_of_factorsThrough
    emptyShape hsmall hfac ∅
  exact ⟨hfac, hsat, hsec.2.1⟩

/-! ### 2. Moving negative control over `N(Fin 2)` (same fibers, fails edge preservation) -/

/-- Negative moving control: `relativeNerveProjection movingBadDiagram` has the exact same fibers
(`Δ[0]` and `Δ[1]`, both in `emptyColimSubcat`), yet its transition map `0 ↦ 1` does not preserve
initial objects, so its classifying functor does NOT factor through `emptyColimSubcat.subcomplex`
and `relativeNerveProjection movingBadDiagram` fails `SatisfiesSectionLimitHypotheses`. -/
example :
    ¬ FactorsThroughSubcategory
      (RelativeNerve.strictQuasicategoryDiagramNerve movingBadDiagram
        (intervalDiagram_quasicategory _))
      emptyColimSubcat.subcomplex ∧
    ¬ SatisfiesSectionLimitHypotheses emptyColimSubcat
      (relativeNerveProjection movingBadDiagram) := by
  have hQ := intervalDiagram_quasicategory (stdSimplex.δ (0 : Fin 2))
  have hclass := RelativeNerve.classifiesCocartesianFibration_relativeNerveProjection
    movingBadDiagram hQ
  have hnot_fac : ¬ FactorsThroughSubcategory
      (RelativeNerve.strictQuasicategoryDiagramNerve movingBadDiagram hQ)
      emptyColimSubcat.subcomplex := by
    rw [factorsThrough_strictQuasicategoryDiagramNerve_iff]
    rintro ⟨-, hmor⟩
    have h01 := hmor (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    change PreservesColimitsIndexedBy emptyShape (stdSimplex.δ (0 : Fin 2)) at h01
    rw [delta_zero_eq_const_arr1, preservesEmptyColimits_const_iff] at h01
    exact arrow_one_not_isInitial h01
  exact ⟨hnot_fac, fun hsat ↦
    hnot_fac ((hclass.satisfiesSectionLimitHypotheses_iff_factorsThrough emptyColimSubcat).1 hsat)⟩

/-! ### 3. Concrete `u = 0` witness of the non-replete refutation -/

/-- Concrete `u = 0` refutation witness: `counterexamplePointProjection.{0}` is classified by
`counterexampleClassifier.{0}` (in both the corrected and literal printed Definition 3.3.2.2
senses) factoring through `doubleExponentialSubcategory.{0}`, yet its fiber over `0 ∈ Δ[0]` fails
`DoubleExponentialObj`, refuting `PrintedCocartesianClassifierSectionHypothesesStatement.{0}`. -/
example :
    FactorsThroughSubcategory counterexampleClassifier.{0} doubleExponentialSubcategory.{0} ∧
    ClassifiesCocartesianFibration counterexamplePointProjection.{0} counterexampleClassifier.{0} ∧
    ClassifiesCartesianFibration (S := (Δ[0] : SSet.{1}).op)
      (opFunctor.map counterexamplePointProjection.{0})
      (opFunctor.map counterexampleClassifier.{0} ≫ catInfinity.oppositeIso.hom) ∧
    ¬ DoubleExponentialObj
      (vertexSections counterexamplePointProjection.{0} (stdSimplex.obj₀Equiv.symm 0)) ∧
    ¬ DoubleExponentialObj
      (fiber counterexamplePointProjection.{0} (stdSimplex.obj₀Equiv.symm 0)) ∧
    ¬ PrintedCocartesianClassifierSectionHypothesesStatement.{0} :=
  ⟨factorsThrough_counterexampleClassifier.{0},
   classifiesCocartesianFibration_counterexamplePointProjection.{0},
   classifiesCartesianFibration_op_counterexamplePointProjection.{0},
   not_doubleExponentialObj_vertexSections.{0},
   not_doubleExponentialObj_fiber.{0},
   not_printedCocartesianClassifierSectionHypothesesStatement.{0}⟩

end

end CocartesianClassifierSectionHypothesesExamples
