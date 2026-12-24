module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.InitialObjects

/-!
# Examples for HTT Remarks 5.4.7.12 and 5.4.7.13

Concrete positive and negative/boundary witnesses for the criteria in
`HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria`:
1. `colimitSubcategory` for empty colimits (initial objects) satisfies Hypotheses `(b)`, `(c)`, and
   `(a)` (products), witnessed on `Δ[0]`, `Δ[1]`, `Fun(Δ[1], Δ[1])`, and `∏ᶜ (fun _ : Fin 2 ↦ Δ[1])`.
2. Both directions of Hypothesis `(c)` (`SatisfiesArrowMorphismCriterion`): the constant arrow
   `0 → 0` in `Fun(Δ[1], Δ[1])` preserves empty colimits at both vertices and therefore preserves
   empty colimits, while the nondegenerate arrow `0 → 1` preserves empty colimits at vertex `0`
   but fails at vertex `1`, witnessing both directions of the equivalence and showing that checking
   only one endpoint is insufficient.
3. Dual witnesses for `limitSubcategory` (terminal objects / empty limits).
4. Both directions and boundary failures for Remark 5.4.7.12: `snd Δ[1] Δ[1]` satisfies
   `SatisfiesSectionLimitHypotheses` and its classifying map factors through the subcategory;
   `snd (⊥_ SSet) Δ[0]` is a coCartesian fibration that fails hypothesis `(ii)` and whose
   classifying map does not factor through the subcategory; and `stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]`
   fails hypothesis `(i)` (not a locally coCartesian fibration).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

namespace ColimitPreservingSubcategoryCriteriaExamples

set_option backward.isDefEq.respectTransparency false

noncomputable section

private abbrev emptyShape : ObjectProperty SSet.{0} :=
  indexedShapes (fun _ : PUnit.{1} ↦ (⊥_ SSet.{0}))

private abbrev emptyColimSubcat : CatInfinitySubcategory.{0} :=
  colimitSubcategory emptyShape

private abbrev emptyLimSubcat : CatInfinitySubcategory.{0} :=
  limitSubcategory emptyShape

private abbrev pt0 : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev arr0 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev arr1 : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem arr0_ne_arr1 : arr0 ≠ arr1 := by
  intro h
  have h01 := congrArg stdSimplex.obj₀Equiv h
  simp only [arr0, arr1, Equiv.apply_symm_apply] at h01
  exact absurd h01 (by decide)

private theorem point_isInitial (x : (Δ[0] : SSet.{0}) _⦋0⦌) : IsInitial (Δ[0] : SSet.{0}) x :=
  isInitial_iff_boundary.2 fun _ f _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ f⟩

private theorem arrow_zero_isInitial : IsInitial (Δ[1] : SSet.{0}) arr0 :=
  (SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero

private theorem arrow_one_not_isInitial : ¬ IsInitial (Δ[1] : SSet.{0}) arr1 := fun h ↦
  not_isHInitial_stdSimplex_one (SimplicialMap.IsHInitial.of_isInitial h)

private theorem isInitial_initialObj_false (x : (⊥_ SSet.{0}) _⦋0⦌) : False := by
  have heq : (SSet.const arr0 : (⊥_ SSet.{0}) ⟶ Δ[1]) = SSet.const arr1 :=
    initial.hom_ext _ _
  have hval := congrArg (fun f : (⊥_ SSet.{0}) ⟶ Δ[1] ↦ f.app (op ⦋0⦌) x) heq
  exact arr0_ne_arr1 (by simpa [SSet.const_app] using hval)

private theorem empty_quasicategory : (⊥_ SSet.{0}).Quasicategory := by
  refine ⟨fun {n i} σ _ _ ↦ ?_⟩
  exfalso
  exact isInitial_initialObj_false
    (σ.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by simp⟩)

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
    rw [hEq]
    exact (isInitial_iff_isColimitDiagram_empty c).1 hc

private theorem point_mem_emptyColim : emptyColimSubcat.obj (Δ[0] : SSet.{0}) :=
  (admitsEmptyColimits_iff Δ[0]).2 ⟨pt0, point_isInitial pt0⟩

private theorem arrow_mem_emptyColim : emptyColimSubcat.obj (Δ[1] : SSet.{0}) :=
  (admitsEmptyColimits_iff Δ[1]).2 ⟨arr0, arrow_zero_isInitial⟩

private theorem empty_not_mem_emptyColim : ¬ emptyColimSubcat.obj (⊥_ SSet.{0}) := by
  intro h
  obtain ⟨c, _⟩ := (admitsEmptyColimits_iff _).1 h
  exact isInitial_initialObj_false c

/-! ### 1. Positive and negative witnesses for Remark 5.4.7.13 Hypotheses (b) and (c) -/

/-- Hypothesis `(b)`: `Fun(Δ[1], Δ[1])` admits empty colimits. -/
example : emptyColimSubcat.obj (functorSimplicialSet (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) := by
  let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
  exact colimitSubcategory_satisfiesArrowObjectCriterion emptyShape Δ[1] arrow_mem_emptyColim

/-- Both directions of Hypothesis `(c)` (`SatisfiesArrowMorphismCriterion`):
- `F_good` picks the constant arrow `0 → 0` in `Fun(Δ[1], Δ[1])`; both vertex evaluations preserve
  empty colimits, so `F_good` lies in `colimitSubcategory emptyShape`.
- `F_bad` picks the nondegenerate arrow `0 → 1` (`𝟙 Δ[1]`); vertex `0` preserves empty colimits
  while vertex `1` fails, so `F_bad` does NOT lie in `colimitSubcategory emptyShape`. -/
example :
    let F_good : (Δ[0] : SSet.{0}) ⟶ functorSimplicialSet (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}) :=
      SSet.const (functionSpaceVertexEquiv Δ[1] Δ[1] (SSet.const arr0))
    let F_bad : (Δ[0] : SSet.{0}) ⟶ functorSimplicialSet (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0}) :=
      SSet.const (functionSpaceVertexEquiv Δ[1] Δ[1] (𝟙 (Δ[1] : SSet.{0})))
    emptyColimSubcat.hom F_good ∧
      emptyColimSubcat.hom (F_bad ≫ evalAtVertex arr0 Δ[1]) ∧
      ¬ emptyColimSubcat.hom (F_bad ≫ evalAtVertex arr1 Δ[1]) ∧
      ¬ emptyColimSubcat.hom F_bad := by
  intro F_good F_bad
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
  have hcrit := colimitSubcategory_satisfiesArrowMorphismCriterion emptyShape
    Δ[0] Δ[1] point_mem_emptyColim arrow_mem_emptyColim
  have hgood_eval (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
      F_good ≫ evalAtVertex v Δ[1] = SSet.const arr0 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    exact (evalAtVertex_app_functionSpaceVertexEquiv (SSet.const arr0 : (Δ[1] : SSet.{0}) ⟶ Δ[1]) v)
  have hgood : emptyColimSubcat.hom F_good := by
    refine (hcrit F_good).2 fun v ↦ ?_
    rw [hgood_eval v]
    exact (preservesEmptyColimits_const_iff arr0).2 arrow_zero_isInitial
  have hbad0_eq : F_bad ≫ evalAtVertex arr0 Δ[1] = SSet.const arr0 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    exact evalAtVertex_app_functionSpaceVertexEquiv (𝟙 (Δ[1] : SSet.{0})) arr0
  have hbad1_eq : F_bad ≫ evalAtVertex arr1 Δ[1] = SSet.const arr1 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    exact evalAtVertex_app_functionSpaceVertexEquiv (𝟙 (Δ[1] : SSet.{0})) arr1
  have hbad0 : emptyColimSubcat.hom (F_bad ≫ evalAtVertex arr0 Δ[1]) := by
    rw [hbad0_eq]
    exact (preservesEmptyColimits_const_iff arr0).2 arrow_zero_isInitial
  have hbad1 : ¬ emptyColimSubcat.hom (F_bad ≫ evalAtVertex arr1 Δ[1]) := by
    rw [hbad1_eq]
    exact fun h ↦ arrow_one_not_isInitial ((preservesEmptyColimits_const_iff arr1).1 h)
  have hbad : ¬ emptyColimSubcat.hom F_bad := fun h ↦ hbad1 ((hcrit F_bad).1 h arr1)
  exact ⟨hgood, hbad0, hbad1, hbad⟩

/-! ### 2. Positive and negative witnesses for Remark 5.4.7.13 Hypothesis (a) (products) -/

/-- Small-product stability and detection for `colimitSubcategory emptyShape` on `Δ[1] × Δ[1]`. -/
example :
    let X : Fin 2 → SSet.{0} := fun _ ↦ (Δ[1] : SSet.{0})
    let f_good : (Δ[0] : SSet.{0}) ⟶ ∏ᶜ X := Pi.lift (fun _ ↦ SSet.const arr0)
    let f_bad : (Δ[0] : SSet.{0}) ⟶ ∏ᶜ X :=
      Pi.lift (Fin.cases (SSet.const arr0) (fun _ ↦ SSet.const arr1))
    emptyColimSubcat.obj (∏ᶜ X) ∧
      emptyColimSubcat.hom f_good ∧
      ¬ emptyColimSubcat.hom f_bad := by
  intro X f_good f_bad
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  obtain ⟨hobj, _, hdetect⟩ :=
    colimitSubcategory_satisfiesProductLimitCriterion emptyShape (Fin 2) X
      (fun _ ↦ quasicategory_stdSimplex 1) (fun _ ↦ arrow_mem_emptyColim)
  have hgood : emptyColimSubcat.hom f_good := by
    refine (hdetect Δ[0] point_mem_emptyColim f_good).2 fun i ↦ ?_
    simp only [f_good, limit.lift_π, Fan.mk_pt, Fan.mk_π_app]
    exact (preservesEmptyColimits_const_iff arr0).2 arrow_zero_isInitial
  have hbad : ¬ emptyColimSubcat.hom f_bad := by
    intro h
    have h1 := (hdetect Δ[0] point_mem_emptyColim f_bad).1 h 1
    simp only [f_bad, limit.lift_π, Fan.mk_pt, Fan.mk_π_app] at h1
    exact arrow_one_not_isInitial ((preservesEmptyColimits_const_iff arr1).1 h1)
  exact ⟨hobj, hgood, hbad⟩

/-! ### 3. Dual witness for `limitSubcategory` (Remark 5.4.7.13, limits) -/

private theorem isLimitDiagram_terminal {K : SSet.{0}}
    (q : simplicialLeftCone K ⟶ (Δ[0] : SSet.{0})) :
    IsLimitDiagram q := by
  intro n f _
  refine ⟨(simplicialOvercategoryHomEquiv _ _).symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ?_⟩
  apply (simplicialOvercategoryHomEquiv _ _).injective
  exact Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- `limitSubcategory emptyShape` contains `Δ[0]` and hence `Fun(Δ[1], Δ[0])` by Hypothesis `(b)`,
and detects preservation into `Fun(Δ[1], Δ[0])` pointwise by Hypothesis `(c)`. -/
example :
    emptyLimSubcat.obj (functorSimplicialSet (Δ[1] : SSet.{0}) (Δ[0] : SSet.{0})) ∧
      emptyLimSubcat.hom
        (SSet.const (functionSpaceVertexEquiv Δ[1] Δ[0] (stdSimplex.isTerminalObj₀.from Δ[1])) :
          (Δ[0] : SSet.{0}) ⟶ functorSimplicialSet (Δ[1] : SSet.{0}) (Δ[0] : SSet.{0})) := by
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
  have hpt : emptyLimSubcat.obj (Δ[0] : SSet.{0}) := fun _ _ _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      isLimitDiagram_terminal _⟩
  refine ⟨limitSubcategory_satisfiesArrowObjectCriterion emptyShape Δ[0] hpt, ?_⟩
  exact (limitSubcategory_satisfiesArrowMorphismCriterion emptyShape Δ[0] Δ[0] hpt hpt _).2
    fun _ _ _ _ _ ↦ isLimitDiagram_terminal _

/-! ### 4. Positive and negative witnesses for HTT Remark 5.4.7.12 -/

/-- Positive witness for Remark 5.4.7.12: `snd Δ[1] Δ[1]` satisfies hypotheses `(i)`–`(iii)`
for `emptyColimSubcat`, and its constant classifying functor factors through
`emptyColimSubcat.subcomplex`. -/
example :
    SatisfiesSectionLimitHypotheses emptyColimSubcat
      (snd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})) ∧
      ∃ G : (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) ⟶
          (emptyColimSubcat.subcomplex : SSet.{1}),
        G ≫ emptyColimSubcat.subcomplex.ι =
          SSet.const (catInfinity.vertexEquiv.symm ⟨Δ[1], quasicategory_stdSimplex 1⟩) := by
  let : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1
  have hsat := satisfiesSectionLimitHypotheses_productSnd emptyColimSubcat Δ[1] Δ[1]
    arrow_mem_emptyColim
  have hclass := isClassifiedByCocartesianFibration_productSnd (Δ[1] : SSet.{0}) (Δ[1] : SSet.{0})
  exact ⟨hsat, (satisfiesSectionLimitHypotheses_iff_factors_through_subcomplex
    emptyColimSubcat hclass).1 hsat⟩

/-- Negative witness 1 for Remark 5.4.7.12 (fails hypothesis `(ii)` and classifying factorization):
`snd (⊥_ SSet) Δ[0]` is a coCartesian fibration whose fiber is empty (`⊥_ SSet`), so it does NOT
satisfy `SatisfiesSectionLimitHypotheses emptyColimSubcat`, and its classifying functor does NOT
factor through `emptyColimSubcat.subcomplex`. -/
example :
    ¬ SatisfiesSectionLimitHypotheses emptyColimSubcat (snd (⊥_ SSet.{0}) (Δ[0] : SSet.{0})) ∧
      ¬ ∃ G : (SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}) ⟶
          (emptyColimSubcat.subcomplex : SSet.{1}),
        G ≫ emptyColimSubcat.subcomplex.ι =
          SSet.const (catInfinity.vertexEquiv.symm ⟨⊥_ SSet.{0}, empty_quasicategory⟩) := by
  let : (⊥_ SSet.{0}).Quasicategory := empty_quasicategory
  have hclass := isClassifiedByCocartesianFibration_productSnd (⊥_ SSet.{0}) (Δ[0] : SSet.{0})
  have hnot_sat :
      ¬ SatisfiesSectionLimitHypotheses emptyColimSubcat
        (snd (⊥_ SSet.{0}) (Δ[0] : SSet.{0})) := by
    intro hsat
    have hfib := hsat.fiber_mem pt0
    let e := ParametrizedFatUndercategory.constantShapeVertexIso (⊥_ SSet.{0})
      (SSet.const pt0 : (Δ[0] : SSet.{0}) ⟶ Δ[0])
    let : InnerFibration (snd (⊥_ SSet.{0}) (Δ[0] : SSet.{0})) :=
      SimplicialMap.IsCategoricalFibration.innerFibration hsat.isCategoricalFibration
    let : (fiber (snd (⊥_ SSet.{0}) (Δ[0] : SSet.{0})) pt0).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    let f : fiber (snd (⊥_ SSet.{0}) (Δ[0] : SSet.{0})) pt0 ⟶ (⊥_ SSet.{0}) := e.hom
    have hf : categoricalEquivalences f := categoricalEquivalences.of_isIso e.hom
    exact empty_not_mem_emptyColim ((emptyColimSubcat.obj_iff_of_categoricalEquivalence hf).1 hfib)
  exact ⟨hnot_sat, fun hfac ↦ hnot_sat
    ((satisfiesSectionLimitHypotheses_iff_factors_through_subcomplex
      emptyColimSubcat hclass).2 hfac)⟩

/-- Negative witness 2 for Remark 5.4.7.12 (fails hypothesis `(i)`):
`stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]` (inclusion of vertex `0`) is NOT a locally coCartesian fibration
(its fiber over `0` is nonempty while its fiber over `1` is empty, so no edge transport functor
can exist along `𝟙 Δ[1]`), hence fails `SatisfiesSectionLimitHypotheses`. -/
example :
    ¬ SatisfiesSectionLimitHypotheses emptyColimSubcat
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  intro hsat
  let p0 : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hp0_eq : p0 = SSet.const arr0 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    decide
  let : InnerFibration p0 :=
    SimplicialMap.IsCategoricalFibration.innerFibration hsat.isCategoricalFibration
  let : (fiber p0 arr1).Quasicategory := quasicategory_of_innerFibration (pullback.snd p0 _)
  have hpb : IsCocartesianFibration
      (IntervalCorrespondence.ofEdge p0 (𝟙 (Δ[1] : SSet.{0}))).projection :=
    hsat.isLocallyCocartesian.isCocartesianFibration_pullback (𝟙 (Δ[1] : SSet.{0}))
  obtain ⟨f, _⟩ := (IntervalCorrespondence.ofEdge p0 (𝟙 (Δ[1] : SSet.{0}))).exists_isAssociatedLeft hpb
  let x : (fiber p0 arr0) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (𝟙 (Δ[0] : SSet.{0})) (𝟙 (Δ[0] : SSet.{0})) (by
      rw [Category.id_comp, Category.id_comp, hp0_eq]))
  let y : (fiber p0 arr1) _⦋0⦌ := f.app (op ⦋0⦌) x
  have hy_eq : (pullback.fst p0 (SSet.const arr1 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ p0).app
      (op ⦋0⦌) y = arr1 := by
    have hcond : pullback.fst p0 (SSet.const arr1 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ p0 =
        SSet.const arr1 := by
      rw [pullback.condition, SSet.comp_const]
    rw [hcond]
    rfl
  have hy_eq0 : (pullback.fst p0 (SSet.const arr1 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ p0).app
      (op ⦋0⦌) y = arr0 := by
    have hcomp : pullback.fst p0 (SSet.const arr1 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ p0 =
        SSet.const arr0 := by
      calc
        pullback.fst p0 (SSet.const arr1 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ p0
            = pullback.fst p0 (SSet.const arr1 : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ SSet.const arr0 :=
          congrArg (pullback.fst p0 _ ≫ ·) hp0_eq
        _ = SSet.const arr0 := SSet.comp_const _ _
    rw [hcomp]
    rfl
  exact arr0_ne_arr1 (hy_eq0.symm.trans hy_eq)

end

end ColimitPreservingSubcategoryCriteriaExamples
