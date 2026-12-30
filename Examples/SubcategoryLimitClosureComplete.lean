module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
import HigherToposTheory.Chapter6.LiteralAccessibility
import LeanFormalizations.Quasicategories.InitialObjects

/-!
# Examples for HTT Remarks 5.4.7.12 and 5.4.7.13 (complete limit closure)

Concrete moving positive witnesses, satisfiability witnesses, and negative controls invoking the
exported theorems of `HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete`:

1. **First bullet, full Hypothesis `(a)` (arbitrary small limits & closure in `largeCatInfinity.{0}`)**:
   For `emptyShape1` (initial objects) in `SSet.{1}`, we construct a non-constant, non-equivalence
   `Δ[1]`-indexed diagram in `(colimitSubcategory emptyShape1).subcomplex` whose transition is the
   initial-object-preserving map `SSet.const arr0 : Δ[0] ⟶ Δ[1]`, and invoke
   `colimitSubcategory_admitsSmallLimitsOfSize` and
   `colimitSubcategory_preservesSmallLimitsOfSize_ι` to obtain its limit diagram in
   `(colimitSubcategory emptyShape1).subcomplex` preserved into `largeCatInfinity.{0}`.
2. **Negative control from `Yonoha`
   ([Hub #3934#issuecomment-8026816055](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3934#issuecomment-8026816055))**:
   For `K = ⊥_ SSet.{1}` (initial objects) and the diagram `SSet.const arr1 : Δ[1] ⟶ Δ[1]`, both
   endpoint quasicategories admit initial objects, yet the transition `const_1` fails to preserve
   initial objects and its edge in `largeCatInfinity.{0}` does not belong to
   `(colimitSubcategory emptyShape1).subcomplex`, showing that objectwise existence of colimits
   without transition preservation is insufficient.
3. **Discharged `PrRKappaLimits` inputs**:
   Direct witnesses of `HigherToposTheory.SubcategoryLimitClosureComplete.largeCatInfinityHasSmallLimits.{0}` and
   `largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams Cardinal.isRegular_aleph0`.
4. **Combined HTT Proposition 5.4.7.11 + Remarks 5.4.7.12 & 5.4.7.13**:
   Invoking `colimitSubcategory_locallyCocartesianSections` on the coCartesian fibration
   `snd Δ[1] Δ[1]` with the non-empty edge set `E = {𝟙 Δ[1]}`.
5. **Second bullet (literal `IsIndAccessible` & `IsAccessibleFunctor`)**:
   Positive witnesses on `spaces.{0}` invoking `isIndAccessible_arrow`,
   `isAccessibleFunctor_arrow_iff_endpoints` (on the non-constant diagonal arrow functor
   `curry (snd Δ[1] spaces.{0})`), `isIndAccessible_pi_of_smallIndex`,
   `accessibleSubcategory_admitsSmallProducts`, and `accessibleSubcategory_preservesSmallProducts_ι`,
   paired with the negative control `¬ accessibleSubcategory.{0}.obj (nerve NoColimitPoset.{0})`.
-/

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
  MorphismProperty Opposite SSet
open HigherToposTheory
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.SubcategoryLimitClosureComplete
open LeanFormalizations.Quasicategories (IsInitial isInitial_iff_boundary)
open scoped Simplicial

namespace SubcategoryLimitClosureCompleteExamples

set_option backward.isDefEq.respectTransparency false

noncomputable section

private abbrev emptyShape1 : ObjectProperty SSet.{1} :=
  indexedShapes (fun _ : PUnit.{1} ↦ (⊥_ SSet.{1}))

private abbrev emptyColimSubcat1 : CatInfinitySubcategory.{1} :=
  colimitSubcategory emptyShape1

private abbrev pt0 : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev arr0 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev arr1 : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private theorem point_isInitial (x : (Δ[0] : SSet.{1}) _⦋0⦌) : IsInitial (Δ[0] : SSet.{1}) x :=
  isInitial_iff_boundary.2 fun _ f _ ↦
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ f⟩

private theorem arrow_zero_isInitial : IsInitial (Δ[1] : SSet.{1}) arr0 :=
  (SimplicialMap.isHInitial_iff_isInitial _).1 isHInitial_stdSimplex_zero

private theorem arrow_one_not_isInitial : ¬ IsInitial (Δ[1] : SSet.{1}) arr1 := fun h ↦
  not_isHInitial_stdSimplex_one (SimplicialMap.IsHInitial.of_isInitial h)

private theorem admitsEmptyColimits_iff (X : SSet.{1}) :
    AdmitsColimitsIndexedBy emptyShape1 X ↔ ∃ c : X _⦋0⦌, IsInitial X c := by
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{1})) (Δ[0] : SSet.{1})
  constructor
  · intro h
    obtain ⟨q, _, hq⟩ := h (K := (⊥_ SSet.{1})) ⟨PUnit.unit, rfl⟩ (initial.to X)
    let c : X _⦋0⦌ := SSet.yonedaEquiv (e.hom ≫ q)
    have hconst : e.hom ≫ q = SSet.const c := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    have hq_eq : q = e.inv ≫ SSet.const c := by
      rw [← hconst]; exact (Iso.inv_hom_id_assoc e q).symm
    rw [hq_eq] at hq
    exact ⟨c, (isInitial_iff_isColimitDiagram_empty c).2 hq⟩
  · rintro ⟨c, hc⟩ K ⟨_, rfl⟩ p
    exact ⟨e.inv ≫ SSet.const c, initial.hom_ext _ _, (isInitial_iff_isColimitDiagram_empty c).1 hc⟩

private theorem preservesEmptyColimits_const_iff {X Y : SSet.{1}}
    (hX : ∃ x : X _⦋0⦌, IsInitial X x) (c : Y _⦋0⦌) :
    PreservesColimitsIndexedBy emptyShape1 (SSet.const c : X ⟶ Y) ↔ IsInitial Y c := by
  let e := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{1})) (Δ[0] : SSet.{1})
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hX
    have hq0 : IsColimitDiagram (e.inv ≫ (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X)) :=
      (isInitial_iff_isColimitDiagram_empty x).1 hx
    have hqc := h (K := (⊥_ SSet.{1})) ⟨PUnit.unit, rfl⟩ _ hq0
    have hEq : (e.inv ≫ (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X)) ≫ SSet.const c =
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

private theorem point_mem_emptyColim1 : emptyColimSubcat1.obj (Δ[0] : SSet.{1}) :=
  (admitsEmptyColimits_iff Δ[0]).2 ⟨pt0, point_isInitial pt0⟩

private theorem arrow_mem_emptyColim1 : emptyColimSubcat1.obj (Δ[1] : SSet.{1}) :=
  (admitsEmptyColimits_iff Δ[1]).2 ⟨arr0, arrow_zero_isInitial⟩

/-! ### 1. Non-constant `Δ[1]`-indexed diagram limit in `(colimitSubcategory emptyShape1).subcomplex` -/

/-- Positive moving witness for HTT Remark 5.4.7.13 (first bullet, full Hypothesis `(a)`):
the non-constant, non-equivalence `Δ[1]`-indexed diagram `SSet.const arr0 : Δ[0] ⟶ Δ[1]`
lies in `(colimitSubcategory emptyShape1).subcomplex`, admits a limit cone there via
`colimitSubcategory_admitsSmallLimitsOfSize`, and that limit cone is preserved into
`largeCatInfinity.{0}` via `colimitSubcategory_preservesSmallLimitsOfSize_ι`. -/
example :
    let v0 : largeCatInfinity.{0} _⦋0⦌ :=
      catInfinity.vertexEquiv.symm ⟨(Δ[0] : SSet.{1}), quasicategory_stdSimplex 0⟩
    let v1 : largeCatInfinity.{0} _⦋0⦌ :=
      catInfinity.vertexEquiv.symm ⟨(Δ[1] : SSet.{1}), quasicategory_stdSimplex 1⟩
    let f : (catInfinity.vertexEquiv v0).1 ⟶ (catInfinity.vertexEquiv v1).1 :=
      eqToHom (by simp [v0]) ≫ (SSet.const arr0 : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
        eqToHom (by simp [v1])
    let edge : (Δ[1] : SSet.{2}) ⟶ largeCatInfinity.{0} :=
      SSet.yonedaEquiv.symm (edgeOfFunctor f).edge
    ∃ (d : (Δ[1] : SSet.{2}) ⟶ (emptyColimSubcat1.subcomplex : SSet.{2})),
      d ≫ emptyColimSubcat1.subcomplex.ι = edge ∧
      ∃ (q : simplicialLeftCone (Δ[1] : SSet.{2}) ⟶ (emptyColimSubcat1.subcomplex : SSet.{2})),
        simplicialLeftConeDiagram.app (Δ[1] : SSet.{2}) ≫ q = d ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ emptyColimSubcat1.subcomplex.ι) := by
  intro v0 v1 f edge
  have hfPres : emptyColimSubcat1.hom f := by
    have h0 : PreservesColimitsIndexedBy emptyShape1 (SSet.const arr0 : (Δ[0] : SSet.{1}) ⟶ Δ[1]) :=
      (preservesEmptyColimits_const_iff ⟨pt0, point_isInitial pt0⟩ arr0).2 arrow_zero_isInitial
    have hEq : ∀ {A A' B B' : SSet.{1}} (hA : A' = A) (hB : B = B') (g : A ⟶ B),
        PreservesColimitsIndexedBy emptyShape1 g →
        PreservesColimitsIndexedBy emptyShape1 (eqToHom hA ≫ g ≫ eqToHom hB) := by
      rintro A A' B B' rfl rfl g hg; simpa using hg
    exact hEq _ _ _ h0
  have hedgeMem : (edgeOfFunctor f).edge ∈ emptyColimSubcat1.subcomplex.obj (op ⦋1⦌) := by
    rw [emptyColimSubcat1.mem_subcomplex_edge_iff, edgeFunctor_edgeOfFunctor]
    refine ⟨?_, ?_, hfPres⟩
    · simpa [v0] using point_mem_emptyColim1
    · simpa [v1] using arrow_mem_emptyColim1
  have hle : Subcomplex.range edge ≤ emptyColimSubcat1.subcomplex := by
    rintro ⟨n⟩ _ ⟨s, rfl⟩
    have hEq : edge.app (op n) s =
        (largeCatInfinity.{0}).map (stdSimplex.objEquiv s).op (edgeOfFunctor f).edge := by
      have hNat := NatTrans.naturality_apply edge (stdSimplex.objEquiv s).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      have hId : edge.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = (edgeOfFunctor f).edge := by
        dsimp only [edge]
        exact Equiv.apply_symm_apply SSet.yonedaEquiv (edgeOfFunctor f).edge
      rw [hId] at hNat
      rw [← hNat]
      congr 1
      apply stdSimplex.objEquiv.injective
      exact (Category.comp_id (stdSimplex.objEquiv s)).symm
    rw [hEq]
    exact emptyColimSubcat1.subcomplex.map (stdSimplex.objEquiv s).op hedgeMem
  let d : (Δ[1] : SSet.{2}) ⟶ (emptyColimSubcat1.subcomplex : SSet.{2}) := Subcomplex.lift edge hle
  have : FunctorToTypes.Small.{0} (Δ[1] : SSet.{2}) := fun _ ↦ inferInstance
  obtain ⟨q, hqBase, hqLim⟩ := colimitSubcategory_admitsSmallLimitsOfSize emptyShape1 d
  exact ⟨d, Subcomplex.lift_ι edge hle, q, hqBase, hqLim,
    colimitSubcategory_preservesSmallLimitsOfSize_ι emptyShape1 q hqLim⟩

/-! ### 2. Negative control (`Yonoha`, Hub `#3934#issuecomment-8026816055`) -/

/-- **Negative control (`K = ∅`, `J = Δ[1]`, `const_1 : Δ[1] ⟶ Δ[1]`).**
Both endpoints `Δ[1]` admit initial objects (`emptyColimSubcat1.obj Δ[1]`), yet the transition
`const_1 : Δ[1] ⟶ Δ[1]` does NOT preserve initial objects, and its corresponding edge in
`largeCatInfinity.{0}` does NOT lie in `(colimitSubcategory emptyShape1).subcomplex`. -/
example :
    let v1 : largeCatInfinity.{0} _⦋0⦌ :=
      catInfinity.vertexEquiv.symm ⟨(Δ[1] : SSet.{1}), quasicategory_stdSimplex 1⟩
    let g : (catInfinity.vertexEquiv v1).1 ⟶ (catInfinity.vertexEquiv v1).1 :=
      eqToHom (by simp [v1]) ≫ (SSet.const arr1 : (Δ[1] : SSet.{1}) ⟶ Δ[1]) ≫
        eqToHom (by simp [v1])
    emptyColimSubcat1.obj (Δ[1] : SSet.{1}) ∧
      ¬ emptyColimSubcat1.hom (SSet.const arr1 : (Δ[1] : SSet.{1}) ⟶ Δ[1]) ∧
      (edgeOfFunctor g).edge ∉ emptyColimSubcat1.subcomplex.obj (op ⦋1⦌) := by
  intro v1 g
  have hNotPres : ¬ PreservesColimitsIndexedBy emptyShape1 (SSet.const arr1 : (Δ[1] : SSet.{1}) ⟶ Δ[1]) :=
    fun h ↦ arrow_one_not_isInitial
      ((preservesEmptyColimits_const_iff ⟨arr0, arrow_zero_isInitial⟩ arr1).1 h)
  refine ⟨arrow_mem_emptyColim1, hNotPres, fun hMem ↦ ?_⟩
  have hgPres : emptyColimSubcat1.hom g := by
    have := ((emptyColimSubcat1.mem_subcomplex_edge_iff (edgeOfFunctor g)).1 hMem).2.2
    rwa [edgeFunctor_edgeOfFunctor] at this
  have hEq : ∀ {A A' B B' : SSet.{1}} (hA : A' = A) (hB : B = B') (k : A ⟶ B),
      PreservesColimitsIndexedBy emptyShape1 (eqToHom hA ≫ k ≫ eqToHom hB) →
      PreservesColimitsIndexedBy emptyShape1 k := by
    rintro A A' B B' rfl rfl k hk; simpa using hk
  exact hNotPres (hEq _ _ _ hgPres)

/-! ### 3. Discharged `PrRKappaLimits` inputs -/

/-- Direct instantiation of `HigherToposTheory.SubcategoryLimitClosureComplete.largeCatInfinityHasSmallLimits.{0}` and
`largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams` at `κ = ℵ₀`. -/
example :
    LargeCatInfinityHasSmallLimits.{0} ∧
      IsClosedUnderSmallLimitDiagrams.{0} (largeCatKappaFiltered.{0} Cardinal.aleph0.{0}) :=
  ⟨HigherToposTheory.SubcategoryLimitClosureComplete.largeCatInfinityHasSmallLimits.{0},
    largeCatKappaFiltered_isClosedUnderSmallLimitDiagrams Cardinal.isRegular_aleph0⟩

/-! ### 4. Combined HTT Proposition 5.4.7.11 + Remarks 5.4.7.12 & 5.4.7.13 -/

/-- For the coCartesian fibration `snd Δ[1] Δ[1]` and the non-empty edge set `E = {𝟙 Δ[1]}`,
`colimitSubcategory_locallyCocartesianSections` shows that `edgeCocartesianSections (snd Δ[1] Δ[1]) E`
admits initial objects and detects initial-object preservation on vertex evaluations. -/
example :
    let p := snd (Δ[1] : SSet.{1}) (Δ[1] : SSet.{1})
    let E : Set ((Δ[1] : SSet.{1}) ⟶ Δ[1]) := {𝟙 (Δ[1] : SSet.{1})}
    (edgeCocartesianSections p E : SSet.{1}).Quasicategory ∧
      AdmitsColimitsIndexedBy emptyShape1 (edgeCocartesianSections p E : SSet.{1}) := by
  intro p E
  let : (Δ[1] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 1
  have hsat : SatisfiesSectionLimitHypotheses emptyColimSubcat1 p :=
    satisfiesSectionLimitHypotheses_productSnd emptyColimSubcat1 Δ[1] Δ[1] arrow_mem_emptyColim1
  have hS : ∀ n : SimplexCategoryᵒᵖ, Small.{0} ((Δ[1] : SSet.{1}).obj n) := fun _ ↦ inferInstance
  obtain ⟨hQ, hAdm, _⟩ :=
    colimitSubcategory_locallyCocartesianSections.{0, 1} emptyShape1 p hS hsat E
  exact ⟨hQ, hAdm⟩

/-! ### 5. Second bullet (literal `IsIndAccessible` & `IsAccessibleFunctor`) + negative control -/

/-- Positive witnesses and negative control for HTT Remark 5.4.7.13 (second bullet, literal
`IsIndAccessible`):
1. `Fun(Δ[1], spaces.{0})` is literally `IsIndAccessible.{0}` (`isIndAccessible_arrow`);
2. `spaces.{0} × spaces.{0}` is literally `IsIndAccessible.{0}` (`isIndAccessible_pi_of_smallIndex`);
3. `accessibleSubcategory.{0}.subcomplex` admits `0`-small products and its inclusion into
   `largeCatInfinity.{0}` preserves them (`accessibleSubcategory_admitsSmallProducts`,
   `accessibleSubcategory_preservesSmallProducts_ι`);
4. Negative control: `nerve NoColimitPoset.{0}` is NOT in `accessibleSubcategory.{0}.obj`. -/
example :
    let : (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let X : ULift.{1} (Fin 2) → SSet.{1} := fun _ ↦ spaces.{0}
    let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors fun _ ↦ inferInstance
    IsIndAccessible.{0} (functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0}) ∧
      IsIndAccessible.{0} (∏ᶜ X) ∧
      AdmitsSmallProducts.{0, 2} (accessibleSubcategory.{0}.subcomplex : SSet.{2}) ∧
      PreservesSmallProducts.{0, 2} accessibleSubcategory.{0}.subcomplex.ι ∧
      ¬ accessibleSubcategory.{0}.obj (nerve AccessibleFunctorsDefinition.NoColimitPoset.{0}) := by
  intro _ X _
  have : Small.{0} (ULift.{1} (Fin 2)) := small_of_injective ULift.down_injective
  refine ⟨isIndAccessible_arrow isIndAccessible_spaces.{0},
    isIndAccessible_pi_of_smallIndex (fun _ ↦ inferInstance) (fun _ ↦ isIndAccessible_spaces.{0}),
    accessibleSubcategory_admitsSmallProducts.{0},
    accessibleSubcategory_preservesSmallProducts_ι.{0},
    AccessibleFunctorsDefinition.not_isAccessible_nerve_noColimitPoset.{0}⟩

/-- Positive moving witness of Hypothesis `(c)` for `accessibleSubcategory.{0}`
(`isAccessibleFunctor_arrow_iff_endpoints`): the non-constant diagonal arrow functor
`curry (snd Δ[1] spaces.{0}) : spaces.{0} ⟶ Fun(Δ[1], spaces.{0})` (whose vertex evaluations
are both `𝟙 spaces.{0}`) is accessible. -/
example :
    let F : spaces.{0} ⟶ functorSimplicialSet (Δ[1] : SSet.{1}) spaces.{0} :=
      MonoidalClosed.curry (snd (Δ[1] : SSet.{1}) spaces.{0})
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} F := by
  intro F
  have hS : IsIndAccessible.{0} spaces.{0} := isIndAccessible_spaces.{0}
  have hSa : AccessibleFunctorsDefinition.IsAccessible.{0} spaces.{0} :=
    accessibleSubcategory_obj_iff_isIndAccessible.2 hS
  refine (isAccessibleFunctor_arrow_iff_endpoints hS hS F).2 fun v ↦ ?_
  have hev : F ≫ evalAtVertex v spaces.{0} = 𝟙 spaces.{0} := by
    rw [comp_evalAtVertex, MonoidalClosed.uncurry_curry, lift_snd]
  rw [hev]
  exact AccessibleFunctorsDefinition.IsAccessibleFunctor.id hSa

end

end SubcategoryLimitClosureCompleteExamples
