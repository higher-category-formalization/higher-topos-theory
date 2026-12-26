module

public import HigherToposTheory.Chapter5.FixedShapeLimitCompletion
public import HigherToposTheory.Chapter5.LiteralAccessibleProducts
public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
import HigherToposTheory.Chapter5.LiteralAccessibilityRankChange
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise

/-!
# Accessibility of colimiting cocones (HTT Example 5.4.7.9, colimit clause)

[HTT Example 5.4.7.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(April 9, 2017, printed p. 452), colimit-diagram clause.

Let `C` be an accessible ∞-category (`C : SSet.{u + 1}`, `IsIndAccessible.{u} C`) and let
`K : SSet.{u + 1}` be a `u`-small simplicial set such that every diagram `K ⟶ C` admits a
colimit in `C`. We show that the actual full subcategory `D' ⊆ Fun(K▹, C)` spanned by the
colimiting cocones (`colimitConeObjects K C`) is an accessible subcategory of `Fun(K▹, C)` in the
literal sense of HTT Definition 5.4.7.8 (`IsIndAccessibleSubcategory`), and equivalently in the
`IsAccessibleFullSubcategory` sense.

## Proof outline

Following the printed argument in HTT Example 5.4.7.9 without assuming accessibility of `Cᵒᵖ`:
1. `exists_fixedShapeColimitCompletion` (`Chapter5/FixedShapeLimitCompletion`) yields a categorical
   equivalence `q : Fun(K, C) ⟶ D'` and the literal left adjunction `ι ⊣ r ≫ q` for the inclusion
   `ι : D' ↪ Fun(K▹, C)`.
2. `IsIndAccessible.functorQuasicategory` (HTT Proposition 5.4.4.3,
   `Chapter5/PresentableFunctorQuasicategories`) shows that `Fun(K, C)` and `Fun(K▹, C)` are
   accessible (since `K▹` is `u`-small whenever `K` is `u`-small), and
   `IsIndKappaAccessible.of_succ_two_pow` (HTT Proposition 5.4.2.9) raises both to a common
   regular rank `τ : Cardinal.{u}`. Transport along `q` makes `D'` `τ`-accessible.
3. Left-adjoint continuity (`IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_of_accessibleSource`,
   HTT Proposition 5.4.7.7, `Chapter5/AccessibilityOfAdjoints`) at rank `τ` shows that `ι` is
   `τ`-continuous.
4. `IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous` (HTT Definition 5.4.7.8,
   `Chapter5/LiteralAccessibleProducts`) concludes `IsIndAccessibleSubcategory`.

## Main statements

* `small_simplicialRightCone`: the right cone `K▹` of a `u`-small simplicial set `K` is `u`-small.
* `IsIndAccessible.functorQuasicategory_simplicialRightCone`: `Fun(K▹, C)` is accessible.
* `IsIndAccessible.exists_commonRank_colimitConeObjects`: common regular rank `τ` witnessing
  `τ`-accessibility of `Fun(K▹, C)` and `D'` together with `τ`-continuity of the inclusion `ι`.
* `IsIndAccessible.isIndAccessibleSubcategory_colimitConeObjects`: literal HTT Example 5.4.7.9
  (colimit clause).
* `IsAccessibleQuasicategory.isAccessibleFullSubcategory_colimitConeObjects`: equivalent statement
  in the `IsAccessibleQuasicategory` / `IsAccessibleFullSubcategory` vocabulary.
* `IsIndAccessible.isIndAccessibleSubcategory_colimitConeObjects_of_admitsSmallColimits`:
  specialization when `C` admits all small colimits.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_terminalAugmentation {A : SSet.{u + 1}} (hA : FunctorToTypes.Small.{u} A)
    (d : AugmentedSimplexCategoryᵒᵖ) :
    Small.{u} ((terminalAugmentation.obj A).obj d) := by
  rcases d with ⟨d⟩
  induction d using WithInitial.rec with
  | star =>
    rw [terminalAugmentation_empty]
    infer_instance
  | of s =>
    rw [terminalAugmentation_obj_of]
    exact hA (op s)

/-- The right cone `K▹` of a `u`-small simplicial set `K` is `u`-small. -/
theorem small_simplicialRightCone {K : SSet.{u + 1}} [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (simplicialRightCone K) := by
  have hPt : FunctorToTypes.Small.{u} (Δ[0] : SSet.{u + 1}) := fun d ↦
    @Countable.toSmall _ (inferInstance : Finite ((Δ[0] : SSet.{u + 1}).obj d)).to_countable
  intro d
  let (j : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) :
      Small.{u} (simplicialJoinCutTerms K (Δ[0] : SSet.{u + 1}) d j) := by
    change Small.{u}
      ((terminalAugmentation.obj K).obj _ × (terminalAugmentation.obj (Δ[0] : SSet.{u + 1})).obj _)
    exact @small_prod.{u, u + 1, u + 1} _ _
      (small_terminalAugmentation hK _) (small_terminalAugmentation hPt _)
  exact small_of_surjective (simplicialJoinDegreeEquiv K (Δ[0] : SSet.{u + 1}) d).surjective

/-- If `C` is accessible and `K` is small, then `Fun(K▹, C)` is accessible
(HTT Proposition 5.4.4.3 applied to the small right cone `K▹`). -/
theorem IsIndAccessible.functorQuasicategory_simplicialRightCone
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndAccessible.{u} C) :
    IsIndAccessible.{u} ((ihom (simplicialRightCone K)).obj C) := by
  have : FunctorToTypes.Small.{u} (simplicialRightCone K) := small_simplicialRightCone
  exact hC.functorQuasicategory

/-- Common-rank witness for the colimit-cocone clause of HTT Example 5.4.7.9.
For an accessible ∞-category `C` and a small simplicial set `K` admitting `K`-colimits in `C`,
there exists a single small regular cardinal `τ` at which `Fun(K▹, C)` and the full subcategory
`D' ⊆ Fun(K▹, C)` of colimiting cocones are both `τ`-accessible (`IsIndKappaAccessible`), and
the literal inclusion `D' ↪ Fun(K▹, C)` is `τ`-continuous (`IsSmallKappaContinuous`). -/
theorem IsIndAccessible.exists_commonRank_colimitConeObjects
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndAccessible.{u} C)
    (hColim : ∀ f : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c) :
    let X := (ihom (simplicialRightCone K)).obj C
    let P := colimitConeObjects K C
    ∃ τ : Cardinal.{u},
      IsIndKappaAccessible.{u} X τ ∧
      IsIndKappaAccessible.{u} (fullSubcategory X P : SSet.{u + 1}) τ ∧
      IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory X P).ι τ := by
  dsimp
  let X := (ihom (simplicialRightCone K)).obj C
  let P := colimitConeObjects K C
  let : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullSubcategory X P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨-, q, -, -, -, -, hqEqv, -, -, hAdj⟩ :=
    exists_fixedShapeColimitCompletion (K := K) (C := C) hColim
  obtain ⟨κ₁, hFunK⟩ := hC.functorQuasicategory (K := K)
  obtain ⟨κ₂, hFunCone⟩ := hC.functorQuasicategory_simplicialRightCone (K := K)
  let μ : Cardinal.{u} := max κ₁ κ₂
  have hμ : Cardinal.aleph0 ≤ μ := hFunK.1.aleph0_le.trans (le_max_left _ _)
  let τ : Cardinal.{u} := Order.succ ((2 : Cardinal.{u}) ^ μ)
  have hFunKτ : IsIndKappaAccessible.{u} ((ihom K).obj C) τ :=
    hFunK.of_succ_two_pow (le_max_left _ _) hμ
  have hFunConeτ : IsIndKappaAccessible.{u} X τ :=
    hFunCone.of_succ_two_pow (le_max_right _ _) hμ
  obtain ⟨hτReg, A, hA, e, he⟩ := hFunKτ
  have hqCat : categoricalEquivalences q :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).1 hqEqv
  have hEq : categoricalEquivalences (e ≫ q) := categoricalEquivalences.comp_mem _ _ he hqCat
  have hD'τ : IsIndKappaAccessible.{u} (fullSubcategory X P : SSet.{u + 1}) τ :=
    ⟨hτReg, A, hA, e ≫ q, hEq⟩
  have hD'Amb :
      IsKappaAccessibleQuasicategoryInAmbient.{u, u, 0} (fullSubcategory X P : SSet.{u + 1}) τ :=
    isKappaAccessibleQuasicategoryInAmbient_iff.2 ⟨A, hA, e ≫ q, hEq⟩
  have hCont : IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory X P).ι τ :=
    hAdj.isSmallKappaContinuous_of_accessibleSource hτReg hD'Amb
  exact ⟨τ, hFunConeτ, hD'τ, hCont⟩

/-- **HTT Example 5.4.7.9** (colimit-diagram clause, April 9, 2017, printed p. 452, PDF p. 470),
under literal `Ind_κ` accessibility (`IsIndAccessibleSubcategory`, HTT Definition 5.4.7.8).
Let `C` be an accessible ∞-category and `K` a small simplicial set such that every diagram
`K ⟶ C` admits a colimit in `C`. Then the actual full subcategory of colimiting cocones in
`Fun(K▹, C)` is an accessible subcategory of `Fun(K▹, C)`. -/
theorem IsIndAccessible.isIndAccessibleSubcategory_colimitConeObjects
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndAccessible.{u} C)
    (hColim : ∀ f : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c) :
    IsIndAccessibleSubcategory.{u} ((ihom (simplicialRightCone K)).obj C)
      (colimitConeObjects K C) := by
  let : ((ihom (simplicialRightCone K)).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨τ, -, hD'τ, hCont⟩ := hC.exists_commonRank_colimitConeObjects hColim
  exact IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous ⟨τ, hD'τ⟩ hCont

/-- **HTT Example 5.4.7.9** (colimit-diagram clause) stated in the `IsAccessibleQuasicategory` /
`IsAccessibleFullSubcategory` vocabulary. -/
theorem IsAccessibleQuasicategory.isAccessibleFullSubcategory_colimitConeObjects
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hColim : ∀ f : K ⟶ C, ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c) :
    IsAccessibleFullSubcategory.{u, u + 1} ((ihom (simplicialRightCone K)).obj C)
      (colimitConeObjects K C) := by
  let : C.Quasicategory := hC.2.choose_spec.1.quasicategory
  let : ((ihom (simplicialRightCone K)).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.1
    ((isIndAccessible_iff.2 hC).isIndAccessibleSubcategory_colimitConeObjects hColim)

/-- Specialization of the colimit-diagram clause of HTT Example 5.4.7.9 to an accessible
∞-category admitting all small colimits (a presentable ∞-category). -/
theorem IsIndAccessible.isIndAccessibleSubcategory_colimitConeObjects_of_admitsSmallColimits
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsIndAccessible.{u} C) (hColim : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} C) :
    IsIndAccessibleSubcategory.{u} ((ihom (simplicialRightCone K)).obj C)
      (colimitConeObjects K C) :=
  hC.isIndAccessibleSubcategory_colimitConeObjects fun f ↦ hColim f

end

end HigherToposTheory
