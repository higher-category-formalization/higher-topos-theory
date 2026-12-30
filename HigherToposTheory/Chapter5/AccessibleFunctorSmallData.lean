/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.IndKanExtension
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability

import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import HigherToposTheory.Chapter4.PointwiseKanExtensionUniqueness
import HigherToposTheory.Chapter4.RelativeLeftKanExtensionAt
import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter6.CompactSubobjectStability.SliceLiftCofinality
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Accessible functors are determined by small `κ`-compact data

Formalization of [HTT Remark 5.4.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444)
(April 9, 2017, printed pp. 426–427):

> *Accessible ∞-categories are usually not small. However, they are determined by a "small"
> amount of data: namely, they always have the form `Ind_κ(C)`, where `C` is a small ∞-category.
> Similarly, an accessible functor `F : C ⟶ D` between accessible categories is determined by a
> "small" amount of data in the sense that there always exists a regular cardinal `κ` such that
> `F` is `κ`-continuous and maps `C^κ` into `D^κ`. The restriction `F|_{C^κ}` then determines
> `F` up to equivalence (Proposition 5.3.5.10).*

## Main results

All declarations are scoped under `HigherToposTheory.AccessibleFunctorSmallData`:

* `IsAccessibleFunctor`: a functor `F : C ⟶ D` between ambient quasicategories in `SSet.{u + 1}`
  is accessible if it is `τ`-continuous (`IsSmallKappaContinuous.{u + 1, u, u} F τ`) for some
  small regular cardinal `τ : Cardinal.{u}`.
* `exists_common_accessibility_and_continuity`: enlarging cardinals via HTT Proposition 5.4.2.9
  (`IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound`) yields a common small regular
  cardinal `τ` at which `C` and `D` are `τ`-accessible and `F` is `τ`-continuous.
* `exists_compact_image_bound`: by HTT Remark 5.4.2.11 (`small_compactIsoClasses`) and
  `IsKappaAccessibleQuasicategory.exists_compact_rank`, there is a small regular cardinal `τ' ≥ τ`
  such that `F` carries `C^τ` into `D^{τ'}`.
* `maps_kappaCompact_of_hasSharpCardinalBound`: for **every** small regular cardinal `κ`
  satisfying `HasSharpCardinalBound τ' κ` (`κ ≫ τ'`), `C` and `D` are `κ`-accessible, `F` is
  `κ`-continuous, and `F` carries `C^κ` into `D^κ` (using HTT Lemma 5.4.2.8 /
  `exists_retract_of_smallSubdiagramColimit`, Corollary 5.3.4.15, and Remark 5.3.4.16).
* `exists_sharpThreshold_smallData_of_accessibleFunctor` and
  `exists_smallDataCardinal_of_accessibleFunctor`: the cofinal threshold and existential
  statements of Remark 5.4.2.13.
* `isPointwiseLeftKan_of_isSmallKappaContinuous`: every `κ`-continuous functor out of a
  `κ`-accessible quasicategory `C` is a pointwise left Kan extension of its restriction to
  `C^κ` (using HTT Proposition 5.3.1.18, `isCofinal_toSlicePullback_of_filteredColimit`, and
  HTT Lemma 4.3.2.5).
* `areHomotopic_of_areHomotopic_restrict_kappaCompact`: two `κ`-continuous functors out of a
  `κ`-accessible quasicategory whose restrictions to `C^κ` are homotopic are themselves homotopic
  (via HTT Proposition 4.3.2.15 / `trivialKanFibrations_pointwiseRestriction`).
* `accessibleFunctor_smallData_and_determination`: combined capstone theorem bundling both the
  cardinal enlargement / compact-preservation statement and the determination-up-to-homotopy
  statement.
* `areHomotopic_of_indObjects_restrict`: the direct `Ind_κ(C₀)` determination consequence of
  HTT Lemma 5.3.5.8 (`IndKanExtension`).

## Relationship to Definition 5.4.2.1 and Proposition 5.3.5.10

Accessibility of quasicategories uses the repository's `IsAccessibleQuasicategory` /
`IsKappaAccessibleQuasicategory`, which formalizes the compact-generation characterization of
HTT Proposition 5.4.2.2(3). The equivalence with literal `Ind_κ(C₀)` presentations
(Definition 5.4.2.1 / Proposition 5.4.2.2) and the full functor-∞-category equivalence of
Proposition 5.3.5.10 remain tracked in `docs/ledger.csv`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.AccessibleFunctorSmallData

noncomputable section

/-! ### Section 1: Accessible functors and basic monotonicity / composition properties -/

/-- The object property of `κ`-compact objects in `C.HomotopyCategory`, matching
`kappaCompactObjects.{u, v, w} C κ`. -/
@[expose] def kappaCompactProperty (C : SSet.{u}) (κ : Cardinal.{v}) :
    ObjectProperty C.HomotopyCategory :=
  fun X ↦ IsKappaCompactObject.{u, v, w} κ (SSet.HomotopyCategory.objEquiv X)

/-- A functor `F : C ⟶ D` in `SSet.{u + 1}` is accessible (at smallness universe `u`) if there
exists a small regular cardinal `τ : Cardinal.{u}` such that `F` preserves all `u`-small
`τ`-filtered colimits (`IsSmallKappaContinuous.{u + 1, u, u} F τ`, HTT Definition 5.4.2.5). -/
@[expose] def IsAccessibleFunctor {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} F τ

/-- `IsSmallKappaContinuous` is upward-closed in the regular cardinal. -/
theorem isSmallKappaContinuous_of_le {C D : SSet.{u}} {F : C ⟶ D} {κ τ : Cardinal.{v}}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hτ : τ.IsRegular) (hκτ : κ ≤ τ) :
    IsSmallKappaContinuous.{u, v, w} F τ where
  domain := hF.domain.of_le hτ hκτ
  codomain := hF.codomain
  preserves_colimit hK c hc := hF.preserves_colimit (hK.of_le hF.domain.isRegular hκτ) c hc

/-- `HasSharpCardinalBound` is downward-closed in its left cardinal argument. -/
theorem hasSharpCardinalBound_of_le_left {κ₁ κ₂ τ : Cardinal.{u}}
    (h₁₂ : κ₁ ≤ κ₂) (h₂ : HasSharpCardinalBound κ₂ τ) : HasSharpCardinalBound κ₁ τ :=
  fun a ha b hb ↦ h₂ a ha b (lt_of_lt_of_le hb h₁₂)

/-- The identity functor preserves small `κ`-filtered colimits whenever the domain admits them. -/
theorem isSmallKappaContinuous_id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} (𝟙 C) κ where
  domain := hC
  codomain := hC.quasicategory
  preserves_colimit {K} _ _ c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-- Composition of small `κ`-continuous functors is small `κ`-continuous. -/
theorem isSmallKappaContinuous_comp {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hG : IsSmallKappaContinuous.{u, v, w} G κ) :
    IsSmallKappaContinuous.{u, v, w} (F ≫ G) κ where
  domain := hF.domain
  codomain := hG.codomain
  preserves_colimit {K} _ hK c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F G)).mp
      (hG.preserves_colimit hK _ (hF.preserves_colimit hK c hc))

/-- Functors continuous at possibly different small regular cardinals compose at their maximum. -/
theorem isSmallKappaContinuous_comp_max {C D E : SSet.{u}} {κ τ : Cardinal.{v}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hG : IsSmallKappaContinuous.{u, v, w} G τ) :
    IsSmallKappaContinuous.{u, v, w} (F ≫ G) (max κ τ) := by
  rcases le_total κ τ with h | h
  · rw [max_eq_right h]
    exact isSmallKappaContinuous_comp (isSmallKappaContinuous_of_le hF hG.domain.isRegular h) hG
  · rw [max_eq_left h]
    exact isSmallKappaContinuous_comp hF (isSmallKappaContinuous_of_le hG hF.domain.isRegular h)

/-- The identity functor on an accessible quasicategory is accessible. -/
theorem isAccessibleFunctor_id {C : SSet.{u + 1}} (hC : IsAccessibleQuasicategory.{u, u + 1} C) :
    IsAccessibleFunctor (𝟙 C) := by
  obtain ⟨_, κ, hAcc⟩ := hC
  exact ⟨κ, isSmallKappaContinuous_id hAcc.1⟩

/-- Accessible functors are closed under composition. -/
theorem isAccessibleFunctor_comp {C D E : SSet.{u + 1}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsAccessibleFunctor F) (hG : IsAccessibleFunctor G) :
    IsAccessibleFunctor (F ≫ G) := by
  obtain ⟨κ, hFκ⟩ := hF
  obtain ⟨τ, hGτ⟩ := hG
  exact ⟨max κ τ, isSmallKappaContinuous_comp_max hFκ hGτ⟩

/-- Restrict a functor `F : C ⟶ D` that preserves `κ`-compactness to a functor
`C^κ ⟶ D^κ` between full subcategories of `κ`-compact objects. -/
@[expose] def restrictToKappaCompact {C D : SSet.{u}} {κ : Cardinal.{v}} (F : C ⟶ D)
    (hPres : ∀ x : C _⦋0⦌,
      IsKappaCompactObject.{u, v, w} κ x →
        IsKappaCompactObject.{u, v, w} κ (F.app (op ⦋0⦌) x)) :
    (kappaCompactObjects.{u, v, w} C κ : SSet.{u}) ⟶
      (kappaCompactObjects.{u, v, w} D κ : SSet.{u}) :=
  Subcomplex.lift ((kappaCompactObjects.{u, v, w} C κ).ι ≫ F) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact hPres x.val ((mem_kappaCompactObjects_obj_zero x.val).1 x.property))

@[simp, reassoc]
theorem restrictToKappaCompact_ι {C D : SSet.{u}} {κ : Cardinal.{v}} (F : C ⟶ D)
    (hPres : ∀ x : C _⦋0⦌,
      IsKappaCompactObject.{u, v, w} κ x →
        IsKappaCompactObject.{u, v, w} κ (F.app (op ⦋0⦌) x)) :
    restrictToKappaCompact.{u, v, w} F hPres ≫ (kappaCompactObjects.{u, v, w} D κ).ι =
      (kappaCompactObjects.{u, v, w} C κ).ι ≫ F :=
  Subcomplex.lift_ι _ _

/-! ### Section 2: Cardinal enlargement and preservation of `κ`-compact objects -/

/-- **Step 1 of HTT Remark 5.4.2.13.** Given `κC`-accessible `C`, `κD`-accessible `D`, and a
`σ`-continuous functor `F : C ⟶ D`, there exists a common small regular cardinal `τ` with
`HasSharpCardinalBound κC τ`, `HasSharpCardinalBound κD τ`, and `σ ≤ τ`, such that `C` and `D`
are `τ`-accessible and `F` is `τ`-continuous. -/
theorem exists_common_accessibility_and_continuity {C D : SSet.{u + 1}}
    {κC κD σ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κC)
    (hD : IsKappaAccessibleQuasicategory.{u + 1, u, u} D κD)
    {F : C ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, u, u} F σ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κC ≤ τ ∧ κD ≤ τ ∧ σ ≤ τ ∧
      HasSharpCardinalBound κC τ ∧ HasSharpCardinalBound κD τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} D τ ∧
      IsSmallKappaContinuous.{u + 1, u, u} F τ := by
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max σ (max κC κD))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hμτ : μ ≤ τ := le_trans (Cardinal.cantor μ).le (Order.le_succ _)
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hσμ : σ ≤ μ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hκCμ : κC ≤ μ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hκDμ : κD ≤ μ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hSharpC : HasSharpCardinalBound κC τ := hasSharpCardinalBound_succ_two_pow hκCμ hμ₀
  have hSharpD : HasSharpCardinalBound κD τ := hasSharpCardinalBound_succ_two_pow hκDμ hμ₀
  exact ⟨τ, hτReg, le_trans hκCμ hμτ, le_trans hκDμ hμτ, le_trans hσμ hμτ, hSharpC, hSharpD,
    hC.of_hasSharpCardinalBound hτReg hSharpC,
    hD.of_hasSharpCardinalBound hτReg hSharpD,
    isSmallKappaContinuous_of_le hF hτReg (le_trans hσμ hμτ)⟩

/-- **Step 2 of HTT Remark 5.4.2.13.** For any functor `F : C ⟶ D` between `τ`-accessible
quasicategories, there exists a small regular cardinal `τ' ≥ τ` such that `F` carries every
`τ`-compact object of `C` to a `τ'`-compact object of `D`. -/
theorem exists_compact_image_bound {C D : SSet.{u + 1}} {τ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ)
    (hD : IsKappaAccessibleQuasicategory.{u + 1, u, u} D τ)
    (F : C ⟶ D) :
    ∃ τ' : Cardinal.{u}, τ'.IsRegular ∧ τ ≤ τ' ∧
      ∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} τ x →
          IsKappaCompactObject.{u + 1, u, u} τ' (F.app (op ⦋0⦌) x) := by
  let : C.Quasicategory := hC.1.quasicategory
  let : D.Quasicategory := hD.1.quasicategory
  obtain ⟨I, rep, _, hRep⟩ := small_compactIsoClasses hC
  have hRank (i : I) := hD.exists_compact_rank (F.app (op ⦋0⦌) (rep i))
  let ρ (i : I) : Cardinal.{u} := (hRank i).choose
  have hρSpec (i : I) := (hRank i).choose_spec
  let μ : Cardinal.{u} := max τ (⨆ i : I, ρ i)
  let τ' : Cardinal.{u} := Order.succ μ
  have hμ₀ : Cardinal.aleph0 ≤ μ := hC.1.isRegular.aleph0_le.trans (le_max_left _ _)
  have hτ'Reg : τ'.IsRegular := Cardinal.isRegular_succ hμ₀
  have hττ' : τ ≤ τ' := (le_max_left _ _).trans (Order.le_succ _)
  refine ⟨τ', hτ'Reg, hττ', fun x hx ↦ ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hRep x hx
  have hρLe : ρ i ≤ τ' :=
    (le_ciSup Cardinal.bddAbove_of_small i).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hRepComp : IsKappaCompactObject.{u + 1, u, u} τ' (F.app (op ⦋0⦌) (rep i)) :=
    (hρSpec i).2.2.of_le hτ'Reg hρLe
  exact hRepComp.of_iso ((SSet.mapHomotopyCategory F).mapIso e).symm

/-- **Step 3 of HTT Remark 5.4.2.13.** Suppose `C` and `D` are `τ`-accessible, `F : C ⟶ D` is
`τ`-continuous, and `F` maps `C^τ` into `D^{τ'}` for some `τ' ≥ τ`. Then for **every** small
regular cardinal `κ` with `HasSharpCardinalBound τ' κ` (`κ ≫ τ'`), `C` and `D` are `κ`-accessible,
`F` is `κ`-continuous, and `F` maps `C^κ` into `D^κ`. -/
theorem maps_kappaCompact_of_hasSharpCardinalBound {C D : SSet.{u + 1}}
    {τ τ' κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ)
    (hD : IsKappaAccessibleQuasicategory.{u + 1, u, u} D τ)
    {F : C ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, u, u} F τ)
    (hττ' : τ ≤ τ')
    (hMap : ∀ x : C _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ x →
        IsKappaCompactObject.{u + 1, u, u} τ' (F.app (op ⦋0⦌) x))
    (hκ : κ.IsRegular) (hτ'κ : HasSharpCardinalBound τ' κ) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} D κ ∧
      IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      ∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  have hτ'Leκ : τ' ≤ κ := hτ'κ.le
  have hτLeκ : τ ≤ κ := le_trans hττ' hτ'Leκ
  have hτκ : HasSharpCardinalBound τ κ := hasSharpCardinalBound_of_le_left hττ' hτ'κ
  have hCκ : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
    hC.of_hasSharpCardinalBound hκ hτκ
  have hDκ : IsKappaAccessibleQuasicategory.{u + 1, u, u} D κ :=
    hD.of_hasSharpCardinalBound hκ hτκ
  have hFκ : IsSmallKappaContinuous.{u + 1, u, u} F κ :=
    isSmallKappaContinuous_of_le hF hκ hτLeκ
  refine ⟨hCκ, hDκ, hFκ, fun x hx ↦ ?_⟩
  obtain ⟨hColC, B, _, _, f, _, hComp, hGen⟩ := hC
  let : C.Quasicategory := hColC.quasicategory
  let : D.Quasicategory := hD.1.quasicategory
  obtain ⟨P, hPP, hPcard, hPfilt, dP, cP, hcPbase, hcPcol, ⟨hRet⟩⟩ :=
    exists_retract_of_smallSubdiagramColimit hColC hκ hτκ f hComp hGen hx
  let : PartialOrder P := hPP
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} P)) := small_nerve_liftedPoset P
  have hFcPcol : IsColimitDiagram (cP ≫ F) := hF.preserves_colimit hPfilt cP hcPcol
  have hN : HasCardinalLT (nerve (ULift.{u + 1} P)).N κ :=
    hasCardinalLT_nerve_of_partialOrder hκ.aleph0_le
      (hPcard.of_injective ULift.down ULift.down_injective)
  have hApexComp : IsKappaCompactObject.{u + 1, u, u} κ (colimitConeApex (cP ≫ F)) :=
    IsKappaCompactObject.of_isColimitDiagram_smallCardinal hDκ.1 hN (cP ≫ F) hFcPcol fun p ↦ by
      have hv : (simplicialRightConeDiagram.app _ ≫ (cP ≫ F)).app (op ⦋0⦌) p =
          F.app (op ⦋0⦌) (f.app (op ⦋0⦌) (dP.app (op ⦋0⦌) p)) := by
        rw [← Category.assoc, hcPbase]
        rfl
      rw [hv]
      exact (hMap _ (hComp (dP.app (op ⦋0⦌) p))).of_le hκ hτ'Leκ
  have hApexEq : colimitConeApex (cP ≫ F) = F.app (op ⦋0⦌) (colimitConeApex cP) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ cP ≫ F) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  rw [hApexEq] at hApexComp
  let hRetF : Retract (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x))
      (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) (colimitConeApex cP))) :=
    hRet.map (SSet.mapHomotopyCategory F)
  exact IsKappaCompactObject.of_retract hRetF hApexComp

/-- **Cofinal threshold form of HTT Remark 5.4.2.13.** For any accessible functor `F : C ⟶ D`
between accessible quasicategories, there exists a small regular cardinal `τ'` such that for
every small regular cardinal `κ` with `HasSharpCardinalBound τ' κ`, both `C` and `D` are
`κ`-accessible, `F` is `κ`-continuous, and `F` maps `C^κ` into `D^κ`. -/
theorem exists_sharpThreshold_smallData_of_accessibleFunctor {C D : SSet.{u + 1}}
    (hC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hD : IsAccessibleQuasicategory.{u, u + 1} D)
    {F : C ⟶ D} (hF : IsAccessibleFunctor F) :
    ∃ τ' : Cardinal.{u}, τ'.IsRegular ∧
      ∀ κ : Cardinal.{u}, κ.IsRegular → HasSharpCardinalBound τ' κ →
        IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ ∧
          IsKappaAccessibleQuasicategory.{u + 1, u, u} D κ ∧
          IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
          ∀ x : C _⦋0⦌,
            IsKappaCompactObject.{u + 1, u, u} κ x →
              IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
  obtain ⟨_, κC, hAccC⟩ := hC
  obtain ⟨_, κD, hAccD⟩ := hD
  obtain ⟨σ, hFσ⟩ := hF
  obtain ⟨τ, _, _, _, _, _, _, hAccCτ, hAccDτ, hFτ⟩ :=
    exists_common_accessibility_and_continuity hAccC hAccD hFσ
  obtain ⟨τ', hτ'Reg, hττ', hMap⟩ := exists_compact_image_bound hAccCτ hAccDτ F
  exact ⟨τ', hτ'Reg, fun κ hκ hτ'κ ↦
    maps_kappaCompact_of_hasSharpCardinalBound hAccCτ hAccDτ hFτ hττ' hMap hκ hτ'κ⟩

/-- **Existence statement of HTT Remark 5.4.2.13.** For any accessible functor `F : C ⟶ D`
between accessible quasicategories, there exists a small regular cardinal `κ` such that `C` and
`D` are `κ`-accessible, `F` is `κ`-continuous, and `F` carries `C^κ` into `D^κ`. -/
theorem exists_smallDataCardinal_of_accessibleFunctor {C D : SSet.{u + 1}}
    (hC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hD : IsAccessibleQuasicategory.{u, u + 1} D)
    {F : C ⟶ D} (hF : IsAccessibleFunctor F) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} D κ ∧
      IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      ∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
  obtain ⟨τ', hτ'Reg, hForall⟩ :=
    exists_sharpThreshold_smallData_of_accessibleFunctor hC hD hF
  let κ : Cardinal.{u} := Order.succ (2 ^ τ')
  have hκReg : κ.IsRegular :=
    Cardinal.isRegular_succ (le_trans hτ'Reg.aleph0_le (Cardinal.cantor τ').le)
  have hτ'κ : HasSharpCardinalBound τ' κ :=
    hasSharpCardinalBound_succ_two_pow le_rfl hτ'Reg.aleph0_le
  obtain ⟨hCκ, hDκ, hFκ, hPres⟩ := hForall κ hκReg hτ'κ
  exact ⟨κ, hκReg, hCκ, hDκ, hFκ, hPres⟩

/-! ### Section 3: Determination up to equivalence by restriction to `C^κ` -/

section Determination

open PointwiseKanExtension

private theorem areHomotopic_of_isPointwiseLeftKan_of_areHomotopic_restrict
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) {F G : C ⟶ D}
    (hF : FullInclusionKanExtension.IsPointwiseLeftKan P F)
    (hG : FullInclusionKanExtension.IsPointwiseLeftKan P G)
    (hRestr : AreHomotopic ((fullSubcategory C P).ι ≫ F) ((fullSubcategory C P).ι ≫ G)) :
    AreHomotopic F G := by
  let T := (⊤_ SSet.{u})
  let p : D ⟶ T := terminal.from D
  let tC : C ⟶ T := terminal.from C
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      ((isCocartesianFibration_iff_shared p).2
        (cocartesianFibrations_of_isTerminal p terminalIsTerminal)).quasicategoryIsofibrations
  let e := strictSectionVertexEquiv p tC
  let xF := e.symm ⟨F, terminalIsTerminal.hom_ext _ _⟩
  let xG := e.symm ⟨G, terminalIsTerminal.hom_ext _ _⟩
  have hexF : (e xF).val = F := congrArg Subtype.val (e.apply_symm_apply _)
  have hexG : (e xG).val = G := congrArg Subtype.val (e.apply_symm_apply _)
  have hxF : xF ∈ (pointwiseExtensions P p tC).obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex, hexF]
    exact ⟨rfl, terminalIsTerminal.hom_ext _ _,
      fun z ↦ (FullInclusionKanExtension.absolute_iff_relative _).2 (hF z)⟩
  have hxG : xG ∈ (pointwiseExtensions P p tC).obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex, hexG]
    exact ⟨rfl, terminalIsTerminal.hom_ext _ _,
      fun z ↦ (FullInclusionKanExtension.absolute_iff_relative _).2 (hG z)⟩
  let X := (pointwiseExtensions P p tC : SSet.{u})
  let yF : X _⦋0⦌ := ⟨xF, hxF⟩
  let yG : X _⦋0⦌ := ⟨xG, hxG⟩
  let r := pointwiseRestriction P p tC
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := D) ((fullSubcategory C P).ι ≫ tC)
  let : (sectionSpace p ((fullSubcategory C P).ι ≫ tC)).Quasicategory :=
    let : InnerFibration e₀.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e₀.hom)
    quasicategory_of_innerFibration e₀.hom
  let : (commaColimitDiagrams P p tC : SSet.{u}).Quasicategory :=
    let : InnerFibration (commaColimitDiagrams P p tC).ι := innerFibration_fullSubcategory_ι _
    quasicategory_of_innerFibration (commaColimitDiagrams P p tC).ι
  have hImg (y : X _⦋0⦌) :
      ((commaColimitDiagrams P p tC).ι ≫ e₀.hom).app (op ⦋0⦌) (r.app (op ⦋0⦌) y) =
        SSet.functionSpaceVertexEquiv _ D ((fullSubcategory C P).ι ≫ (e y.val).val) := by
    have h1 := ConcreteCategory.congr_hom (congr_app (pointwiseRestriction_ι P p tC) (op ⦋0⦌)) y
    change (commaColimitDiagrams P p tC).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) y) =
      (sectionSpaceRestriction (fullSubcategory C P).ι p tC).app (op ⦋0⦌) y.val at h1
    change e₀.hom.app (op ⦋0⦌) ((commaColimitDiagrams P p tC).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) y)) = _
    rw [h1]
    have h2 := strictSectionVertex_projection p ((fullSubcategory C P).ι ≫ tC)
      ((sectionSpaceRestriction (fullSubcategory C P).ι p tC).app (op ⦋0⦌) y.val)
    have h3 : (strictSectionVertexEquiv p ((fullSubcategory C P).ι ≫ tC)
        ((sectionSpaceRestriction (fullSubcategory C P).ι p tC).app (op ⦋0⦌) y.val)).val =
        (fullSubcategory C P).ι ≫ (e y.val).val := by
      rw [strictSectionVertexEquiv_restriction]
    rw [← h3]
    exact h2.symm
  obtain ⟨isoRestr⟩ : Nonempty (HomotopyCategory.mk
      (SSet.functionSpaceVertexEquiv _ D ((fullSubcategory C P).ι ≫ F)) ≅
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ D ((fullSubcategory C P).ι ≫ G))) :=
    Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hRestr)
  have hImgF : ((commaColimitDiagrams P p tC).ι ≫ e₀.hom).app (op ⦋0⦌) (r.app (op ⦋0⦌) yF) =
      SSet.functionSpaceVertexEquiv _ D ((fullSubcategory C P).ι ≫ F) := by
    rw [hImg yF, hexF]
  have hImgG : ((commaColimitDiagrams P p tC).ι ≫ e₀.hom).app (op ⦋0⦌) (r.app (op ⦋0⦌) yG) =
      SSet.functionSpaceVertexEquiv _ D ((fullSubcategory C P).ι ≫ G) := by
    rw [hImg yG, hexG]
  have hIsoImg : HomotopyCategory.mk
      (((commaColimitDiagrams P p tC).ι ≫ e₀.hom).app (op ⦋0⦌) (r.app (op ⦋0⦌) yF)) ≅
      HomotopyCategory.mk
        (((commaColimitDiagrams P p tC).ι ≫ e₀.hom).app (op ⦋0⦌) (r.app (op ⦋0⦌) yG)) :=
    eqToIso (congrArg HomotopyCategory.mk hImgF) ≪≫ isoRestr ≪≫
      eqToIso (congrArg HomotopyCategory.mk hImgG.symm)
  have hIsoSec : HomotopyCategory.mk
      ((commaColimitDiagrams P p tC).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) yF)) ≅
      HomotopyCategory.mk
        ((commaColimitDiagrams P p tC).ι.app (op ⦋0⦌) (r.app (op ⦋0⦌) yG)) := by
    let isoInv := (SSet.mapHomotopyCategory e₀.inv).mapIso hIsoImg
    have hL (z : (commaColimitDiagrams P p tC : SSet.{u}) _⦋0⦌) :
        e₀.inv.app (op ⦋0⦌) (((commaColimitDiagrams P p tC).ι ≫ e₀.hom).app (op ⦋0⦌) z) =
          (commaColimitDiagrams P p tC).ι.app (op ⦋0⦌) z := by
      change (e₀.hom ≫ e₀.inv).app (op ⦋0⦌) ((commaColimitDiagrams P p tC).ι.app (op ⦋0⦌) z) = _
      rw [e₀.hom_inv_id]
      rfl
    exact eqToIso (congrArg HomotopyCategory.mk (hL _).symm) ≪≫ isoInv ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hL _))
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (commaColimitObjects P p tC)).ordinary
  have hIsoR : HomotopyCategory.mk (r.app (op ⦋0⦌) yF) ≅
      HomotopyCategory.mk (r.app (op ⦋0⦌) yG) :=
    ff.preimageIso hIsoSec
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    exact trivialKanFibrations_pointwiseRestriction P p tC hp
  have hcls : (hoFunctor ⋙ isomorphismClasses).map r (Quotient.mk _ (HomotopyCategory.mk yF)) =
      (hoFunctor ⋙ isomorphismClasses).map r (Quotient.mk _ (HomotopyCategory.mk yG)) :=
    Quotient.sound ⟨hIsoR⟩
  obtain ⟨isoY⟩ : Nonempty (HomotopyCategory.mk yF ≅ HomotopyCategory.mk yG) :=
    Quotient.exact ((SSet.bijective_hoIsoClasses_of_rlp_monomorphisms hrlp).1 hcls)
  let proj : X ⟶ (ihom C).obj D := (pointwiseExtensions P p tC).ι ≫
    pullback.fst ((ihom C).map p) (LeanFormalizations.Quasicategories.functionSpaceDiagramPoint tC)
  have hyF : proj.app (op ⦋0⦌) yF = SSet.functionSpaceVertexEquiv C D F := by
    rw [← hexF, strictSectionVertex_projection]
    rfl
  have hyG : proj.app (op ⦋0⦌) yG = SSet.functionSpaceVertexEquiv C D G := by
    rw [← hexG, strictSectionVertex_projection]
    rfl
  rw [areHomotopic_iff_functionSpaceIsoClass_eq]
  apply Quotient.sound
  change Nonempty (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C D F) ≅
    HomotopyCategory.mk (SSet.functionSpaceVertexEquiv C D G))
  rw [← hyF, ← hyG]
  exact ⟨(SSet.mapHomotopyCategory proj).mapIso isoY⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every `κ`-continuous functor `F : C ⟶ D` out of a `κ`-accessible quasicategory `C` is a
pointwise left Kan extension of its restriction `F|_{C^κ}` to the full subcategory of `κ`-compact
objects. -/
theorem isPointwiseLeftKan_of_isSmallKappaContinuous {C D : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {F : C ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    FullInclusionKanExtension.IsPointwiseLeftKan (kappaCompactProperty.{u + 1, u, u} C κ) F := by
  obtain ⟨hCol, B, _, _, f, _, hComp, hGen⟩ := hC
  let : C.Quasicategory := hCol.quasicategory
  let : D.Quasicategory := hF.codomain
  let P := kappaCompactProperty.{u + 1, u, u} C κ
  let Cκ : SSet.{u + 1} := (fullSubcategory C P : SSet.{u + 1})
  let ι : Cκ ⟶ C := (fullSubcategory C P).ι
  let : Cκ.Quasicategory :=
    let : InnerFibration ι := innerFibration_fullSubcategory_ι P
    quasicategory_of_innerFibration ι
  have hιFF : SimplicialMap.IsFullyFaithful ι := isFullyFaithful_fullSubcategory_ι P
  have hιComp (b : Cκ _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (ι.app (op ⦋0⦌) b) :=
    (mem_fullSubcategory_obj_zero P b.val).1 b.property
  intro x
  obtain ⟨K, hSmallK, hK, d, cK, hcd, hcK, ⟨eX⟩⟩ := hGen x
  let : FunctorToTypes.Small.{u} K := hSmallK
  -- Shrink `K` to universe `u` and choose a cofinal `κ`-filtered poset `A : Type u` (HTT 5.3.1.18).
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : (SSet.uliftFunctor.{u + 1, u}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, u + 1} K
  have hK₀ : IsKappaFiltered K₀ κ := by
    have h1 : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj K₀) κ :=
      (isKappaFiltered_iff_of_iso eK κ).2 hK
    exact (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff K₀ κ).1 ((isKappaFiltered_iff_shared _ _).1 h1))
  obtain ⟨A, hPA, j₀, hAfilt, hj₀⟩ := exists_cofinal_filteredPoset hK₀
  let : PartialOrder A := hPA
  let eN : nerve (ULift.{u + 1} A) ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A) :=
    (EndpointChain.posetNerveULiftIso A).symm
  let j : nerve (ULift.{u + 1} A) ⟶ K :=
    eN.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map j₀ ≫ eK.hom
  have hjCof : IsCofinal j := by
    have hjLift : IsCofinal ((SSet.uliftFunctor.{u + 1, u}).map j₀) :=
      (isCofinal_cofinalLift_iff.{u, u + 1} j₀).2 hj₀
    exact (isCofinal_of_isIso eN.hom).comp (hjLift.comp (isCofinal_of_isIso eK.hom))
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} A)) := small_nerve_liftedPoset A
  have hNAfilt : IsKappaFiltered (nerve (ULift.{u + 1} A)) κ := by
    rw [isKappaFiltered_nerve_iff hCol.isRegular]
    intro S hS
    have hS' : HasCardinalLT (ULift.down '' S) κ :=
      hS.of_surjective (fun s : S ↦ (⟨s.1.down, s.1, s.2, rfl⟩ : ULift.down '' S))
        (by rintro ⟨a, ⟨z, hz, rfl⟩⟩; exact ⟨⟨z, hz⟩, rfl⟩)
    obtain ⟨b, hb⟩ := hAfilt (ULift.down '' S) hS'
    exact ⟨ULift.up b, fun a ha ↦ hb a.down ⟨a, ha, rfl⟩⟩
  -- Reindex `cK` to the `κ`-filtered poset nerve `K' = nerve (ULift A)`.
  let K' : SSet.{u + 1} := nerve (ULift.{u + 1} A)
  let cA : simplicialRightCone K' ⟶ C := simplicialRightConeFunctor.map j ≫ cK
  have hcA : IsColimitDiagram cA := (hjCof.isColimitDiagram_reindex_iff cK).2 hcK
  let dκ : K' ⟶ Cκ := Subcomplex.lift (j ≫ d ≫ f) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    exact hComp (d.app (op ⦋0⦌) (j.app (op ⦋0⦌) v)))
  have hcAbase : simplicialRightConeDiagram.app K' ≫ cA = dκ ≫ ι := by
    dsimp only [cA, dκ]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality j, Category.assoc, hcd,
      Subcomplex.lift_ι, Category.assoc]
    rfl
  -- Apply `isCofinal_toSlicePullback_of_filteredColimit` to `ι : Cκ ⟶ C`.
  let y : C _⦋0⦌ := cA.app (op ⦋0⦌) (simplicialRightConeVertex K')
  let cOver : K' ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C) :=
    (simplicialOvercategoryHomEquiv (SSet.const y) K').symm ⟨cA, by
      change simplicialRightConePoint.app K' ≫ cA = SSet.const y
      have hpt : simplicialRightConePoint.app K' = SSet.const (simplicialRightConeVertex K') := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
      rw [hpt, SSet.const_comp]⟩
  let φ : K' ⟶ relativeLink ι (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C) :=
    pullback.lift cOver dκ (by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [cOver]
      rw [Equiv.apply_symm_apply]
      exact hcAbase)
  have hφCof : IsCofinal φ :=
    isCofinal_toSlicePullback_of_filteredColimit hNAfilt ι hιFF hιComp dκ cA hcAbase hcA
  have hφEval : simplicialRightConeFunctor.map φ ≫ linkEvaluation ι (SSet.const y) = cA := by
    change simplicialJoinBifunctor.map (φ ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
      linkEvaluation ι (SSet.const y) = cA
    rw [linkEvaluation_on_probe]
    have hfst : φ ≫ pullback.fst _ _ = cOver := pullback.lift_fst _ _ _
    rw [hfst]
    exact congrArg Subtype.val ((simplicialOvercategoryHomEquiv (SSet.const y) K').apply_symm_apply _)
  have hFcA : IsColimitDiagram (cA ≫ F) := hF.preserves_colimit hNAfilt cA hcA
  have hColimY : IsColimitDiagram (linkEvaluation ι (SSet.const y) ≫ F) := by
    apply (hφCof.isColimitDiagram_reindex_iff (linkEvaluation ι (SSet.const y) ≫ F)).1
    rwa [← Category.assoc, hφEval]
  -- Transfer from `y = cA(∞) = cK(∞)` to `x` along the equivalence `eX : mk y ≅ mk x` (HTT 4.3.2.5).
  have hyEq : y = cK.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    have h1 : simplicialRightConePoint.app K' ≫ simplicialRightConeFunctor.map j =
        simplicialRightConePoint.app K :=
      (simplicialJoinInr_naturality j (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
    have h2 := congrArg (fun g : (Δ[0] : SSet.{u + 1}) ⟶ C ↦ SSet.yonedaEquiv g)
      (congrArg (· ≫ cK) h1)
    rw [Category.assoc] at h2
    have hL : SSet.yonedaEquiv (simplicialRightConePoint.app K' ≫ cA) = y := by
      rw [SSet.yonedaEquiv_comp]; rfl
    have hR : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ cK) =
        cK.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    exact hL.symm.trans (h2.trans hR)
  have hColimY' : IsColimitDiagram (inducedCommaCone P F y) := by
    change IsColimitDiagram (linkEvaluation ι (SSet.yonedaEquiv.symm y) ≫ F)
    rwa [SSet.yonedaEquiv_symm_zero]
  let p0 : D ⟶ (Δ[0] : SSet.{u + 1}) := SSet.stdSimplex.isTerminalObj₀.from D
  let : SSet.InnerFibration p0 :=
    (SSet.quasicategory_iff_of_isTerminal p0 SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  have hRelY : PointwiseKanExtension.IsRelativeColimitDiagram p0 (inducedCommaCone P F y) :=
    isRelativeLeftKanExtensionAt_iff.1 (isRelativeLeftKanExtensionAt_stdSimplexZero_iff.2 hColimY')
  have hRelX : PointwiseKanExtension.IsRelativeColimitDiagram p0 (inducedCommaCone P F x) :=
    (isRelativeColimitDiagram_inducedCommaCone_iff_of_equivalentVertices P p0 F
      (eqToIso (congrArg HomotopyCategory.mk hyEq) ≪≫ eX)).1 hRelY
  exact isRelativeLeftKanExtensionAt_stdSimplexZero_iff.1 (isRelativeLeftKanExtensionAt_iff.2 hRelX)

/-- Every `κ`-continuous functor out of a `κ`-accessible quasicategory is a left Kan extension of
its restriction to `C^κ` in the general sense of HTT §4.3.3. -/
theorem identityLeftExtension_isLeftKan_of_isSmallKappaContinuous
    {C D : SSet.{u + 1}} [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {F : C ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ) :
    (FullInclusionKanExtension.identityLeftExtension
      (kappaCompactProperty.{u + 1, u, u} C κ) F).IsLeftKan := by
  let : C.Quasicategory := hC.1.quasicategory
  exact (FullInclusionKanExtension.identityLeftExtension_isLeftKan_iff _ F).2
    (isPointwiseLeftKan_of_isSmallKappaContinuous hC hF)

/-- **Determination up to equivalence (HTT Remark 5.4.2.13).** Two `κ`-continuous functors
`F, G : C ⟶ D` out of a `κ`-accessible quasicategory whose restrictions to `C^κ` are homotopic
are themselves homotopic. -/
theorem areHomotopic_of_areHomotopic_restrict_kappaCompact
    {C D : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {F G : C ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    (hG : IsSmallKappaContinuous.{u + 1, u, u} G κ)
    (hRestr : AreHomotopic
      ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ F)
      ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ G)) :
    AreHomotopic F G := by
  let : C.Quasicategory := hC.1.quasicategory
  let : D.Quasicategory := hF.codomain
  exact areHomotopic_of_isPointwiseLeftKan_of_areHomotopic_restrict
    (kappaCompactProperty.{u + 1, u, u} C κ)
    (isPointwiseLeftKan_of_isSmallKappaContinuous hC hF)
    (isPointwiseLeftKan_of_isSmallKappaContinuous hC hG)
    hRestr

/-- Strict-equality specialization: two `κ`-continuous functors out of a `κ`-accessible
quasicategory with identical restrictions to `C^κ` are homotopic. -/
theorem areHomotopic_of_restrict_kappaCompact_eq
    {C D : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    {F G : C ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    (hG : IsSmallKappaContinuous.{u + 1, u, u} G κ)
    (hEq : (kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ F =
      (kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ G) :
    AreHomotopic F G :=
  areHomotopic_of_areHomotopic_restrict_kappaCompact hC hF hG
    (hEq ▸ AreHomotopic.refl _)

/-- **Direct `Ind_κ(C₀)` determination consequence (HTT Lemma 5.3.5.8 / Remark 5.4.2.13).**
Two `κ`-continuous functors `F, G : Ind_κ(C₀) ⟶ D` whose restrictions to the Yoneda
representables in `Ind_κ(C₀)` are homotopic are themselves homotopic. -/
theorem areHomotopic_of_indObjects_restrict
    (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    {F G : (indObjects C₀ κ : SSet.{u + 1}) ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hG : IsSmallKappaContinuous.{u + 1, v, u} G κ)
    (hRestr : AreHomotopic
      ((indYonedaRepresentables C₀ κ hκ).ι ≫ F)
      ((indYonedaRepresentables C₀ κ hκ).ι ≫ G)) :
    AreHomotopic F G := by
  let : (indObjects C₀ κ : SSet.{u + 1}).Quasicategory := hF.domain.quasicategory
  exact areHomotopic_of_isPointwiseLeftKan_of_areHomotopic_restrict
    (indYonedaRepresentativeVertices C₀ κ hκ)
    ((isPointwiseLeftKan_indYonedaRepresentables_iff_isSmallKappaContinuous C₀ hκ F).2 hF)
    ((isPointwiseLeftKan_indYonedaRepresentables_iff_isSmallKappaContinuous C₀ hκ G).2 hG)
    hRestr

end Determination

/-! ### Section 4: Combined capstone statement of HTT Remark 5.4.2.13 -/

/-- **HTT Remark 5.4.2.13 (combined statement).** For any accessible functor `F : C ⟶ D` between
accessible quasicategories, there exists a small regular cardinal `κ` such that:
1. `C` and `D` are `κ`-accessible;
2. `F` is `κ`-continuous;
3. `F` maps `C^κ` into `D^κ`;
4. `F` is a pointwise left Kan extension of its restriction `F|_{C^κ}`;
5. `F|_{C^κ}` determines `F` up to equivalence (homotopy) among all `κ`-continuous functors
   `C ⟶ D`. -/
theorem accessibleFunctor_smallData_and_determination {C D : SSet.{u + 1}}
    (hC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hD : IsAccessibleQuasicategory.{u, u + 1} D)
    {F : C ⟶ D} (hF : IsAccessibleFunctor F) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} D κ ∧
      IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      (∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)) ∧
      FullInclusionKanExtension.IsPointwiseLeftKan
        (kappaCompactProperty.{u + 1, u, u} C κ) F ∧
      (∀ G : C ⟶ D, IsSmallKappaContinuous.{u + 1, u, u} G κ →
        AreHomotopic
          ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ F)
          ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ G) →
        AreHomotopic F G) := by
  obtain ⟨κ, hκReg, hCκ, hDκ, hFκ, hPres⟩ :=
    exists_smallDataCardinal_of_accessibleFunctor hC hD hF
  exact ⟨κ, hκReg, hCκ, hDκ, hFκ, hPres,
    isPointwiseLeftKan_of_isSmallKappaContinuous hCκ hFκ,
    fun _ hGκ hRestr ↦
      areHomotopic_of_areHomotopic_restrict_kappaCompact hCκ hFκ hGκ hRestr⟩

end

end HigherToposTheory.AccessibleFunctorSmallData
