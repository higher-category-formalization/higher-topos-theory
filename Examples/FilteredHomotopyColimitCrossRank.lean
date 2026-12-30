module

import HigherToposTheory.Chapter3.EnrichedModel.FilteredHomotopyColimitCrossRank

/-!
# Cross-rank marks and homotopy colimits in filtered enriched localization over `ModuleCat ℤ`

Four moving witnesses illustrating the exact boundary of HTT Proposition A.3.5.10 over the
nontrivial excellent model category `V = ModuleCat ℤ` with the trivial model structure:

1. **Substantive formal refutation of HTT Proposition A.3.5.10 on `TwoRank`.** On the discrete
   2-element poset `TwoRank`, the filtration of `twoObjCat (ModuleCat ℤ)` moves (each stage
   misses one object). For the single cross-rank zero mark `0 ⟶ 1`, a Notation A.3.5.1
   factorization `[1] ⟶ E ⟶ [1]~` exists, and for *every* such factorization:
   `expandedLocalizedCocone` IS a homotopy colimit (computing `twoObjCat V`), `localizedCocone`
   fails to be a homotopy colimit, and for every projectively cofibrant replacement `Q` of
   `χ_W`, `colimit Q.diagram` is not even isomorphic to `C[W⁻¹]` in `HoEnrichedCat V`.
2. **Unlocalized target `C`: true for the empty family, false for nonempty non-equivalence
   marks.** For the empty family on `twoObjCat V`, `stageCocone` IS a homotopy colimit of `C`.
   On the 1-element poset `PUnit` with `C = [1]_V` and `ψ _ = 𝟙 [1]_V`, `localizedCocone` IS
   a homotopy colimit (with point `≃ [1]~`), yet for every projectively cofibrant replacement
   `Q` of `χ_W`, the unlocalized target `[1]_V` is not isomorphic to `colimit Q.diagram` in
   `HoEnrichedCat V`.
3. **Positive homotopy colimit for a reverse-rank mark on `Fin 2`.** On the linear order
   (join-semilattice) `Fin 2`, a reverse-rank zero mark `1 ⟶ 0` violates
   `rank source ≤ rank target`, yet `localizedCocone` is a homotopy colimit for every
   Notation A.3.5.1 factorization.
4. **Disconnected upper bounds on the 4-element bowtie poset.** For the cross-rank zero mark
   on `Bowtie = {b0, b1 < t0, t1}`, `StageUpperBounds` has two disconnected components
   (`{t0}` and `{t1}`), each with a least element. Although disconnected upper bounds obstruct
   the strict colimit of Remark A.3.5.8 for non-epimorphic cells, Proposition A.3.5.10 STILL
   holds for every Notation A.3.5.1 factorization (`isHomotopyColimit_localizedCocone_of_componentLeast_covered`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.CrossRankCounterexample
open HigherToposTheory.EnrichedModel.UnlocalizedTargetCounterexample

attribute [local instance] enrichedCategory

noncomputable section

namespace FilteredHomotopyColimitCrossRankExamples

private abbrev V := ModuleCat.{0} ℤ

/-! ### Witness 1: Formal refutation of HTT Proposition A.3.5.10 on `ModuleCat ℤ` -/

/-- Concrete refutation of HTT Proposition A.3.5.10 over `V = ModuleCat ℤ` with the trivial
excellent model structure: the filtration moves (each stage misses an object), a Notation
A.3.5.1 factorization exists, and for *every* such factorization `expandedLocalizedCocone` is a
homotopy colimit while `localizedCocone` is not and `C[W⁻¹]` is not even isomorphic to
`hocolim χ_W` in `HoEnrichedCat V`. -/
example :
    haveI : IsLocallyPresentable.{0} V := isLocallyPresentable_of_isGrothendieckAbelian V
    letI := hasFiniteLimits_of_isLocallyPresentable V
    letI := trivialModelStructure V
    letI := weakEquivalences_isMonoidal_trivial V
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed V X
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed V X
    have hExc : IsExcellentModelCategory V := isExcellentModelCategory_moduleCat ℤ
    letI := hExc.enrichedModel
    haveI := hExc.hasColimitsOfSize_enrichedCat
    (¬ Function.Surjective ((twoObjFiltration V).stageι TwoRank.zero).obj ∧
      ¬ Function.Surjective ((twoObjFiltration V).stageι TwoRank.one).obj) ∧
    (∃ (E : EnrichedCat.{0, 1, 0} V) (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V),
      i ≫ e = walkingArrowToIsomorphism V ∧ Cofibration i ∧ WeakEquivalence e) ∧
    (∀ {E : EnrichedCat.{0, 1, 0} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V),
      i ≫ e = walkingArrowToIsomorphism V → Cofibration i → WeakEquivalence e →
      IsHomotopyColimit
        ((twoObjFiltration V).expandedLocalizedCocone i (crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V))) ∧
      ¬ IsHomotopyColimit
        ((twoObjFiltration V).localizedCocone i (crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V))) ∧
      ∀ Q : ProjectiveCofibrantReplacement
          ((twoObjFiltration V).localizedStageFunctor i (crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V))),
        IsEmpty
          ((toHoEnrichedCat V).obj (colimit Q.diagram) ≅
            (toHoEnrichedCat V).obj
              (enrichedLocalization i (crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V))))) := by
  refine ⟨⟨?_, ?_⟩, refute_proposition_A_3_5_10_moduleCat ℤ⟩
  · intro hs
    obtain ⟨x, hx⟩ := hs (TwoRank.one : TwoRank.{0})
    have h := (twoObjFiltration V).rank_stageVal_le x
    change (twoObjFiltration V).stageVal x = TwoRank.one at hx
    change (twoObjFiltration V).stageVal x = TwoRank.zero at h
    exact TwoRank.noConfusion (hx.symm.trans h)
  · intro hs
    obtain ⟨x, hx⟩ := hs (TwoRank.zero : TwoRank.{0})
    have h := (twoObjFiltration V).rank_stageVal_le x
    change (twoObjFiltration V).stageVal x = TwoRank.zero at hx
    change (twoObjFiltration V).stageVal x = TwoRank.one at h
    exact TwoRank.noConfusion (hx.symm.trans h)

/-! ### Witness 2: Unlocalized target `C` (true for empty family, false for `[1]_V` with `id`) -/

/-- For the empty family on `twoObjCat (ModuleCat ℤ)`, `stageCocone` IS a homotopy colimit of
the unlocalized target `C`. On `PUnit` with `C = [1]_V` and `ψ _ = 𝟙 [1]_V`, `localizedCocone`
IS a homotopy colimit while the unlocalized target `[1]_V` is not isomorphic to `hocolim χ_W`
in `HoEnrichedCat V`. -/
example :
    haveI : IsLocallyPresentable.{0} V := isLocallyPresentable_of_isGrothendieckAbelian V
    letI := hasFiniteLimits_of_isLocallyPresentable V
    letI := trivialModelStructure V
    letI := weakEquivalences_isMonoidal_trivial V
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed V X
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed V X
    have hExc : IsExcellentModelCategory V := isExcellentModelCategory_moduleCat ℤ
    letI := hExc.enrichedModel
    haveI := hExc.hasColimitsOfSize_enrichedCat
    IsHomotopyColimit (twoObjFiltration V).stageCocone ∧
    ∀ {E : EnrichedCat.{0, 1, 0} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V),
      i ≫ e = walkingArrowToIsomorphism V → Cofibration i → WeakEquivalence e →
      IsHomotopyColimit
        ((punitFiltration (walkingArrow (𝟙_ V))).localizedCocone i walkingArrowSelfMark) ∧
      ∀ Q : ProjectiveCofibrantReplacement
          ((punitFiltration (walkingArrow (𝟙_ V))).localizedStageFunctor i walkingArrowSelfMark),
        ¬ WeakEquivalence (toEnrichedLocalization i (walkingArrowSelfMark (V := V))) ∧
        IsEmpty
          ((toHoEnrichedCat V).obj (walkingArrow (𝟙_ V)) ≅
            (toHoEnrichedCat V).obj (colimit Q.diagram)) := by
  let : IsLocallyPresentable.{0} V := isLocallyPresentable_of_isGrothendieckAbelian V
  let := hasFiniteLimits_of_isLocallyPresentable V
  let := trivialModelStructure V
  let := weakEquivalences_isMonoidal_trivial V
  have (X : V) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    preservesColimits_tensorLeft_of_closed V X
  have (X : V) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    preservesColimits_tensorRight_of_closed V X
  have hExc : IsExcellentModelCategory V := isExcellentModelCategory_moduleCat ℤ
  let := hExc.enrichedModel
  have := hExc.hasColimitsOfSize_enrichedCat
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := hExc.exists_generators
  have hC := hExc.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm
  have := hExc.allCofibrant (𝟙_ V)
  refine ⟨FilteredResolution.isHomotopyColimit_stageCocone k hI hC
      hExc.enrichedModel_weakEquivalences (twoObjFiltration V), ?_⟩
  intro E i e he _ _
  refine ⟨FilteredResolution.isHomotopyColimit_localizedCocone_of_comparable k hI hC
      hExc.enrichedModel_weakEquivalences i hExc.enrichedModel_isLeftProper
      (punitFiltration (walkingArrow (𝟙_ V))) walkingArrowSelfMark (fun _ ↦ Or.inl le_rfl),
    fun Q ↦ isEmpty_hoIso_walkingArrow_hocolim hExc.enrichedModel_weakEquivalences
      (not_weakEquivalence_initial_to_unit_moduleCat ℤ) i e he Q⟩

/-! ### Witness 3: Positive homotopy colimit for a reverse-rank mark on `Fin 2` -/

private def fin2Rank : twoObjCat.{0} V → Fin 2
  | TwoRank.zero => 0
  | TwoRank.one => 1

private def fin2Filtration : EnrichedFiltration (Fin 2) (twoObjCat.{0} V) where
  rank := fin2Rank
  isInitial_hom c d h := by
    change TwoRank.{0} at c d
    cases c <;> cases d
    · exact absurd le_rfl h
    · exact absurd (by decide) h
    · exact ⟨initialIsInitial⟩
    · exact absurd le_rfl h

private def reverseMark : PUnit.{1} → (walkingArrow (𝟙_ V) ⟶ twoObjCat.{0} V) :=
  fun _ ↦ WalkingArrow.desc (𝟙_ V) TwoRank.one TwoRank.zero (0 : 𝟙_ V ⟶ ⊥_ V)

/-- On the linear order `Fin 2`, `fin2Filtration` moves and `reverseMark` violates
`rank source ≤ rank target`, yet `localizedCocone` IS a homotopy colimit for every
cofibration `i : [1]_V ⟶ E` via `isHomotopyColimit_localizedCocone_of_semilatticeSup`. -/
example :
    haveI : IsLocallyPresentable.{0} V := isLocallyPresentable_of_isGrothendieckAbelian V
    letI := hasFiniteLimits_of_isLocallyPresentable V
    letI := trivialModelStructure V
    letI := weakEquivalences_isMonoidal_trivial V
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed V X
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed V X
    have hExc : IsExcellentModelCategory V := isExcellentModelCategory_moduleCat ℤ
    letI := hExc.enrichedModel
    haveI := hExc.hasColimitsOfSize_enrichedCat
    ¬ Function.Surjective (fin2Filtration.stageι 0).obj ∧
    ¬ fin2Filtration.rank ((reverseMark PUnit.unit).obj EnrichedFiltration.arrowSource) ≤
        fin2Filtration.rank ((reverseMark PUnit.unit).obj EnrichedFiltration.arrowTarget) ∧
    ∀ {E : EnrichedCat.{0, 1, 0} V} (i : walkingArrow (𝟙_ V) ⟶ E),
      Cofibration i → IsHomotopyColimit (fin2Filtration.localizedCocone i reverseMark) := by
  let : IsLocallyPresentable.{0} V := isLocallyPresentable_of_isGrothendieckAbelian V
  let := hasFiniteLimits_of_isLocallyPresentable V
  let := trivialModelStructure V
  let := weakEquivalences_isMonoidal_trivial V
  have (X : V) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    preservesColimits_tensorLeft_of_closed V X
  have (X : V) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    preservesColimits_tensorRight_of_closed V X
  have hExc : IsExcellentModelCategory V := isExcellentModelCategory_moduleCat ℤ
  let := hExc.enrichedModel
  have := hExc.hasColimitsOfSize_enrichedCat
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := hExc.exists_generators
  have hC := hExc.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm
  have := hExc.allCofibrant (𝟙_ V)
  refine ⟨?_, by decide, fun i _ ↦
    FilteredResolution.isHomotopyColimit_localizedCocone_of_semilatticeSup k hI hC
      hExc.enrichedModel_weakEquivalences i hExc.enrichedModel_isLeftProper
      fin2Filtration reverseMark⟩
  intro hs
  obtain ⟨x, hx⟩ := hs (TwoRank.one : TwoRank.{0})
  have h := fin2Filtration.rank_stageVal_le x
  change fin2Rank (fin2Filtration.stageVal x) ≤ 0 at h
  change fin2Filtration.stageVal x = TwoRank.one at hx
  rw [hx] at h
  exact absurd h (by decide)

/-! ### Witness 4: Disconnected upper bounds on the bowtie poset (A.3.5.10 still holds!) -/

private inductive Bowtie : Type 0 where
  | b0 | b1 | t0 | t1
  deriving DecidableEq

private def bowtieLe : Bowtie → Bowtie → Prop
  | .b0, .b0 => True
  | .b1, .b1 => True
  | .t0, .t0 => True
  | .t1, .t1 => True
  | .b0, .t0 => True
  | .b0, .t1 => True
  | .b1, .t0 => True
  | .b1, .t1 => True
  | _, _ => False

private instance : PartialOrder Bowtie where
  le := bowtieLe
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [bowtieLe]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [bowtieLe]

private def bowtieRank : twoObjCat.{0} V → Bowtie
  | TwoRank.zero => .b0
  | TwoRank.one => .b1

private def bowtieFiltration : EnrichedFiltration Bowtie (twoObjCat.{0} V) where
  rank := bowtieRank
  isInitial_hom c d h := by
    change TwoRank.{0} at c d
    cases c <;> cases d
    · exact absurd le_rfl h
    · exact ⟨initialIsInitial⟩
    · exact ⟨initialIsInitial⟩
    · exact absurd le_rfl h

private abbrev bowtieMark : PUnit.{1} → (walkingArrow (𝟙_ V) ⟶ twoObjCat.{0} V) :=
  crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V)

private theorem bowtie_mem_t0 :
    bowtieFiltration.MemStage bowtieMark .t0 PUnit.unit := by
  intro x
  change WalkingArrow.Obj (𝟙_ V) at x
  cases x <;> trivial

private theorem bowtie_mem_t1 :
    bowtieFiltration.MemStage bowtieMark .t1 PUnit.unit := by
  intro x
  change WalkingArrow.Obj (𝟙_ V) at x
  cases x <;> trivial

private theorem bowtie_upperBounds_only_top
    (a : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) :
    a.1 = .t0 ∨ a.1 = .t1 := by
  have h0 : bowtieLe .b0 a.1 := a.2 EnrichedFiltration.arrowSource
  have h1 : bowtieLe .b1 a.1 := a.2 EnrichedFiltration.arrowTarget
  cases h : a.1 with
  | b0 => simp [h, bowtieLe] at h1
  | b1 => simp [h, bowtieLe] at h0
  | t0 => exact Or.inl rfl
  | t1 => exact Or.inr rfl

private theorem bowtie_upperBounds_discrete
    (a b : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit)
    (hz : Zigzag a b) : a.1 = b.1 := by
  induction hz with
  | refl => rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rename_i y z _
    rcases hstep with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
    · have hle : bowtieLe y.1 z.1 := h.le
      rcases bowtie_upperBounds_only_top y with hy | hy <;>
        rcases bowtie_upperBounds_only_top z with hz' | hz' <;>
        simp_all [bowtieLe]
    · have hle : bowtieLe z.1 y.1 := h.le
      rcases bowtie_upperBounds_only_top y with hy | hy <;>
        rcases bowtie_upperBounds_only_top z with hz' | hz' <;>
        simp_all [bowtieLe]

/-- On the bowtie poset over `ModuleCat ℤ`, `StageUpperBounds` has two disconnected
components (`{t0}` and `{t1}`), so Remark A.3.5.8 fails for non-epimorphic cells, yet
`HasComponentLeast` and coverage hold so HTT Proposition A.3.5.10 (`IsHomotopyColimit`)
STILL holds for every Notation A.3.5.1 factorization `[1]_V ⟶ E ⟶ [1]_V~`. -/
example :
    haveI : IsLocallyPresentable.{0} V := isLocallyPresentable_of_isGrothendieckAbelian V
    letI := hasFiniteLimits_of_isLocallyPresentable V
    letI := trivialModelStructure V
    letI := weakEquivalences_isMonoidal_trivial V
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      preservesColimits_tensorLeft_of_closed V X
    haveI (X : V) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      preservesColimits_tensorRight_of_closed V X
    have hExc : IsExcellentModelCategory V := isExcellentModelCategory_moduleCat ℤ
    letI := hExc.enrichedModel
    haveI := hExc.hasColimitsOfSize_enrichedCat
    (CategoryTheory.ConnectedComponents.mk
        (⟨Bowtie.t0, bowtie_mem_t0⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) ≠
      CategoryTheory.ConnectedComponents.mk
        (⟨Bowtie.t1, bowtie_mem_t1⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit)) ∧
    ∀ {E : EnrichedCat.{0, 1, 0} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V),
      i ≫ e = walkingArrowToIsomorphism V → Cofibration i → WeakEquivalence e →
      IsHomotopyColimit (bowtieFiltration.expandedLocalizedCocone i bowtieMark) ∧
      IsHomotopyColimit (bowtieFiltration.localizedCocone i bowtieMark) := by
  let : IsLocallyPresentable.{0} V := isLocallyPresentable_of_isGrothendieckAbelian V
  let := hasFiniteLimits_of_isLocallyPresentable V
  let := trivialModelStructure V
  let := weakEquivalences_isMonoidal_trivial V
  have (X : V) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    preservesColimits_tensorLeft_of_closed V X
  have (X : V) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    preservesColimits_tensorRight_of_closed V X
  have hExc : IsExcellentModelCategory V := isExcellentModelCategory_moduleCat ℤ
  let := hExc.enrichedModel
  have := hExc.hasColimitsOfSize_enrichedCat
  have hneq :
      CategoryTheory.ConnectedComponents.mk
          (⟨Bowtie.t0, bowtie_mem_t0⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) ≠
        CategoryTheory.ConnectedComponents.mk
          (⟨Bowtie.t1, bowtie_mem_t1⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) := by
    intro heq
    exact Bowtie.noConfusion (bowtie_upperBounds_discrete _ _ (Quotient.exact heq))
  have hleast : bowtieFiltration.HasComponentLeast bowtieMark := by
    intro w c
    refine Quotient.inductionOn' c fun a ↦ ?_
    refine ⟨a, rfl, fun b hb ↦ ?_⟩
    have hEq : b.1 = a.1 := bowtie_upperBounds_discrete b a (Quotient.exact hb)
    exact hEq.symm.le
  obtain ⟨I, S, T, k, _, _, hI, _⟩ := hExc.exists_generators
  have hC := hExc.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations k hI).symm
  have := hExc.allCofibrant (𝟙_ V)
  refine ⟨hneq, fun i e he _ _ ↦ ⟨
    FilteredResolution.isHomotopyColimit_expandedLocalizedCocone_of_componentLeast k hI hC
      hExc.enrichedModel_weakEquivalences i hExc.enrichedModel_isLeftProper
      bowtieFiltration bowtieMark hleast,
    FilteredResolution.isHomotopyColimit_localizedCocone_of_componentLeast_covered k hI hC
      hExc.enrichedModel_weakEquivalences i hExc.enrichedModel_isLeftProper
      hExc.enrichedModel_enrichedInvertibility e he
      bowtieFiltration bowtieMark hleast (fun _ ↦ ⟨.t0, bowtie_mem_t0⟩)⟩⟩

end FilteredHomotopyColimitCrossRankExamples
