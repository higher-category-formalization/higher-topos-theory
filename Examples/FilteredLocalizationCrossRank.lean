module

import HigherToposTheory.Chapter3.EnrichedModel.FilteredLocalizationCrossRank

/-!
# Cross-rank marks in filtered enriched localization over `ModuleCat ℤ`

Three moving witnesses illustrating the exact boundary of HTT Remark A.3.5.8:

1. **Formal refutation on the nontrivial excellent base `ModuleCat ℤ`.** On the discrete
   2-object poset `TwoRank`, the stages of `twoObjCat (ModuleCat ℤ)` are proper (each misses
   one object). For the cross-rank zero mark `0 ⟶ 1`, every stage mark set is empty, and for
   every HTT Notation A.3.5.1 factorization `[1] ⟶ E ⟶ [1]~`, the canonical comparison map
   `colim χ_W ⟶ C[W⁻¹]` is not even a weak equivalence, so `localizedCocone` fails to be a
   colimit cocone.
2. **Positive reverse-rank localization over `ModuleCat ℤ` on `Fin 2`.** On the linear
   order `Fin 2`, a reverse-rank zero mark `1 ⟶ 0` violates `rank source ≤ rank target`,
   yet `isColimitLocalizedCoconeOfDirected` shows `localizedCocone` is still a colimit cocone.
3. **Disconnected stage upper bounds on the 4-element bowtie poset.** Every mark belongs to
   a stage (`t₀` and `t₁`), yet `StageUpperBounds` has two disconnected components. With a
   non-epimorphic attachment cell `i : [1] ⟶ [1] ⨿ [0]` admitting two distinct extensions of
   the zero mark, `localizedCocone` fails to be a colimit cocone despite `W = ⋃_a W_a`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.CrossRankCounterexample

attribute [local instance] enrichedCategory

noncomputable section

namespace FilteredLocalizationCrossRankExamples

private abbrev V := ModuleCat.{0} ℤ

/-! ### Witness 1: Moving filtration and refutation on `ModuleCat ℤ` -/

/-- The stages of `twoObjFiltration V` move: stage `zero` misses `one`, and stage `one`
misses `zero`. -/
example :
    ¬ Function.Surjective ((twoObjFiltration V).stageι TwoRank.zero).obj ∧
    ¬ Function.Surjective ((twoObjFiltration V).stageι TwoRank.one).obj := by
  constructor
  · rintro hs
    obtain ⟨x, hx⟩ := hs (TwoRank.one : TwoRank.{0})
    have h : (twoObjFiltration V).rank ((twoObjFiltration V).stageVal x) ≤ TwoRank.zero :=
      (twoObjFiltration V).rank_stageVal_le x
    change (twoObjFiltration V).stageVal x = TwoRank.one at hx
    rw [hx] at h
    exact TwoRank.noConfusion h
  · rintro hs
    obtain ⟨x, hx⟩ := hs (TwoRank.zero : TwoRank.{0})
    have h : (twoObjFiltration V).rank ((twoObjFiltration V).stageVal x) ≤ TwoRank.one :=
      (twoObjFiltration V).rank_stageVal_le x
    change (twoObjFiltration V).stageVal x = TwoRank.zero at hx
    rw [hx] at h
    exact TwoRank.noConfusion h

/-- Concrete refutation of HTT Remark A.3.5.8 over `V = ModuleCat ℤ` with the trivial
excellent model structure: there exists a Notation A.3.5.1 factorization `[1] ⟶ E ⟶ [1]~`,
and for *every* such factorization the canonical comparison map `colim χ_W ⟶ C[W⁻¹]` fails
to be a weak equivalence and `localizedCocone` fails to be a colimit cocone. -/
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
    (∃ (E : EnrichedCat.{0, 1, 0} V) (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V),
      i ≫ e = walkingArrowToIsomorphism V ∧ Cofibration i ∧ WeakEquivalence e) ∧
    (∀ {E : EnrichedCat.{0, 1, 0} V} (i : walkingArrow (𝟙_ V) ⟶ E)
      (e : E ⟶ walkingIsomorphism V),
      i ≫ e = walkingArrowToIsomorphism V → Cofibration i → WeakEquivalence e →
      ¬ WeakEquivalence
          ((twoObjFiltration V).expandedToLocalized i
            (crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V))) ∧
      IsEmpty (IsColimit
          ((twoObjFiltration V).localizedCocone i
            (crossRankMark (0 : 𝟙_ V ⟶ ⊥_ V))))) :=
  refute_remark_A_3_5_8_moduleCat ℤ

/-! ### Witness 2: Reverse-rank mark over `ModuleCat ℤ` on the directed poset `Fin 2` -/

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

/-- The reverse-rank zero arrow `one ⟶ zero` in `twoObjCat V`. -/
private def reverseMark : PUnit.{1} → (walkingArrow (𝟙_ V) ⟶ twoObjCat.{0} V) :=
  fun _ ↦ WalkingArrow.desc (𝟙_ V) TwoRank.one TwoRank.zero (0 : 𝟙_ V ⟶ ⊥_ V)

/-- The `Fin 2` filtration moves (stage `0` misses `one`), the reverse-rank mark violates
`rank source ≤ rank target`, yet `isColimitLocalizedCoconeOfDirected` still exhibits
`C[W⁻¹]` as the colimit of `χ_W`. -/
example [HasPushouts (EnrichedCat.{0, 1, 0} V)] {E : EnrichedCat.{0, 1, 0} V}
    (i : walkingArrow (𝟙_ V) ⟶ E) :
    ¬ Function.Surjective (fin2Filtration.stageι 0).obj ∧
    ¬ fin2Filtration.rank ((reverseMark PUnit.unit).obj EnrichedFiltration.arrowSource) ≤
        fin2Filtration.rank ((reverseMark PUnit.unit).obj EnrichedFiltration.arrowTarget) ∧
    Nonempty (IsColimit (fin2Filtration.localizedCocone i reverseMark)) := by
  refine ⟨?_, ?_, ⟨fin2Filtration.isColimitLocalizedCoconeOfDirected i reverseMark⟩⟩
  · rintro hs
    obtain ⟨x, hx⟩ := hs (TwoRank.one : TwoRank.{0})
    have h := fin2Filtration.rank_stageVal_le x
    change fin2Rank (fin2Filtration.stageVal x) ≤ 0 at h
    change fin2Filtration.stageVal x = TwoRank.one at hx
    rw [hx] at h
    exact absurd h (by decide)
  · decide

/-! ### Witness 3: Covered mark with disconnected upper bounds on the bowtie poset -/

/-- The 4-element bowtie poset `b₀, b₁ < t₀, t₁` with no other strict inequalities. -/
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

private theorem bowtie_upperBounds_only_top (a : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) :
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

/-- A 3-object enriched category `[1] ⨿ [0]` giving a non-epimorphic inclusion
`i : [1] ⟶ [1] ⨿ [0]` with two distinct extensions on `twoObjCat V` (sending the extra
object to `zero` vs `one`). -/
private inductive ArrowPlusObj : Type 0 where
  | source | target | extra

private abbrev arrowPlusHom : ArrowPlusObj → ArrowPlusObj → V
  | .source, .source => 𝟙_ V
  | .source, .target => 𝟙_ V
  | .target, .target => 𝟙_ V
  | .extra, .extra => 𝟙_ V
  | _, _ => ⊥_ V

private def arrowPlusComp :
    ∀ a b c : ArrowPlusObj, (arrowPlusHom a b ⊗ arrowPlusHom b c) ⟶ arrowPlusHom a c
  | .source, .source, .source => (λ_ (𝟙_ V)).hom
  | .source, .source, .target => (λ_ (𝟙_ V)).hom
  | .source, .target, .target => (ρ_ (𝟙_ V)).hom
  | .target, .target, .target => (λ_ (𝟙_ V)).hom
  | .extra, .extra, .extra => (λ_ (𝟙_ V)).hom
  | .source, .source, .extra => (λ_ (⊥_ V)).hom
  | .source, .target, .source => (WalkingArrow.tensorInitial (𝟙_ V)).to _
  | .source, .target, .extra => (WalkingArrow.tensorInitial (𝟙_ V)).to _
  | .source, .extra, _ => (WalkingArrow.initialTensor _).to _
  | .target, .source, _ => (WalkingArrow.initialTensor _).to _
  | .target, .target, .source => (λ_ (⊥_ V)).hom
  | .target, .target, .extra => (λ_ (⊥_ V)).hom
  | .target, .extra, _ => (WalkingArrow.initialTensor _).to _
  | .extra, .source, _ => (WalkingArrow.initialTensor _).to _
  | .extra, .target, _ => (WalkingArrow.initialTensor _).to _
  | .extra, .extra, .source => (λ_ (⊥_ V)).hom
  | .extra, .extra, .target => (λ_ (⊥_ V)).hom

private instance : EnrichedCategory V ArrowPlusObj where
  Hom := arrowPlusHom
  id a := match a with | .source => 𝟙 _ | .target => 𝟙 _ | .extra => 𝟙 _
  comp := arrowPlusComp
  id_comp := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [arrowPlusComp]
  comp_id := by
    rintro (_ | _ | _) (_ | _ | _)
    all_goals simp only [arrowPlusHom, arrowPlusComp]
    all_goals first
      | exact initialIsInitial.hom_ext _ _
      | simp [unitors_equal]
  assoc := by
    rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) (_ | _ | _)
    all_goals simp only [arrowPlusHom, arrowPlusComp]
    all_goals first
      | apply (WalkingArrow.initialTensor _).hom_ext
      | apply (IsInitial.isInitialObj (tensorLeft _) _ (WalkingArrow.initialTensor _)).hom_ext
      | apply (IsInitial.isInitialObj (tensorLeft _) _ (WalkingArrow.tensorInitial _)).hom_ext
      | monoidal

private def arrowPlusCat : EnrichedCat.{0, 1, 0} V :=
  EnrichedCat.of V ArrowPlusObj

private def arrowToArrowPlus : walkingArrow (𝟙_ V) ⟶ arrowPlusCat :=
  WalkingArrow.desc (𝟙_ V) ArrowPlusObj.source ArrowPlusObj.target (𝟙 (𝟙_ V))

private def extToTwoObj (x : TwoRank.{0}) : arrowPlusCat ⟶ twoObjCat.{0} V :=
  show EnrichedFunctor V ArrowPlusObj TwoRank.{0} from
  { obj
      | .source => .zero
      | .target => .one
      | .extra => x
    map
      | .source, .source => 𝟙 (𝟙_ V)
      | .source, .target => (0 : 𝟙_ V ⟶ ⊥_ V)
      | .target, .target => 𝟙 (𝟙_ V)
      | .extra, .extra => eId V x
      | .source, .extra => initial.to _
      | .target, .source => initial.to _
      | .target, .extra => initial.to _
      | .extra, .source => initial.to _
      | .extra, .target => initial.to _
    map_id := by rintro (_ | _ | _) <;> exact Category.id_comp _
    map_comp := by
      rintro (_ | _ | _) (_ | _ | _) (_ | _ | _)
      all_goals first
        | exact (WalkingArrow.initialTensor _).hom_ext _ _
        | exact (WalkingArrow.tensorInitial _).hom_ext _ _
        | (cases x <;>
            change arrowPlusComp _ _ _ ≫ _ = (_ ⊗ₘ _) ≫ twoObjComp V _ _ _ <;>
            simp only [arrowPlusComp, twoObjComp, eId, twoObjId, EnrichedCategory.id] <;>
            monoidal) }

/-- On the bowtie poset, every mark lies in a stage (`t₀` and `t₁`), yet `StageUpperBounds`
has two distinct connected components, and with the non-epimorphic attachment
`arrowToArrowPlus : [1] ⟶ [1] ⨿ [0]`, `localizedCocone` fails to be a colimit cocone. -/
example [HasPushouts (EnrichedCat.{0, 1, 0} V)] :
    (∀ w, ∃ a, bowtieFiltration.MemStage bowtieMark a w) ∧
    (CategoryTheory.ConnectedComponents.mk
        (⟨Bowtie.t0, bowtie_mem_t0⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) ≠
      CategoryTheory.ConnectedComponents.mk
        (⟨Bowtie.t1, bowtie_mem_t1⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit)) ∧
    IsEmpty (IsColimit (bowtieFiltration.localizedCocone arrowToArrowPlus bowtieMark)) := by
  have hneq :
      CategoryTheory.ConnectedComponents.mk
          (⟨Bowtie.t0, bowtie_mem_t0⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) ≠
        CategoryTheory.ConnectedComponents.mk
          (⟨Bowtie.t1, bowtie_mem_t1⟩ : bowtieFiltration.StageUpperBounds bowtieMark PUnit.unit) := by
    intro heq
    have hz := Quotient.exact heq
    have h01 := bowtie_upperBounds_discrete _ _ hz
    exact Bowtie.noConfusion h01
  have hcomp0 : arrowToArrowPlus ≫ extToTwoObj .zero = bowtieMark PUnit.unit ≫ 𝟙 _ := by
    rw [Category.comp_id]
    refine WalkingArrow.ext (𝟙_ V) rfl rfl ?_
    change (𝟙 _ ≫ (0 : 𝟙_ V ⟶ ⊥_ V)) ≫ 𝟙 _ = 0
    simp
  have hcomp1 : arrowToArrowPlus ≫ extToTwoObj .one = bowtieMark PUnit.unit ≫ 𝟙 _ := by
    rw [Category.comp_id]
    refine WalkingArrow.ext (𝟙_ V) rfl rfl ?_
    change (𝟙 _ ≫ (0 : 𝟙_ V ⟶ ⊥_ V)) ≫ 𝟙 _ = 0
    simp
  have hdiff : extToTwoObj .one ≠ extToTwoObj .zero := by
    intro heq
    have h := congrArg (fun F : arrowPlusCat ⟶ twoObjCat.{0} V ↦ F.obj ArrowPlusObj.extra) heq
    exact TwoRank.noConfusion h
  refine ⟨fun _ ↦ ⟨.t0, bowtie_mem_t0⟩, hneq,
    bowtieFiltration.isEmpty_isColimit_localizedCocone_of_disconnected arrowToArrowPlus bowtieMark
      ⟨.t0, bowtie_mem_t0⟩ ⟨.t1, bowtie_mem_t1⟩ hneq (𝟙 _) (fun _ ↦ extToTwoObj .zero)
      (fun _ ↦ hcomp0) (extToTwoObj .one) hcomp1 hdiff⟩

end FilteredLocalizationCrossRankExamples
