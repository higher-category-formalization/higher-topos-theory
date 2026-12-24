module

public import HigherToposTheory.Chapter1.ReedyCategory
public import HigherToposTheory.Chapter1.ReedyStrictClosure
public import HigherToposTheory.Chapter1.ReedyFiltrationExistence
public import HigherToposTheory.Chapter1.ReedyLowerSubcategory
public import HigherToposTheory.Chapter1.ReedyFactorizationNerve
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Good filtrations of a Reedy category

This module formalizes [HTT Notation A.2.9.11](
https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=855) (April 9, 2017, printed p. 837,
PDF p. 855): a good filtration `{J_β}_{β < α}` of a Reedy category `J` is an exhaustive
transfinite sequence of full subcategories `J_β ⊆ J` such that each `J_β` is obtained from
`J_{<β} = ⋃_{γ < β} J_γ` by adjoining a single new object `J_β ∉ J_{<β}` whose strict Reedy
predecessors (`J ≺ J_β`) all lie in `J_{<β}`.

We prove:
1. Monotonicity of the filtration (`J_γ ⊆ J_β` for `γ ≤ β`, `J_{<β} ⊆ J_β`), uniqueness of the
   adjoined object `J_β`, the canonical bijection `Set.Iio α ≃ J`, and downward-closure of
   `J_β` and `J_{<β}` under the strict Reedy order `≺` (and one-step relation `≺₀`).
2. Equivalence of the literal transfinite-subcategory definition with the stage-bijection
   encoding `ReedyCategory.GoodFiltration` (used in `ReedyFactorizationNerve` and
   `ReedyStageExtensionEquivalence`), as well as with `HTT Remark A.2.9.12`
   (`wellFounded_reedyStep_iff_exists_ordinalStages`): a good filtration exists if and only if
   the strict Reedy step `≺₀` is well-founded, and in particular every Reedy category admits a
   good filtration.
3. Direct specialization of `HTT Remark A.2.9.13`: every stage `J_β` and earlier stage `J_{<β}`
   of a good filtration inherits the orthogonal factorization system of `J`.
-/

public section

namespace HigherToposTheory
namespace ReedyGoodFiltrations

open CategoryTheory

universe u v

/-- A good filtration `{J_β}_{β < α}` of `J` with respect to morphism classes `(left, right)`,
following [HTT Notation A.2.9.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=855):
a transfinite sequence of full subcategories `J_β ⊆ J` indexed by ordinals `β < α` satisfying:
- (a) exhaustiveness: every object of `J` belongs to `J_β` for all sufficiently large `β < α`;
- (b) single-object adjunction: for each `β < α`, `J_β` is obtained from
  `J_{<β} = ⋃_{γ < β} J_γ` by adjoining a single new object `j ∉ J_{<β}` such that every
  object `X` with `X ≺ j` belongs to `J_{<β}`. -/
structure GoodFiltration {J : Type u} [Category.{v} J]
    (left right : MorphismProperty J) where
  /-- The ordinal length `α` indexing the transfinite sequence `{J_β}_{β < α}`. -/
  length : Ordinal.{u}
  /-- The object property spanning the full subcategory `J_β ⊆ J` for each `β < α`. -/
  stage : Set.Iio length → ObjectProperty J
  /-- Clause (a): every object of `J` belongs to `J_β` for all sufficiently large `β < α`. -/
  exhaustive : ∀ X : J, ∃ β₀ : Set.Iio length, ∀ β : Set.Iio length, β₀ ≤ β → stage β X
  /-- Clause (b): each `J_β` is obtained from `J_{<β} = ⋃_{γ < β} J_γ` by adjoining a single
  new object `j ∉ J_{<β}` whose strict Reedy predecessors all belong to `J_{<β}`. -/
  step : ∀ β : Set.Iio length,
    ∃ j : J,
      (¬ ∃ γ : Set.Iio length, γ < β ∧ stage γ j) ∧
      (∀ X : J, stage β X ↔ (∃ γ : Set.Iio length, γ < β ∧ stage γ X) ∨ X = j) ∧
      (∀ X : J, reedyStrictClosure left right X j →
        ∃ γ : Set.Iio length, γ < β ∧ stage γ X)

namespace GoodFiltration

variable {J : Type u} [Category.{v} J] {left right : MorphismProperty J}

/-- The union `J_{<β} = ⋃_{γ < β} J_γ` of all stages strictly preceding `β`. -/
@[expose] def earlier (F : GoodFiltration left right) (β : Set.Iio F.length) : ObjectProperty J :=
  fun X ↦ ∃ γ : Set.Iio F.length, γ < β ∧ F.stage γ X

/-- The full subcategory `J_β ⊆ J` at stage `β < α`. -/
abbrev stageCat (F : GoodFiltration left right) (β : Set.Iio F.length) :=
  (F.stage β).FullSubcategory

/-- The full subcategory `J_{<β} ⊆ J` strictly before stage `β < α`. -/
abbrev earlierCat (F : GoodFiltration left right) (β : Set.Iio F.length) :=
  (F.earlier β).FullSubcategory

/-- `J_{<β}` is the lattice supremum (union) of `{J_γ}_{γ < β}` in `ObjectProperty J`. -/
theorem earlier_eq_iSup (F : GoodFiltration left right) (β : Set.Iio F.length) :
    F.earlier β = ⨆ (γ : Set.Iio F.length) (_ : γ < β), F.stage γ := by
  ext X
  simp [earlier]

/-- The unique new object `J_β` adjoined at stage `β < α`. -/
@[expose] noncomputable def adjoined (F : GoodFiltration left right) (β : Set.Iio F.length) : J :=
  Classical.choose (F.step β)

theorem adjoined_not_mem_earlier (F : GoodFiltration left right) (β : Set.Iio F.length) :
    ¬ F.earlier β (F.adjoined β) :=
  (Classical.choose_spec (F.step β)).1

theorem mem_stage_iff (F : GoodFiltration left right) (β : Set.Iio F.length) (X : J) :
    F.stage β X ↔ F.earlier β X ∨ X = F.adjoined β :=
  (Classical.choose_spec (F.step β)).2.1 X

theorem mem_earlier_of_reedyStrictClosure_adjoined (F : GoodFiltration left right)
    (β : Set.Iio F.length) {X : J} (h : reedyStrictClosure left right X (F.adjoined β)) :
    F.earlier β X :=
  (Classical.choose_spec (F.step β)).2.2 X h

theorem adjoined_mem_stage (F : GoodFiltration left right) (β : Set.Iio F.length) :
    F.stage β (F.adjoined β) :=
  (F.mem_stage_iff β (F.adjoined β)).2 (Or.inr rfl)

/-- The adjoined object `J_β` is uniquely determined by `J_β = J_{<β} ∪ {j}` with `j ∉ J_{<β}`. -/
theorem adjoined_unique (F : GoodFiltration left right) (β : Set.Iio F.length) {j : J}
    (hnot : ¬ F.earlier β j) (hmem : ∀ X : J, F.stage β X ↔ F.earlier β X ∨ X = j) :
    j = F.adjoined β := by
  have hj : F.stage β j := (hmem j).2 (Or.inr rfl)
  exact ((F.mem_stage_iff β j).1 hj).resolve_left hnot

/-- At every stage `β < α`, there is a unique object of `J_β` not belonging to `J_{<β}`. -/
theorem existsUnique_adjoined (F : GoodFiltration left right) (β : Set.Iio F.length) :
    ∃! j : J, F.stage β j ∧ ¬ F.earlier β j := by
  refine ⟨F.adjoined β, ⟨F.adjoined_mem_stage β, F.adjoined_not_mem_earlier β⟩, ?_⟩
  rintro j ⟨hj, hnot⟩
  exact ((F.mem_stage_iff β j).1 hj).resolve_left hnot

/-- `J_{<β} ⊆ J_β` for every `β < α`. -/
theorem earlier_le_stage (F : GoodFiltration left right) (β : Set.Iio F.length) :
    F.earlier β ≤ F.stage β :=
  fun X hX ↦ (F.mem_stage_iff β X).2 (Or.inl hX)

/-- `J_γ ⊆ J_{<β}` whenever `γ < β`. -/
theorem stage_le_earlier (F : GoodFiltration left right) {γ β : Set.Iio F.length} (h : γ < β) :
    F.stage γ ≤ F.earlier β :=
  fun _ hX ↦ ⟨γ, h, hX⟩

/-- Monotonicity of the filtration: `J_γ ⊆ J_β` whenever `γ ≤ β`. -/
theorem stage_mono (F : GoodFiltration left right) {γ β : Set.Iio F.length} (h : γ ≤ β) :
    F.stage γ ≤ F.stage β := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (F.stage_le_earlier hlt).trans (F.earlier_le_stage β)

/-- Monotonicity of the earlier stages: `J_{<γ} ⊆ J_{<β}` whenever `γ ≤ β`. -/
theorem earlier_mono (F : GoodFiltration left right) {γ β : Set.Iio F.length} (h : γ ≤ β) :
    F.earlier γ ≤ F.earlier β :=
  fun _ ⟨δ, hδ, hX⟩ ↦ ⟨δ, lt_of_lt_of_le hδ h, hX⟩

/-- The canonical inclusion functor `J_{<β} ⥤ J_β`. -/
@[expose] def earlierToStage (F : GoodFiltration left right) (β : Set.Iio F.length) :
    F.earlierCat β ⥤ F.stageCat β :=
  ObjectProperty.ιOfLE (F.earlier_le_stage β)

/-- The canonical inclusion functor `J_γ ⥤ J_β` for `γ ≤ β`. -/
@[expose] def stageTransition (F : GoodFiltration left right) {γ β : Set.Iio F.length}
    (h : γ ≤ β) : F.stageCat γ ⥤ F.stageCat β :=
  ObjectProperty.ιOfLE (F.stage_mono h)

/-- Every object of `J` appears in some stage `J_β`. -/
theorem exists_mem_stage (F : GoodFiltration left right) (X : J) :
    ∃ β : Set.Iio F.length, F.stage β X := by
  obtain ⟨β₀, hβ₀⟩ := F.exhaustive X
  exact ⟨β₀, hβ₀ β₀ le_rfl⟩

/-- Distinct stages adjoin distinct objects of `J`. -/
theorem adjoined_injective (F : GoodFiltration left right) :
    Function.Injective F.adjoined := by
  intro γ β h
  rcases lt_trichotomy γ β with hlt | rfl | hgt
  · exfalso
    apply F.adjoined_not_mem_earlier β
    rw [← h]
    exact F.stage_le_earlier hlt _ (F.adjoined_mem_stage γ)
  · rfl
  · exfalso
    apply F.adjoined_not_mem_earlier γ
    rw [h]
    exact F.stage_le_earlier hgt _ (F.adjoined_mem_stage β)

/-- Every object of `J` is adjoined at its least stage `β < α`. -/
theorem adjoined_surjective (F : GoodFiltration left right) :
    Function.Surjective F.adjoined := by
  intro X
  have hne : { β : Set.Iio F.length | F.stage β X }.Nonempty := F.exists_mem_stage X
  obtain ⟨β, hβ, hmin⟩ := WellFounded.has_min wellFounded_lt _ hne
  refine ⟨β, ?_⟩
  have hnot : ¬ F.earlier β X := by
    rintro ⟨γ, hγ, hXγ⟩
    exact hmin γ hXγ hγ
  exact (((F.mem_stage_iff β X).1 hβ).resolve_left hnot).symm

/-- The canonical bijection between ordinal stages `β < α` and objects of `J`, sending `β` to
the newly adjoined object `J_β`. -/
@[expose] noncomputable def adjoinedEquiv (F : GoodFiltration left right) :
    Set.Iio F.length ≃ J :=
  Equiv.ofBijective F.adjoined ⟨F.adjoined_injective, F.adjoined_surjective⟩

@[simp]
theorem adjoinedEquiv_apply (F : GoodFiltration left right) (β : Set.Iio F.length) :
    F.adjoinedEquiv β = F.adjoined β := rfl

/-- The inverse bijection assigning to each object `X : J` the unique ordinal stage `β < α`
at which `X` is adjoined. -/
@[expose] noncomputable def stageIndex (F : GoodFiltration left right) :
    J ≃ Set.Iio F.length :=
  F.adjoinedEquiv.symm

@[simp]
theorem stageIndex_adjoined (F : GoodFiltration left right) (β : Set.Iio F.length) :
    F.stageIndex (F.adjoined β) = β :=
  F.adjoinedEquiv.symm_apply_apply β

@[simp]
theorem adjoined_stageIndex (F : GoodFiltration left right) (X : J) :
    F.adjoined (F.stageIndex X) = X :=
  F.adjoinedEquiv.apply_symm_apply X

/-- An object `X` belongs to `J_β` if and only if its stage index is `≤ β`. -/
theorem mem_stage_iff_stageIndex_le (F : GoodFiltration left right)
    (β : Set.Iio F.length) (X : J) :
    F.stage β X ↔ F.stageIndex X ≤ β := by
  constructor
  · intro hX
    by_contra hnot
    have hlt : β < F.stageIndex X := lt_of_not_ge hnot
    have hear : F.earlier (F.stageIndex X) (F.adjoined (F.stageIndex X)) := by
      rw [F.adjoined_stageIndex X]
      exact ⟨β, hlt, hX⟩
    exact F.adjoined_not_mem_earlier (F.stageIndex X) hear
  · intro hle
    have hself : F.stage (F.stageIndex X) X := by
      simpa only [F.adjoined_stageIndex X] using F.adjoined_mem_stage (F.stageIndex X)
    exact F.stage_mono hle X hself

/-- An object `X` belongs to `J_{<β}` if and only if its stage index is strictly less than `β`. -/
theorem mem_earlier_iff_stageIndex_lt (F : GoodFiltration left right)
    (β : Set.Iio F.length) (X : J) :
    F.earlier β X ↔ F.stageIndex X < β := by
  constructor
  · rintro ⟨γ, hγ, hX⟩
    exact lt_of_le_of_lt ((F.mem_stage_iff_stageIndex_le γ X).1 hX) hγ
  · intro hlt
    exact ⟨F.stageIndex X, hlt, (F.mem_stage_iff_stageIndex_le (F.stageIndex X) X).2 le_rfl⟩

/-- The stage index strictly increases along the strict Reedy order `≺`. -/
theorem stageIndex_strictMono (F : GoodFiltration left right) {X Y : J}
    (h : reedyStrictClosure left right X Y) :
    (F.stageIndex X).val < (F.stageIndex Y).val := by
  have h' : reedyStrictClosure left right X (F.adjoined (F.stageIndex Y)) := by
    simpa only [F.adjoined_stageIndex Y] using h
  have hear : F.earlier (F.stageIndex Y) X :=
    F.mem_earlier_of_reedyStrictClosure_adjoined (F.stageIndex Y) h'
  exact (F.mem_earlier_iff_stageIndex_lt (F.stageIndex Y) X).1 hear

/-- If `X ≺ Y` and `Y ∈ J_β`, then `X` already belongs to the strictly earlier stage `J_{<β}`. -/
theorem mem_earlier_of_reedyStrictClosure (F : GoodFiltration left right)
    {β : Set.Iio F.length} {X Y : J}
    (hXY : reedyStrictClosure left right X Y) (hY : F.stage β Y) :
    F.earlier β X := by
  rw [F.mem_earlier_iff_stageIndex_lt]
  exact lt_of_lt_of_le (F.stageIndex_strictMono hXY) ((F.mem_stage_iff_stageIndex_le β Y).1 hY)

/-- Every stage `J_β` is downward-closed under the strict Reedy order `≺`. -/
theorem stage_downward_closed (F : GoodFiltration left right)
    {β : Set.Iio F.length} {X Y : J}
    (hXY : reedyStrictClosure left right X Y) (hY : F.stage β Y) :
    F.stage β X :=
  F.earlier_le_stage β X (F.mem_earlier_of_reedyStrictClosure hXY hY)

/-- Every earlier stage `J_{<β}` is downward-closed under the strict Reedy order `≺`. -/
theorem earlier_downward_closed (F : GoodFiltration left right)
    {β : Set.Iio F.length} {X Y : J}
    (hXY : reedyStrictClosure left right X Y) (hY : F.earlier β Y) :
    F.earlier β X :=
  F.mem_earlier_of_reedyStrictClosure hXY (F.earlier_le_stage β Y hY)

/-- Every stage `J_β` is downward-closed under the one-step strict Reedy relation `≺₀`. -/
theorem stage_downward_closed_step (F : GoodFiltration left right)
    {β : Set.Iio F.length} {X Y : J}
    (hXY : reedyStep left right X Y) (hY : F.stage β Y) :
    F.stage β X :=
  F.stage_downward_closed (.single hXY) hY

/-- Every earlier stage `J_{<β}` is downward-closed under the one-step strict Reedy relation `≺₀`. -/
theorem earlier_downward_closed_step (F : GoodFiltration left right)
    {β : Set.Iio F.length} {X Y : J}
    (hXY : reedyStep left right X Y) (hY : F.earlier β Y) :
    F.earlier β X :=
  F.earlier_downward_closed (.single hXY) hY

/-- Existence of a good filtration implies well-foundedness of the strict Reedy step `≺₀`. -/
theorem wellFounded_reedyStep (F : GoodFiltration left right) :
    WellFounded (reedyStep left right) :=
  Subrelation.wf (fun h ↦ F.stageIndex_strictMono (.single h))
    (InvImage.wf (fun X ↦ (F.stageIndex X).val) Ordinal.lt_wf)

/-- Existence of a good filtration implies well-foundedness of the strict Reedy order `≺`. -/
theorem wellFounded_reedyStrictClosure (F : GoodFiltration left right) :
    WellFounded (reedyStrictClosure left right) :=
  F.wellFounded_reedyStep.transGen

/-- Two good filtrations with the same ordinal length and the same stage predicates are equal. -/
theorem ext {F₁ F₂ : GoodFiltration left right}
    (hlen : F₁.length = F₂.length)
    (hstage : ∀ (β₁ : Set.Iio F₁.length) (β₂ : Set.Iio F₂.length),
      β₁.val = β₂.val → F₁.stage β₁ = F₂.stage β₂) :
    F₁ = F₂ := by
  cases F₁ with
  | mk l₁ s₁ e₁ st₁ =>
    cases F₂ with
    | mk l₂ s₂ e₂ st₂ =>
      dsimp only at hlen hstage
      subst hlen
      have hs : s₁ = s₂ := funext fun β ↦ hstage β β rfl
      subst hs
      rfl

/-! ## Equivalent presentations and constructors -/

/-- Under clause (b), simple exhaustiveness (`∀ X, ∃ β < α, X ∈ J_β`) already implies
monotonicity and therefore literal clause (a) (`∀ X, ∃ β₀ < α, ∀ β ≥ β₀, X ∈ J_β`). -/
@[expose] def mkOfExists (length : Ordinal.{u}) (stage : Set.Iio length → ObjectProperty J)
    (hExists : ∀ X : J, ∃ β : Set.Iio length, stage β X)
    (hStep : ∀ β : Set.Iio length,
      ∃ j : J,
        (¬ ∃ γ : Set.Iio length, γ < β ∧ stage γ j) ∧
        (∀ X : J, stage β X ↔ (∃ γ : Set.Iio length, γ < β ∧ stage γ X) ∨ X = j) ∧
        (∀ X : J, reedyStrictClosure left right X j →
          ∃ γ : Set.Iio length, γ < β ∧ stage γ X)) :
    GoodFiltration left right where
  length := length
  stage := stage
  exhaustive := by
    intro X
    obtain ⟨β₀, hβ₀⟩ := hExists X
    refine ⟨β₀, fun β hle ↦ ?_⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hβ₀
    · obtain ⟨j, _, hiff, _⟩ := hStep β
      exact (hiff X).2 (Or.inl ⟨β₀, hlt, hβ₀⟩)
  step := hStep

/-- Under clause (b) stated only for the one-step relation `≺₀` (`reedyStep`), every stage is
automatically downward-closed under `≺`, so the full transitive-closure condition of Notation
A.2.9.11 follows by transfinite induction. -/
@[expose] def mkOfOneStep (length : Ordinal.{u}) (stage : Set.Iio length → ObjectProperty J)
    (hExists : ∀ X : J, ∃ β : Set.Iio length, stage β X)
    (hOneStep : ∀ β : Set.Iio length,
      ∃ j : J,
        (¬ ∃ γ : Set.Iio length, γ < β ∧ stage γ j) ∧
        (∀ X : J, stage β X ↔ (∃ γ : Set.Iio length, γ < β ∧ stage γ X) ∨ X = j) ∧
        (∀ X : J, reedyStep left right X j →
          ∃ γ : Set.Iio length, γ < β ∧ stage γ X)) :
    GoodFiltration left right := by
  have hDownStep : ∀ (β : Set.Iio length) ⦃X Y : J⦄,
      reedyStep left right X Y → stage β Y → stage β X := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro X Y hXY hY
      obtain ⟨j, _, hiff, hpred⟩ := hOneStep β
      rcases (hiff Y).1 hY with ⟨γ, hγ, hYγ⟩ | rfl
      · exact (hiff X).2 (Or.inl ⟨γ, hγ, ih γ hγ hXY hYγ⟩)
      · exact (hiff X).2 (Or.inl (hpred X hXY))
  have hDownEarlier : ∀ (β : Set.Iio length) ⦃X Y : J⦄,
      reedyStrictClosure left right X Y →
      (∃ γ : Set.Iio length, γ < β ∧ stage γ Y) →
      (∃ γ : Set.Iio length, γ < β ∧ stage γ X) := by
    intro β X Y hXY
    induction hXY with
    | single h =>
      rintro ⟨γ, hγ, hY⟩
      exact ⟨γ, hγ, hDownStep γ h hY⟩
    | tail _ hstep ih =>
      rintro ⟨γ, hγ, hZ⟩
      exact ih ⟨γ, hγ, hDownStep γ hstep hZ⟩
  refine mkOfExists length stage hExists fun β ↦ ?_
  obtain ⟨j, hnot, hiff, hpred⟩ := hOneStep β
  refine ⟨j, hnot, hiff, fun X hXj ↦ ?_⟩
  cases hXj with
  | single h => exact hpred X h
  | tail hXZ hZj => exact hDownEarlier β hXZ (hpred _ hZj)

/-- Construct a literal HTT Notation A.2.9.11 `GoodFiltration` from the ordinal stage
enumeration of `ReedyFiltrationExistence` (`HTT Remark A.2.9.12`). -/
@[expose] def ofOrdinalStages (length : Ordinal.{u}) (stageEquiv : J ≃ Set.Iio length)
    (hStrict : ∀ ⦃a b : J⦄, reedyStrictClosure left right a b →
      (stageEquiv a).val < (stageEquiv b).val) :
    GoodFiltration left right where
  length := length
  stage := fun β X ↦ stageEquiv X ≤ β
  exhaustive := fun X ↦ ⟨stageEquiv X, fun _ hle ↦ hle⟩
  step := fun β ↦ by
    refine ⟨stageEquiv.symm β, ?_, ?_, ?_⟩
    · rw [ordinalStages_earlier_iff, stageEquiv.apply_symm_apply]
      exact lt_irrefl β
    · intro X
      rw [ordinalStages_earlier_iff, le_iff_lt_or_eq]
      exact or_congr_right
        ⟨fun h ↦ stageEquiv.injective (h.trans (stageEquiv.apply_symm_apply β).symm),
          fun h ↦ (congrArg stageEquiv h).trans (stageEquiv.apply_symm_apply β)⟩
    · intro X hX
      rw [ordinalStages_earlier_iff]
      change (stageEquiv X).val < β.val
      have hlt := hStrict hX
      simpa only [Equiv.apply_symm_apply] using hlt

@[simp]
theorem ofOrdinalStages_length (length : Ordinal.{u}) (stageEquiv : J ≃ Set.Iio length)
    (hStrict : ∀ ⦃a b : J⦄, reedyStrictClosure left right a b →
      (stageEquiv a).val < (stageEquiv b).val) :
    (ofOrdinalStages length stageEquiv hStrict).length = length := rfl

@[simp]
theorem ofOrdinalStages_stage (length : Ordinal.{u}) (stageEquiv : J ≃ Set.Iio length)
    (hStrict : ∀ ⦃a b : J⦄, reedyStrictClosure left right a b →
      (stageEquiv a).val < (stageEquiv b).val)
    (β : Set.Iio length) (X : J) :
    (ofOrdinalStages length stageEquiv hStrict).stage β X ↔ stageEquiv X ≤ β := Iff.rfl

theorem ofOrdinalStages_earlier_iff (length : Ordinal.{u}) (stageEquiv : J ≃ Set.Iio length)
    (hStrict : ∀ ⦃a b : J⦄, reedyStrictClosure left right a b →
      (stageEquiv a).val < (stageEquiv b).val)
    (β : Set.Iio length) (X : J) :
    (ofOrdinalStages length stageEquiv hStrict).earlier β X ↔ stageEquiv X < β :=
  ordinalStages_earlier_iff stageEquiv X β

theorem ofOrdinalStages_adjoined (length : Ordinal.{u}) (stageEquiv : J ≃ Set.Iio length)
    (hStrict : ∀ ⦃a b : J⦄, reedyStrictClosure left right a b →
      (stageEquiv a).val < (stageEquiv b).val)
    (β : Set.Iio length) :
    (ofOrdinalStages length stageEquiv hStrict).adjoined β = stageEquiv.symm β := by
  symm
  apply (ofOrdinalStages length stageEquiv hStrict).adjoined_unique β
  · rw [ofOrdinalStages_earlier_iff, stageEquiv.apply_symm_apply]
    exact lt_irrefl β
  · intro X
    rw [ofOrdinalStages_stage, ofOrdinalStages_earlier_iff, le_iff_lt_or_eq]
    exact or_congr_right
      ⟨fun h ↦ stageEquiv.injective (h.trans (stageEquiv.apply_symm_apply β).symm),
        fun h ↦ (congrArg stageEquiv h).trans (stageEquiv.apply_symm_apply β)⟩

theorem ofOrdinalStages_stageIndex (length : Ordinal.{u}) (stageEquiv : J ≃ Set.Iio length)
    (hStrict : ∀ ⦃a b : J⦄, reedyStrictClosure left right a b →
      (stageEquiv a).val < (stageEquiv b).val)
    (X : J) :
    (ofOrdinalStages length stageEquiv hStrict).stageIndex X = stageEquiv X := by
  apply (ofOrdinalStages length stageEquiv hStrict).adjoined_injective
  rw [adjoined_stageIndex, ofOrdinalStages_adjoined, stageEquiv.symm_apply_apply]

end GoodFiltration

/-! ## Connection to HTT Remark A.2.9.12, `ReedyCategory.GoodFiltration`, and Remark A.2.9.13 -/

section Equivalences

variable {J : Type u} [Category.{v} J]

/-- **HTT Remark A.2.9.12** directly for literal Notation A.2.9.11 good filtrations:
the strict Reedy step `≺₀` is well-founded if and only if there exists a good filtration
`{J_β}_{β < α}` of `J` with respect to `(left, right)`. -/
theorem wellFounded_reedyStep_iff_nonempty_goodFiltration
    (left right : MorphismProperty J) :
    WellFounded (reedyStep left right) ↔ Nonempty (GoodFiltration left right) := by
  rw [wellFounded_reedyStep_iff_exists_ordinalStages]
  constructor
  · rintro ⟨length, stage, hstage⟩
    exact ⟨GoodFiltration.ofOrdinalStages length stage hstage⟩
  · rintro ⟨F⟩
    exact ⟨F.length, F.stageIndex, fun _ _ h ↦ F.stageIndex_strictMono h⟩

/-- Every Reedy category admits a good filtration (HTT Notation A.2.9.11 / Remark A.2.9.12). -/
theorem exists_goodFiltration (R : ReedyCategory J) :
    Nonempty (GoodFiltration R.left R.right) :=
  (wellFounded_reedyStep_iff_nonempty_goodFiltration R.left R.right).1 R.wellFounded_step

/-- Convert a literal HTT Notation A.2.9.11 `GoodFiltration` into the stage-bijection encoding
`ReedyCategory.GoodFiltration` used in `ReedyFactorizationNerve` and
`ReedyStageExtensionEquivalence`. -/
@[expose] noncomputable def toReedyCategoryGoodFiltration (R : ReedyCategory J)
    (F : GoodFiltration R.left R.right) : R.GoodFiltration where
  length := F.length
  stage := F.stageIndex
  strictMono := fun _ _ h ↦ F.stageIndex_strictMono h

/-- Convert a `ReedyCategory.GoodFiltration` into a literal HTT Notation A.2.9.11
`GoodFiltration`. -/
@[expose] def ofReedyCategoryGoodFiltration (R : ReedyCategory J)
    (G : R.GoodFiltration) : GoodFiltration R.left R.right :=
  GoodFiltration.ofOrdinalStages G.length G.stage G.strictMono

theorem ofReedyCategoryGoodFiltration_toReedyCategoryGoodFiltration (R : ReedyCategory J)
    (F : GoodFiltration R.left R.right) :
    ofReedyCategoryGoodFiltration R (toReedyCategoryGoodFiltration R F) = F := by
  refine GoodFiltration.ext rfl fun β₁ β₂ hβ ↦ ?_
  have hEq : β₁ = β₂ := Subtype.ext hβ
  subst hEq
  ext X
  exact (F.mem_stage_iff_stageIndex_le β₁ X).symm

theorem toReedyCategoryGoodFiltration_ofReedyCategoryGoodFiltration (R : ReedyCategory J)
    (G : R.GoodFiltration) :
    toReedyCategoryGoodFiltration R (ofReedyCategoryGoodFiltration R G) = G := by
  cases G with
  | mk length stage strictMono =>
    dsimp only [toReedyCategoryGoodFiltration, ofReedyCategoryGoodFiltration]
    congr 1
    ext X
    exact congrArg Subtype.val
      (GoodFiltration.ofOrdinalStages_stageIndex length stage strictMono X)

/-- The canonical bijection between literal HTT Notation A.2.9.11 good filtrations
(`{J_β}_{β < α}` as full subcategories satisfying clauses (a) and (b)) and the stage-bijection
presentation `ReedyCategory.GoodFiltration`. -/
@[expose] noncomputable def goodFiltrationEquiv (R : ReedyCategory J) :
    GoodFiltration R.left R.right ≃ R.GoodFiltration where
  toFun := toReedyCategoryGoodFiltration R
  invFun := ofReedyCategoryGoodFiltration R
  left_inv := ofReedyCategoryGoodFiltration_toReedyCategoryGoodFiltration R
  right_inv := toReedyCategoryGoodFiltration_ofReedyCategoryGoodFiltration R

theorem toReedyCategoryGoodFiltration_atStage (R : ReedyCategory J)
    (F : GoodFiltration R.left R.right) (β : Set.Iio F.length) :
    (toReedyCategoryGoodFiltration R F).atStage β = F.stage β := by
  ext X
  exact (F.mem_stage_iff_stageIndex_le β X).symm

theorem toReedyCategoryGoodFiltration_earlier (R : ReedyCategory J)
    (F : GoodFiltration R.left R.right) (β : Set.Iio F.length) :
    (toReedyCategoryGoodFiltration R F).earlier β = F.earlier β := by
  ext X
  exact (F.mem_earlier_iff_stageIndex_lt β X).symm

theorem toReedyCategoryGoodFiltration_adjoined (R : ReedyCategory J)
    (F : GoodFiltration R.left R.right) (β : Set.Iio F.length) :
    (toReedyCategoryGoodFiltration R F).adjoined β = F.adjoined β := rfl

/-- **HTT Remark A.2.9.13** directly on a literal Notation A.2.9.11 good filtration:
every stage `J_β` inherits the orthogonal factorization system of `R`. -/
theorem GoodFiltration.orthogonalFactorizationSystem_stage (R : ReedyCategory J)
    (F : GoodFiltration R.left R.right) (β : Set.Iio F.length) :
    IsOrthogonalFactorizationSystem
      (R.left.inverseImage (F.stage β).ι) (R.right.inverseImage (F.stage β).ι) :=
  R.orthogonalFactorizationSystem_fullSubcategory (F.stage β)
    (fun _ _ hXY hY ↦ F.stage_downward_closed_step hXY hY)

/-- Every earlier stage `J_{<β}` of a literal good filtration inherits the orthogonal
factorization system of `R`. -/
theorem GoodFiltration.orthogonalFactorizationSystem_earlier (R : ReedyCategory J)
    (F : GoodFiltration R.left R.right) (β : Set.Iio F.length) :
    IsOrthogonalFactorizationSystem
      (R.left.inverseImage (F.earlier β).ι) (R.right.inverseImage (F.earlier β).ι) :=
  R.orthogonalFactorizationSystem_fullSubcategory (F.earlier β)
    (fun _ _ hXY hY ↦ F.earlier_downward_closed_step hXY hY)

end Equivalences

end ReedyGoodFiltrations
end HigherToposTheory
