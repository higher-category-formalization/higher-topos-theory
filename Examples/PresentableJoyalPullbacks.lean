/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
public import HigherToposTheory.Chapter5.PresentableJoyalPullbacks
public import HigherToposTheory.Chapter5.PresentablePosets
public import HigherToposTheory.Chapter5.PresheafPresentability

/-!
# Moving examples for presentability under Joyal homotopy pullbacks (HTT Proposition 5.5.3.12)

Two concrete, non-constant examples exercising the unconditional theorems of
`Chapter5/PresentableJoyalPullbacks` across both `SSet.{u + 1}` and `SSet.{0}`:

1. **Composable pairs of morphisms of spaces (`Fun(Δ¹, S) ×_S Fun(Δ¹, S)`):**
   Over the non-trivial base `Y = spaces.{u}`, the arrow category `Fun(Δ¹, spaces.{u})` is
   presentable (HTT Proposition 5.5.3.6), evaluation at `1 : Δ¹` (`arrowEvaluation (stdSimplex.δ 0)`)
   is a categorical fibration preserving small colimits, and evaluation at `0 : Δ¹`
   (`arrowEvaluation (stdSimplex.δ 1)`) preserves small colimits. Unconditionally:
   - the strict pullback `composableSpaceArrows.{u}` is a presentable quasicategory in all three
     presentability presentations (`IsPresentableQuasicategory`, `IsIndPresentableQuasicategory`,
     and literal HTT Definitions 5.4.2.1 and 5.5.0.1 `IsIndAccessible ∧ AdmitsSmallColimits`),
   - both projections preserve `u`-small colimits,
   - the non-constant diagonal `spaces.{u} ⟶ composableSpaceArrows.{u}` sending a space `X` to the
     composable pair `(id_X, id_X)` preserves `u`-small colimits via the Hub #3053 projection test,
   - and the Joyal model-category form `IsJoyalHomotopyPullback.presentable` applies directly to
     the pullback square.

2. **Small ambient presentability and positive/negative Hub #3053 tests on
   `nerve Bool ×_{nerve PUnit} nerve Bool` in `SSet.{0}`:**
   For the Joyal homotopy pullback of two copies of the presentable complete lattice `nerve Bool`
   over `nerve PUnit` in `SSet.{0}`:
   - `boolSquare` is unconditionally presentable (`IsPresentableQuasicategory.{0, 0}`);
   - the diagonal `b ↦ (b, b)` preserves all small colimits;
   - the functor `b ↦ (b, true)` has first projection `𝟙 (nerve Bool)` (which preserves all small
     colimits) and second projection `const true` (which fails to preserve the empty colimit
     `⊥ = false`), so by the Hub #3053 criterion it does *not* preserve small colimits.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PresentableJoyalPullbacks

noncomputable section

/-! ### Example 1: Composable pairs of morphisms of spaces `Fun(Δ¹, S) ×_S Fun(Δ¹, S)` -/

private theorem small_stdSimplex (n : ℕ) : FunctorToTypes.Small.{u} (Δ[n] : SSet.{u + 1}) := by
  intro d
  let : Finite ((Δ[n] : SSet.{u + 1}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-- Evaluation `Fun(Δ¹, spaces) ⟶ spaces` at a vertex `v : Δ⁰ ⟶ Δ¹` is a categorical fibration. -/
theorem categoricalFibrations_arrowEvaluation_spaces (v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :
    SSet.categoricalFibrations (arrowEvaluation v spaces.{u}) := by
  have hmono : Mono v := stdSimplex.isTerminalObj₀.mono_from v
  rw [arrowEvaluation]
  exact SSet.categoricalFibrations.comp_mem _ _
    (SSet.categoricalFibrations_of_quasicategoryIsofibrations
      (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono v spaces.{u}))
    (SSet.categoricalFibrations.of_isIso _)

/-- Evaluation `Fun(Δ¹, spaces) ⟶ spaces` at a vertex preserves all `u`-small colimits (HTT
Corollary 5.1.2.3). -/
theorem preservesSmallColimits_arrowEvaluation_spaces (v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :
    PreservesSmallColimits.{u, u + 1} (arrowEvaluation v spaces.{u}) := by
  intro K _ c hc
  rw [arrowEvaluation_eq_evalAtVertex]
  exact ((isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{u + 1})) (D := spaces.{u})
    c (fun _ ↦ isPresentableQuasicategory_spaces.2 _)).1 hc) (SSet.yonedaEquiv v)

/-- The arrow ∞-category `Fun(Δ¹, spaces)` is presentable (HTT Proposition 5.5.3.6). -/
theorem isPresentableQuasicategory_arrowSpaces :
    IsPresentableQuasicategory.{u, u + 1} ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) :=
  have := small_stdSimplex.{u} 1
  isPresentableQuasicategory_spaces.functorQuasicategory

/-- The strict pullback `Fun(Δ¹, spaces) ×_{spaces} Fun(Δ¹, spaces)` of target evaluation against
source evaluation: composable pairs of morphisms of spaces. -/
abbrev composableSpaceArrows : SSet.{u + 1} :=
  pullback (arrowEvaluation (stdSimplex.δ (0 : Fin 2)) spaces.{u})
    (arrowEvaluation (stdSimplex.δ (1 : Fin 2)) spaces.{u})

/-- `composableSpaceArrows` is unconditionally a quasicategory. -/
theorem quasicategory_composableSpaceArrows : composableSpaceArrows.{u}.Quasicategory :=
  quasicategory_of_isPullback_categoricalFibration (IsPullback.of_hasPullback _ _)
    (categoricalFibrations_arrowEvaluation_spaces _)

/-- `composableSpaceArrows` unconditionally admits all `u`-small colimits. -/
theorem admitsSmallColimits_composableSpaceArrows :
    AdmitsSmallColimits.{u, u + 1} composableSpaceArrows.{u} :=
  admitsSmallColimits_of_isPullback_categoricalFibration (IsPullback.of_hasPullback _ _)
    (categoricalFibrations_arrowEvaluation_spaces _)
    isPresentableQuasicategory_arrowSpaces.2 isPresentableQuasicategory_arrowSpaces.2
    (preservesSmallColimits_arrowEvaluation_spaces _)
    (preservesSmallColimits_arrowEvaluation_spaces _)

/-- Both projections out of `composableSpaceArrows` unconditionally preserve `u`-small colimits. -/
theorem preservesSmallColimits_composableSpaceArrows_projections :
    PreservesSmallColimits.{u, u + 1}
      (pullback.snd (arrowEvaluation (stdSimplex.δ (0 : Fin 2)) spaces.{u})
        (arrowEvaluation (stdSimplex.δ (1 : Fin 2)) spaces.{u})) ∧
    PreservesSmallColimits.{u, u + 1}
      (pullback.fst (arrowEvaluation (stdSimplex.δ (0 : Fin 2)) spaces.{u})
        (arrowEvaluation (stdSimplex.δ (1 : Fin 2)) spaces.{u})) :=
  preservesSmallColimits_projections_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback _ _)
    (categoricalFibrations_arrowEvaluation_spaces _)
    isPresentableQuasicategory_arrowSpaces.2 isPresentableQuasicategory_arrowSpaces.2
    (preservesSmallColimits_arrowEvaluation_spaces _)
    (preservesSmallColimits_arrowEvaluation_spaces _)

/-- The constant-arrow diagonal `spaces ⟶ Fun(Δ¹, spaces)` sending `X` to `id_X`. -/
abbrev spacesArrowDiagonal : spaces.{u} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
  curry (snd (Δ[1] : SSet.{u + 1}) spaces.{u})

private theorem spacesArrowDiagonal_comp_eval (v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :
    spacesArrowDiagonal.{u} ≫ arrowEvaluation v spaces.{u} = 𝟙 spaces.{u} := by
  rw [arrowEvaluation_eq_evalAtVertex, comp_evalAtVertex, uncurry_curry, lift_snd]

/-- The diagonal `spaces ⟶ Fun(Δ¹, spaces)` preserves all `u`-small colimits. -/
theorem preservesSmallColimits_spacesArrowDiagonal :
    PreservesSmallColimits.{u, u + 1} spacesArrowDiagonal.{u} := by
  intro K _ c hc
  refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{u + 1})) (D := spaces.{u})
    (c ≫ spacesArrowDiagonal.{u}) (fun _ ↦ isPresentableQuasicategory_spaces.2 _)).2 fun s ↦ ?_
  have hs : (c ≫ spacesArrowDiagonal.{u}) ≫ evalAtVertex s spaces.{u} = c := by
    rw [Category.assoc, ← Equiv.apply_symm_apply SSet.yonedaEquiv s,
      ← arrowEvaluation_eq_evalAtVertex, spacesArrowDiagonal_comp_eval, Category.comp_id]
  exact (congrArg (IsColimitDiagram (K := K)) hs).mpr hc

/-- The non-constant functor `spaces ⟶ composableSpaceArrows` sending each space `X` to the
composable pair `(id_X, id_X)`. -/
abbrev spacesComposableDiagonal : spaces.{u} ⟶ composableSpaceArrows.{u} :=
  pullback.lift spacesArrowDiagonal.{u} spacesArrowDiagonal.{u} (by
    rw [spacesArrowDiagonal_comp_eval, spacesArrowDiagonal_comp_eval])

/-- By the unconditional Hub #3053 criterion, `spacesComposableDiagonal` preserves all `u`-small
colimits because both of its composites with the pullback projections are `spacesArrowDiagonal`. -/
theorem preservesSmallColimits_spacesComposableDiagonal :
    PreservesSmallColimits.{u, u + 1} spacesComposableDiagonal.{u} := by
  refine (preservesSmallColimits_iff_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback _ _)
    (categoricalFibrations_arrowEvaluation_spaces _)
    isPresentableQuasicategory_arrowSpaces.2 isPresentableQuasicategory_arrowSpaces.2
    (preservesSmallColimits_arrowEvaluation_spaces _)
    (preservesSmallColimits_arrowEvaluation_spaces _)
    spacesComposableDiagonal.{u}).2 ?_
  rw [pullback.lift_snd, pullback.lift_fst]
  exact ⟨preservesSmallColimits_spacesArrowDiagonal, preservesSmallColimits_spacesArrowDiagonal⟩

/-- Unconditional HTT Proposition 5.5.3.12: `composableSpaceArrows` is presentable
(`IsPresentableQuasicategory`). -/
theorem isPresentableQuasicategory_composableSpaceArrows :
    IsPresentableQuasicategory.{u, u + 1} composableSpaceArrows.{u} :=
  isPresentableQuasicategory_of_isPullback_categoricalFibration.{u, u + 1}
    (IsPullback.of_hasPullback _ _)
    (categoricalFibrations_arrowEvaluation_spaces _)
    isPresentableQuasicategory_arrowSpaces isPresentableQuasicategory_arrowSpaces
    isPresentableQuasicategory_spaces
    (preservesSmallColimits_arrowEvaluation_spaces _)
    (preservesSmallColimits_arrowEvaluation_spaces _)

/-- Unconditional HTT Proposition 5.5.3.12 in literal HTT Definitions 5.4.2.1 and 5.5.0.1 form:
`composableSpaceArrows` satisfies `IsIndAccessible ∧ AdmitsSmallColimits`. -/
theorem isIndAccessible_and_admitsSmallColimits_composableSpaceArrows :
    IsIndAccessible.{u} composableSpaceArrows.{u} ∧
      AdmitsSmallColimits.{u, u + 1} composableSpaceArrows.{u} :=
  isIndAccessible_and_admitsSmallColimits_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback _ _)
    (categoricalFibrations_arrowEvaluation_spaces _)
    (isPresentableQuasicategory_iff_isIndAccessible.1 isPresentableQuasicategory_arrowSpaces)
    (isPresentableQuasicategory_iff_isIndAccessible.1 isPresentableQuasicategory_arrowSpaces)
    isIndAccessible_and_admitsSmallColimits_spaces
    (preservesSmallColimits_arrowEvaluation_spaces _)
    (preservesSmallColimits_arrowEvaluation_spaces _)

/-- Unconditional HTT Proposition 5.5.3.12 in the `IsIndPresentableQuasicategory` vocabulary:
`composableSpaceArrows` is Ind-presentable. -/
theorem isIndPresentableQuasicategory_composableSpaceArrows :
    IsIndPresentableQuasicategory.{u, 0} composableSpaceArrows.{u} := by
  let : composableSpaceArrows.{u}.Quasicategory := quasicategory_composableSpaceArrows
  exact ((IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback _ _)
      (categoricalFibrations_arrowEvaluation_spaces _)).indPresentable
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).1
      isPresentableQuasicategory_arrowSpaces)
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).1
      isPresentableQuasicategory_arrowSpaces)
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).1
      isPresentableQuasicategory_spaces)
    (preservesSmallColimits_arrowEvaluation_spaces _)
    (preservesSmallColimits_arrowEvaluation_spaces _)).1

/-- Unconditional Joyal model-category form (`IsJoyalHomotopyPullback.presentable`) exercised on
the pullback square defining `composableSpaceArrows`. -/
theorem isJoyalHomotopyPullback_composableSpaceArrows_presentable :
    IsPresentableQuasicategory.{u, u + 1} composableSpaceArrows.{u} ∧
      PreservesSmallColimits.{u, u + 1}
        (pullback.snd (arrowEvaluation (stdSimplex.δ (0 : Fin 2)) spaces.{u})
          (arrowEvaluation (stdSimplex.δ (1 : Fin 2)) spaces.{u})) ∧
      PreservesSmallColimits.{u, u + 1}
        (pullback.fst (arrowEvaluation (stdSimplex.δ (0 : Fin 2)) spaces.{u})
          (arrowEvaluation (stdSimplex.δ (1 : Fin 2)) spaces.{u})) := by
  let : composableSpaceArrows.{u}.Quasicategory := quasicategory_composableSpaceArrows
  have hsq : IsJoyalHomotopyPullback (IsPullback.of_hasPullback
      (arrowEvaluation (stdSimplex.δ (0 : Fin 2)) spaces.{u})
      (arrowEvaluation (stdSimplex.δ (1 : Fin 2)) spaces.{u})).toCommSq :=
    (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback _).1
      (IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback _ _)
        (categoricalFibrations_arrowEvaluation_spaces _))
  obtain ⟨hP, -, hp', hq'⟩ := IsJoyalHomotopyPullback.presentable.{u, u + 1} hsq
    isPresentableQuasicategory_arrowSpaces isPresentableQuasicategory_arrowSpaces
    isPresentableQuasicategory_spaces
    (preservesSmallColimits_arrowEvaluation_spaces _)
    (preservesSmallColimits_arrowEvaluation_spaces _)
  exact ⟨hP, hp', hq'⟩

/-! ### Example 2: Small ambient presentability and positive/negative Hub #3053 witnesses on
`nerve Bool ×_{nerve PUnit} nerve Bool` -/

/-- The unique functor `nerve Bool ⟶ nerve PUnit`. -/
abbrev boolToUnit : nerve Bool ⟶ nerve PUnit.{1} :=
  SSet.const (ComposableArrows.mk₀ PUnit.unit)

private theorem isPresentableQuasicategory_nerveBool :
    IsPresentableQuasicategory.{0, 0} (nerve Bool) :=
  isPresentableQuasicategory_nerve_completeLattice Bool

private theorem isPresentableQuasicategory_nervePUnit :
    IsPresentableQuasicategory.{0, 0} (nerve PUnit.{1}) :=
  isPresentableQuasicategory_nerve_completeLattice PUnit.{1}

private theorem preservesSmallColimits_boolToUnit :
    PreservesSmallColimits.{0, 0} boolToUnit := by
  intro K _ c _
  refine (isColimitDiagram_nerve_iff (c ≫ boolToUnit)).2 ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

private theorem categoricalFibrations_boolToUnit :
    SSet.categoricalFibrations boolToUnit := by
  let e : nerve PUnit.{1} ≅ ⊤_ SSet.{0} :=
    IsTerminal.uniqueUpToIso (by
      refine Limits.IsTerminal.ofUniqueHom (fun X ↦ SSet.const (ComposableArrows.mk₀ PUnit.unit))
        fun X m ↦ ?_
      ext n x)
      terminalIsTerminal
  have hcomp : boolToUnit ≫ e.hom = terminal.from (nerve Bool) := terminal.hom_ext _ _
  have hfib : SSet.categoricalFibrations (boolToUnit ≫ e.hom) := by
    rw [hcomp]
    exact (SSet.quasicategory_iff_categoricalFibrations_terminal_from (nerve Bool)).1 inferInstance
  have hback : boolToUnit = (boolToUnit ≫ e.hom) ≫ e.inv := by simp
  rw [hback]
  exact SSet.categoricalFibrations.comp_mem _ _ hfib (SSet.categoricalFibrations.of_isIso _)

/-- The strict pullback `nerve Bool ×_{nerve PUnit} nerve Bool`. -/
abbrev boolSquare : SSet.{0} := pullback boolToUnit boolToUnit

/-- Unconditional HTT Proposition 5.5.3.12 in the small ambient universe `SSet.{0}`:
`boolSquare` is presentable (`IsPresentableQuasicategory.{0, 0}`). -/
theorem isPresentableQuasicategory_boolSquare :
    IsPresentableQuasicategory.{0, 0} boolSquare :=
  isPresentableQuasicategory_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback boolToUnit boolToUnit) categoricalFibrations_boolToUnit
    isPresentableQuasicategory_nerveBool isPresentableQuasicategory_nerveBool
    isPresentableQuasicategory_nervePUnit
    preservesSmallColimits_boolToUnit preservesSmallColimits_boolToUnit

/-- Positive test: the diagonal `b ↦ (b, b)` into `boolSquare` preserves all small colimits. -/
abbrev boolDiag : nerve Bool ⟶ boolSquare :=
  pullback.lift (𝟙 (nerve Bool)) (𝟙 (nerve Bool)) rfl

theorem preservesSmallColimits_boolDiag : PreservesSmallColimits.{0, 0} boolDiag := by
  refine (preservesSmallColimits_iff_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback boolToUnit boolToUnit) categoricalFibrations_boolToUnit
    isPresentableQuasicategory_nerveBool.2 isPresentableQuasicategory_nerveBool.2
    preservesSmallColimits_boolToUnit preservesSmallColimits_boolToUnit boolDiag).2 ?_
  rw [pullback.lift_snd, pullback.lift_fst]
  exact ⟨preservesSmallColimits_id _, preservesSmallColimits_id _⟩

/-- Negative test: the functor `b ↦ (b, true)` has first projection `𝟙 (nerve Bool)` (preserving
all small colimits) but second projection `const true` (failing to preserve the empty colimit), so
it does not preserve small colimits. -/
abbrev boolHalfBad : nerve Bool ⟶ boolSquare :=
  pullback.lift (𝟙 (nerve Bool))
    (SSet.const (X := nerve Bool) (Y := nerve Bool) (ComposableArrows.mk₀ true)) (by ext n x)

theorem preservesSmallColimits_boolHalfBad_fst :
    PreservesSmallColimits.{0, 0} (boolHalfBad ≫ pullback.fst boolToUnit boolToUnit) := by
  rw [pullback.lift_fst]
  exact preservesSmallColimits_id _

theorem not_preservesSmallColimits_constTrue :
    ¬ PreservesSmallColimits.{0, 0}
      (SSet.const (X := nerve Bool) (Y := nerve Bool) (ComposableArrows.mk₀ true)) := by
  intro hpres
  let K : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty
  let d : K ⟶ nerve Bool :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ PEmpty.elim x
      naturality := fun _ _ _ ↦ by ext x; exact PEmpty.elim x }
  obtain ⟨c, _, hc⟩ := isPresentableQuasicategory_nerveBool.2 d
  have hcol := (isColimitDiagram_nerve_iff
      (c ≫ SSet.const (X := nerve Bool) (Y := nerve Bool) (ComposableArrows.mk₀ true))).1
    (hpres c hc)
  have hle : rightConeApex
      (c ≫ SSet.const (X := nerve Bool) (Y := nerve Bool) (ComposableArrows.mk₀ true)) ≤ false :=
    hcol.2 fun _ ⟨k, _⟩ ↦ PEmpty.elim k
  have hapex : rightConeApex
      (c ≫ SSet.const (X := nerve Bool) (Y := nerve Bool) (ComposableArrows.mk₀ true)) = true := rfl
  rw [hapex] at hle
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)

theorem not_preservesSmallColimits_boolHalfBad :
    ¬ PreservesSmallColimits.{0, 0} boolHalfBad := by
  intro h
  have hboth := (preservesSmallColimits_iff_of_isPullback_categoricalFibration
    (IsPullback.of_hasPullback boolToUnit boolToUnit) categoricalFibrations_boolToUnit
    isPresentableQuasicategory_nerveBool.2 isPresentableQuasicategory_nerveBool.2
    preservesSmallColimits_boolToUnit preservesSmallColimits_boolToUnit boolHalfBad).1 h
  rw [pullback.lift_snd] at hboth
  exact not_preservesSmallColimits_constTrue hboth.1

end

end HigherToposTheory.Examples.PresentableJoyalPullbacks
