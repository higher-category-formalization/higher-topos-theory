/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HigherToposTheory.Chapter5.LiteralAccessibleFunctorDetermination
import HigherToposTheory.Chapter5.CardinalPowerBounds
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter6.PresentableOrdinaryCategories
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex

/-!
# Concrete Examples and Negative Controls for HTT Remark 5.4.2.13 (Literal `Ind_κ` Form)

1. **Positive witness (`boolToFin3 : nerve (ULift Bool) ⟶ nerve (ULift (Fin 3))`)**:
   A non-constant, non-identity accessible functor (`false ↦ 0, true ↦ 2`) between literally
   `ℵ₀`-accessible `∞`-categories (`IsIndKappaAccessible`). Exercises the literal `Ind_κ`
   combined capstone `literal_accessibleFunctor_smallData_and_determination`, the cofinal sharp
   threshold `exists_sharpThreshold_smallData_of_isIndAccessible`, the `κ = ℵ₀` instantiation
   `maps_kappaCompact_of_isIndKappaAccessible_of_hasSharpCardinalBound`, the `Ind_κ(C^κ)`
   presentation `exists_categoricalEquivalence_indObjects_kappaCompact`, the Proposition 5.3.5.10
   functor-category equivalence `categoricalEquivalences_kappaContinuous_restrict_kappaCompact`,
   and the contractible extension space `extensionSpace_kappaCompact_contractibleKan`.
2. **Satisfiability witness (`isIndKappaAccessible_withTopNat_aleph0`)**:
   Proves directly that `nerve (ULift (WithTop ℕ))` is literally `ℵ₀`-accessible
   (`IsIndKappaAccessible.{0} (nerve (ULift (WithTop ℕ))) Cardinal.aleph0.{0}`), generated
   under small `ℵ₀`-filtered colimits by the finite elements `↑n : WithTop ℕ`.
3. **Negative / boundary control 1 (necessity of cardinal enlargement `τ ↦ κ`)**:
   `pointToTop : nerve (ULift PUnit) ⟶ nerve (ULift (WithTop ℕ))` (`() ↦ ⊤`) is an
   `ℵ₀`-continuous accessible functor between two literally `ℵ₀`-accessible `∞`-categories,
   and `()` is `ℵ₀`-compact, yet `⊤` is not `ℵ₀`-compact. Enlarging to `κ = ℵ₁` restores
   preservation of `κ`-compact objects.
4. **Negative / boundary control 2 (necessity of `κ`-continuity for determination by `C^κ`)**:
   With `C := nerve (ULift (WithTop ℕ))` (literally `ℵ₀`-accessible!) and `D := nerve (ULift Bool)`,
   `constFalseF` is `ℵ₀`-continuous and agrees strictly with `topOnlyF` on `C^{ℵ₀}`, yet
   `¬ AreHomotopic constFalseF topOnlyF` and `¬ IsSmallKappaContinuous topOnlyF ℵ₀`. Meanwhile
   `topOnlyF` is literally accessible (`AccessibleFunctorsDefinition.IsAccessibleFunctor`, at `ℵ₁`),
   so by `areHomotopic_of_areHomotopic_restrict_kappaCompact_of_isIndKappaAccessible` their
   restrictions to `C^{ℵ₁}` are not homotopic.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Order SSet
open HigherToposTheory HigherToposTheory.AccessibleFunctorSmallData
open HigherToposTheory.IndCanonicalRepresentative
open HigherToposTheory.LiteralAccessibleFunctorDetermination
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.LiteralAccessibleFunctorDetermination

noncomputable section

/-! ### Shared helpers for nerves of lifted small posets -/

private abbrev posetNerve (P : Type 0) [PartialOrder P] : SSet.{1} :=
  nerve (ULift.{1, 0} P)

private def monotoneNerveMap {P Q : Type 0} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} (hf : Monotone f) : posetNerve P ⟶ posetNerve Q :=
  nerveMap (show Monotone (fun x : ULift.{1, 0} P ↦ ULift.up.{1, 0} (f x.down)) from
    fun _ _ h ↦ hf h).functor

private theorem posetNerve_isIndKappaAccessible {P : Type 0} [PartialOrder P]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ) :
    IsIndKappaAccessible.{0} (posetNerve P) κ :=
  isIndKappaAccessible_iff.2
    (isKappaAccessibleQuasicategory_of_smallPoset hκ hP
      (SSet.categoricalEquivalences.id_mem (posetNerve P)))

private theorem posetNerve_isIndAccessible {P : Type 0} [PartialOrder P]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ) :
    IsIndAccessible.{0} (posetNerve P) :=
  ⟨κ, posetNerve_isIndKappaAccessible hκ hP⟩

private theorem posetNerve_isSmallKappaContinuous {P Q : Type 0} [PartialOrder P] [PartialOrder Q]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ)
    (F : posetNerve P ⟶ posetNerve Q) :
    IsSmallKappaContinuous.{1, 0, 0} F κ := by
  have hAcc := isIndKappaAccessible_iff.1 (posetNerve_isIndKappaAccessible hκ hP)
  refine ⟨hAcc.1, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
  exact isColimitDiagram_comp_of_smallPoset hK
    (hP.of_injective ULift.down ULift.down_injective)
    (SSet.categoricalEquivalences.id_mem (posetNerve P)) c hc F

private theorem posetNerve_isKappaCompact {P : Type 0} [PartialOrder P]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ)
    (x : (posetNerve P) _⦋0⦌) :
    IsKappaCompactObject.{1, 0, 0} κ x := by
  have hP' : HasCardinalLT (ULift.{1, 0} P) κ :=
    hP.of_injective ULift.down ULift.down_injective
  have hCol : HasKappaFilteredColimits (posetNerve P) κ :=
    hasKappaFilteredColimits_nerve hκ hP'
  exact isKappaCompactObject_of_smallPoset hP' hCol
    (SSet.categoricalEquivalences.id_mem (posetNerve P)) x

private theorem hasCardinalLT_finite_aleph0 (P : Type 0) [Finite P] :
    HasCardinalLT P Cardinal.aleph0.{0} :=
  hasCardinalLT_of_finite P Cardinal.aleph0.{0} le_rfl

private abbrev aleph1 : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}

private theorem isRegular_aleph1 : aleph1.IsRegular :=
  Cardinal.isRegular_succ le_rfl

private theorem hasCardinalLT_countable_aleph1 (P : Type 0) [Countable P] :
    HasCardinalLT P aleph1 := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact lt_of_le_of_lt (Cardinal.mk_le_aleph0) (Order.lt_succ Cardinal.aleph0.{0})

/-! ### 1. Positive witness: non-constant accessible functor `boolToFin3 : Bool ⟶ Fin 3` -/

private def boolToFin3Fn (b : Bool) : Fin 3 :=
  if b then 2 else 0

private theorem boolToFin3Fn_monotone : Monotone boolToFin3Fn := by
  intro a b hab
  cases a <;> cases b <;> simp [boolToFin3Fn] at hab ⊢
  exact absurd hab (by decide)

private def boolToFin3 : posetNerve Bool ⟶ posetNerve (Fin 3) :=
  monotoneNerveMap boolToFin3Fn_monotone

private theorem boolNerve_isIndKappaAccessible_aleph0 :
    IsIndKappaAccessible.{0} (posetNerve Bool) Cardinal.aleph0.{0} :=
  posetNerve_isIndKappaAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 Bool)

private theorem fin3Nerve_isIndKappaAccessible_aleph0 :
    IsIndKappaAccessible.{0} (posetNerve (Fin 3)) Cardinal.aleph0.{0} :=
  posetNerve_isIndKappaAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 (Fin 3))

private theorem boolToFin3_isSmallKappaContinuous_aleph0 :
    IsSmallKappaContinuous.{1, 0, 0} boolToFin3 Cardinal.aleph0.{0} :=
  posetNerve_isSmallKappaContinuous Cardinal.isRegular_aleph0
    (hasCardinalLT_finite_aleph0 Bool) boolToFin3

private theorem boolToFin3_isAccessibleFunctor :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} boolToFin3 :=
  (isAccessibleFunctor_iff_isIndAccessible boolToFin3).2
    ⟨⟨Cardinal.aleph0.{0}, boolNerve_isIndKappaAccessible_aleph0⟩,
     ⟨Cardinal.aleph0.{0}, boolToFin3_isSmallKappaContinuous_aleph0⟩⟩

/-- Positive witness exercising the full literal `Ind_κ` HTT Remark 5.4.2.13 capstone theorem on
the non-constant, non-identity accessible functor `boolToFin3`. -/
example :
    ∃ κ : Cardinal.{0},
      IsIndKappaAccessible.{0} (posetNerve Bool) κ ∧
      IsIndKappaAccessible.{0} (posetNerve (Fin 3)) κ ∧
      IsEssentiallySmallQuasicategory.{0}
        (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) κ : SSet.{1}) ∧
      IsEssentiallySmallQuasicategory.{0}
        (kappaCompactObjects.{1, 0, 0} (posetNerve (Fin 3)) κ : SSet.{1}) ∧
      IsSmallKappaContinuous.{1, 0, 0} boolToFin3 κ ∧
      (∀ x : (posetNerve Bool) _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} κ x →
          IsKappaCompactObject.{1, 0, 0} κ (boolToFin3.app (op ⦋0⦌) x)) ∧
      categoricalEquivalences
        ((kappaContinuousFunctors (posetNerve Bool) (posetNerve (Fin 3)) κ).ι ≫
          (pre (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) κ).ι).app
            (posetNerve (Fin 3))) ∧
      FullInclusionKanExtension.IsPointwiseLeftKan
        (kappaCompactProperty.{1, 0, 0} (posetNerve Bool) κ) boolToFin3 ∧
      (∀ G : posetNerve Bool ⟶ posetNerve (Fin 3),
        IsSmallKappaContinuous.{1, 0, 0} G κ →
        AreHomotopic
          ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) κ).ι ≫ boolToFin3)
          ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) κ).ι ≫ G) →
        AreHomotopic boolToFin3 G) :=
  literal_accessibleFunctor_smallData_and_determination
    ⟨Cardinal.aleph0.{0}, fin3Nerve_isIndKappaAccessible_aleph0⟩
    boolToFin3_isAccessibleFunctor

/-- Concrete witness at `κ = ℵ₀` for `boolToFin3`: literal `ℵ₀`-accessibility, compact
preservation, Proposition 5.3.5.10 functor-category equivalence, `Ind_{ℵ₀}(C^{ℵ₀})` presentation,
and contractible Kan complex of extensions. -/
example :
    (∃ (S : SSet.{0}) (_ : S.Quasicategory)
        (uS : (SSet.uliftFunctor.{1, 0}).obj S ⟶
          (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0} : SSet.{1}))
        (e : (indObjects S Cardinal.aleph0.{0} : SSet.{1}) ⟶ posetNerve Bool),
        categoricalEquivalences uS ∧ categoricalEquivalences e ∧
          AreHomotopic (indYonedaEmbedding S Cardinal.aleph0.{0} Cardinal.isRegular_aleph0 ≫ e)
            (uS ≫ (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι)) ∧
      categoricalEquivalences
        ((kappaContinuousFunctors (posetNerve Bool) (posetNerve (Fin 3)) Cardinal.aleph0.{0}).ι ≫
          (pre (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι).app
            (posetNerve (Fin 3))) ∧
      ((extensionSpace (smallKappaFilteredShapes.{0, 0, 1} Cardinal.aleph0.{0})
          (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι
          ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι ≫
            boolToFin3)).KanComplex ∧
        trivialKanFibrations
          (terminal.from
            (extensionSpace (smallKappaFilteredShapes.{0, 0, 1} Cardinal.aleph0.{0})
              (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι
              ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι ≫
                boolToFin3)))) :=
  ⟨exists_categoricalEquivalence_indObjects_kappaCompact boolNerve_isIndKappaAccessible_aleph0,
   (maps_kappaCompact_of_isIndKappaAccessible_of_hasSharpCardinalBound
     boolNerve_isIndKappaAccessible_aleph0
     fin3Nerve_isIndKappaAccessible_aleph0
     boolToFin3_isSmallKappaContinuous_aleph0
     le_rfl
     (fun x _ ↦ posetNerve_isKappaCompact Cardinal.isRegular_aleph0
       (hasCardinalLT_finite_aleph0 (Fin 3)) (boolToFin3.app (op ⦋0⦌) x))
     Cardinal.isRegular_aleph0
     (cardinalPower_lt_of_lt_aleph0 Cardinal.isRegular_aleph0)).2.2.2.2,
   extensionSpace_kappaCompact_contractibleKan
     boolNerve_isIndKappaAccessible_aleph0
     (isIndKappaAccessible_iff.1 fin3Nerve_isIndKappaAccessible_aleph0).1
     ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι ≫ boolToFin3)⟩

/-! ### 2. Satisfiability witness: `nerve (ULift (WithTop ℕ))` is literally `ℵ₀`-accessible -/

private abbrev withTopNatNerve : SSet.{1} := posetNerve (WithTop ℕ)

private abbrev topVertex : withTopNatNerve _⦋0⦌ :=
  nerveEquiv.symm (ULift.up (⊤ : WithTop ℕ))

private def natToWithTopNat : posetNerve ℕ ⟶ withTopNatNerve :=
  monotoneNerveMap (fun _ _ h ↦ WithTop.coe_le_coe.2 h : Monotone (fun n : ℕ ↦ (n : WithTop ℕ)))

private def natChainCone :
    simplicialRightCone (posetNerve ℕ) ⟶ withTopNatNerve :=
  (nervePosetJoinHomEquiv (posetNerve ℕ) (Δ[0] : SSet.{1}) (ULift.{1, 0} (WithTop ℕ))).symm
    ⟨(natToWithTopNat, SSet.const topVertex), fun _ _ ↦ by
      change (posetNerveEval natToWithTopNat _).down ≤ (nerveEquiv topVertex).down
      rw [Equiv.apply_symm_apply]
      exact le_top⟩

private theorem natChainCone_base :
    simplicialJoinInl (posetNerve ℕ) (Δ[0] : SSet.{1}) ≫ natChainCone = natToWithTopNat :=
  congrArg (fun w ↦ w.val.1)
    ((nervePosetJoinHomEquiv (posetNerve ℕ) (Δ[0] : SSet.{1})
      (ULift.{1, 0} (WithTop ℕ))).apply_symm_apply _)

private theorem natChainCone_point :
    simplicialRightConePoint.app (posetNerve ℕ) ≫ natChainCone = SSet.const topVertex :=
  congrArg (fun w ↦ w.val.2)
    ((nervePosetJoinHomEquiv (posetNerve ℕ) (Δ[0] : SSet.{1})
      (ULift.{1, 0} (WithTop ℕ))).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private theorem natChainCone_isColimitDiagram : IsColimitDiagram natChainCone := by
  rw [isColimitDiagram_nerve_iff]
  have hBase (k : (posetNerve ℕ) _⦋0⦌) :
      posetNerveEval (simplicialJoinInl (posetNerve ℕ) Δ[0] ≫ natChainCone) k =
        ULift.up ((nerveEquiv k).down : WithTop ℕ) := by
    rw [natChainCone_base]
    rfl
  have hApex : rightConeApex natChainCone = ULift.up (⊤ : WithTop ℕ) := by
    change posetNerveEval (simplicialRightConePoint.app (posetNerve ℕ) ≫ natChainCone)
      (stdSimplex.obj₀Equiv.symm 0) = _
    rw [natChainCone_point]
    simp [posetNerveEval, SSet.const_app]
  rw [hApex]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact le_top
  · intro u hu
    change (⊤ : WithTop ℕ) ≤ u.down
    cases h : u.down with
    | top => exact le_rfl
    | coe m =>
      have hm : posetNerveEval (simplicialJoinInl (posetNerve ℕ) Δ[0] ≫ natChainCone)
          (nerveEquiv.symm (ULift.up (m + 1))) ≤ u :=
        hu ⟨nerveEquiv.symm (ULift.up (m + 1)), rfl⟩
      rw [hBase, Equiv.apply_symm_apply] at hm
      change ((m + 1 : ℕ) : WithTop ℕ) ≤ u.down at hm
      rw [h] at hm
      have hNat : m + 1 ≤ m := WithTop.coe_le_coe.1 hm
      omega

private theorem isKappaFiltered_natNerve_aleph0 :
    IsKappaFiltered (posetNerve ℕ) Cardinal.aleph0.{0} := by
  rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro S hS
  have hFin : S.Finite := by
    have hlt : Cardinal.mk S < Cardinal.aleph0.{1} := by
      have h' := hS
      change Cardinal.lift.{0} (Cardinal.mk S) < Cardinal.lift.{1} Cardinal.aleph0.{0} at h'
      simpa using h'
    exact Cardinal.lt_aleph0_iff_set_finite.1 hlt
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨ULift.up 0, fun _ h ↦ h.elim⟩
  · let T : Finset ℕ := hFin.toFinset.image ULift.down
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.down, Finset.mem_image.2 ⟨x, hFin.mem_toFinset.2 hx, rfl⟩⟩
    refine ⟨ULift.up (T.max' hTne), fun a ha ↦ ?_⟩
    exact Finset.le_max' T a.down
      (Finset.mem_image.2 ⟨a, hFin.mem_toFinset.2 ha, rfl⟩)

private theorem isKappaFiltered_punitNerve_aleph0 :
    IsKappaFiltered (posetNerve PUnit) Cardinal.aleph0.{0} := by
  rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro _ _
  exact ⟨ULift.up PUnit.unit, fun _ _ ↦ le_rfl⟩

private theorem withTopNat_exists_isLUB (s : Set (WithTop ℕ)) : ∃ a : WithTop ℕ, IsLUB s a := by
  classical
  by_cases hTop : (⊤ : WithTop ℕ) ∈ s
  · exact ⟨⊤, fun _ _ ↦ le_top, fun _ hu ↦ hu hTop⟩
  · by_cases hBdd : ∃ n : ℕ, ∀ x ∈ s, x ≤ (n : WithTop ℕ)
    · obtain ⟨n, hn⟩ := hBdd
      by_cases hEmpty : s = ∅
      · subst hEmpty
        exact ⟨(0 : ℕ), fun _ h ↦ h.elim, fun b _ ↦ by
          cases b with
          | top => exact le_top
          | coe m => exact WithTop.coe_le_coe.2 (Nat.zero_le m)⟩
      · let S : Finset ℕ := (Finset.range (n + 1)).filter fun m ↦ ((m : WithTop ℕ) ∈ s)
        have hSne : S.Nonempty := by
          obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hEmpty
          cases x with
          | top => exact (hTop hx).elim
          | coe m =>
            have hm : m ≤ n := WithTop.coe_le_coe.1 (hn _ hx)
            exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm), hx⟩⟩
        refine ⟨(S.max' hSne : WithTop ℕ), ?_, ?_⟩
        · intro x hx
          cases x with
          | top => exact (hTop hx).elim
          | coe m =>
            have hm : m ≤ n := WithTop.coe_le_coe.1 (hn _ hx)
            exact WithTop.coe_le_coe.2 (Finset.le_max' S m
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hm), hx⟩))
        · intro b hb
          exact hb (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
    · refine ⟨⊤, fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
      cases b with
      | top => exact le_rfl
      | coe m => exact (hBdd ⟨m, fun x hx ↦ hb hx⟩).elim

private theorem hasColimitsOfSize_uliftWithTopNat :
    HasColimitsOfSize.{0, 0} (ULift.{1, 0} (WithTop ℕ)) := by
  refine ⟨fun J _ ↦ ⟨fun D ↦ ?_⟩⟩
  obtain ⟨a, ha⟩ := withTopNat_exists_isLUB (Set.range fun j : J ↦ (D.obj j).down)
  exact ⟨⟨{
    cocone := {
      pt := ULift.up a
      ι := { app := fun j ↦ homOfLE (ha.1 ⟨j, rfl⟩) } }
    isColimit := {
      desc := fun s ↦ homOfLE (ha.2 (by
        rintro _ ⟨j, rfl⟩
        exact leOfHom (X := ULift.{1, 0} (WithTop ℕ)) (s.ι.app j)))
      fac := fun _ _ ↦ Subsingleton.elim _ _
      uniq := fun _ _ _ ↦ Subsingleton.elim _ _ } }⟩⟩

private theorem isPosetCompact_uliftWithTopNat_coe (n : ℕ) :
    @IsPosetCompact (ULift.{1, 0} (WithTop ℕ)) _ (ULift.up.{1, 0} (n : WithTop ℕ))
      Cardinal.aleph0.{0} ⟨Cardinal.isRegular_aleph0⟩ := by
  let : Fact (Cardinal.aleph0.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  intro J _ _ D _
  have hLub : ∀ b : WithTop ℕ, (∀ j : J, (D.obj j).down ≤ b) → (colimit D).down ≤ b := by
    intro b hb
    exact leOfHom (X := ULift.{1, 0} (WithTop ℕ))
      (colimit.desc D { pt := ULift.up b, ι := { app := fun j ↦ homOfLE (hb j) } })
  refine ⟨?_, ?_⟩
  · intro x y _
    obtain ⟨j₁, f₁, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) x
    obtain ⟨j₂, f₂, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) y
    let pair : Bool → J := fun b ↦ cond b j₁ j₂
    have hPair : HasCardinalLT Bool Cardinal.aleph0.{0} :=
      hasCardinalLT_of_finite Bool Cardinal.aleph0.{0} le_rfl
    let j₃ : J := IsCardinalFiltered.max pair hPair
    let hj₁ : j₁ ⟶ j₃ := IsCardinalFiltered.toMax pair hPair true
    let hj₂ : j₂ ⟶ j₃ := IsCardinalFiltered.toMax pair hPair false
    have h₁ : colimit.ι (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) j₁ f₁ =
        colimit.ι (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) j₃
          ((D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))).map hj₁ f₁) :=
      (ConcreteCategory.congr_hom (colimit.w
        (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) hj₁) f₁).symm
    have h₂ : colimit.ι (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) j₂ f₂ =
        colimit.ι (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) j₃
          ((D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))).map hj₂ f₂) :=
      (ConcreteCategory.congr_hom (colimit.w
        (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) hj₂) f₂).symm
    change colimit.ι (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) j₁ f₁ =
      colimit.ι (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) j₂ f₂
    rw [h₁, h₂]
    congr 1
  · rintro ⟨f⟩
    have hle : (n : WithTop ℕ) ≤ (colimit D).down :=
      leOfHom (X := ULift.{1, 0} (WithTop ℕ)) f
    have hex : ∃ j : J, (n : WithTop ℕ) ≤ (D.obj j).down := by
      cases n with
      | zero =>
        obtain ⟨j⟩ := IsCardinalFiltered.nonempty J Cardinal.aleph0.{0}
        exact ⟨j, by
          cases h : (D.obj j).down with
          | top => exact le_top
          | coe m => exact WithTop.coe_le_coe.2 (Nat.zero_le m)⟩
      | succ m =>
        by_contra hno
        push Not at hno
        have hbd : ∀ j : J, (D.obj j).down ≤ (m : WithTop ℕ) := by
          intro j
          have hj := hno j
          cases h : (D.obj j).down with
          | top => exact (not_lt.2 le_top (h ▸ hj)).elim
          | coe k =>
            rw [h] at hj
            exact WithTop.coe_le_coe.2 (Nat.lt_succ_iff.1 (WithTop.coe_lt_coe.1 hj))
        have hcolLe := hLub (m : WithTop ℕ) hbd
        have hNat : m + 1 ≤ m := WithTop.coe_le_coe.1 (hle.trans hcolLe)
        omega
    obtain ⟨j, hj⟩ := hex
    refine ⟨colimit.ι (D ⋙ uliftCoyoneda.{0}.obj (op (ULift.up (n : WithTop ℕ)))) j
      (ULift.up (homOfLE hj)), ?_⟩
    apply ULift.ext
    exact Subsingleton.elim (α := ULift.up.{1, 0} (n : WithTop ℕ) ⟶ colimit D) _ _

/-- **Satisfiability witness**: `nerve (ULift (WithTop ℕ))` is literally `ℵ₀`-accessible
(`IsIndKappaAccessible.{0} withTopNatNerve Cardinal.aleph0.{0}`). -/
theorem isIndKappaAccessible_withTopNat_aleph0 :
    IsIndKappaAccessible.{0} withTopNatNerve Cardinal.aleph0.{0} := by
  let : Fact (Cardinal.aleph0.{0}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  let : HasColimitsOfSize.{0, 0} (ULift.{1, 0} (WithTop ℕ)) := hasColimitsOfSize_uliftWithTopNat
  have hHasFilt : HasCardinalFilteredColimits.{0} (ULift.{1, 0} (WithTop ℕ)) Cardinal.aleph0.{0} :=
    ⟨fun J _ _ ↦ inferInstance⟩
  have hHasCol : HasSmallKappaFilteredColimits.{1, 0, 0} withTopNatNerve Cardinal.aleph0.{0} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ _ p ↦ ?_⟩
    obtain ⟨a, ha⟩ := withTopNat_exists_isLUB
      (Set.range fun k : K _⦋0⦌ ↦ (posetNerveEval p k).down)
    refine (exists_isColimitDiagram_nerve_iff_isLUB p).2 ⟨ULift.up a, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ha.1 ⟨k, rfl⟩
    · intro b hb
      exact ha.2 (by rintro _ ⟨k, rfl⟩; exact hb ⟨k, rfl⟩)
  let P : ObjectProperty withTopNatNerve.HomotopyCategory :=
    fun x ↦ (nerveEquiv (HomotopyCategory.objEquiv x)).down ≠ ⊤
  let B : SSet.{1} := (fullSubcategory withTopNatNerve P : SSet.{1})
  let f : B ⟶ withTopNatNerve := (fullSubcategory withTopNatNerve P).ι
  have hBq : B.Quasicategory :=
    let : InnerFibration f := innerFibration_fullSubcategory_ι P
    quasicategory_of_innerFibration f
  have hBs : FunctorToTypes.Small.{0} B := by
    have hSmallW : FunctorToTypes.Small.{0} withTopNatNerve := small_nerve_liftedPoset (WithTop ℕ)
    intro d
    let : Small.{0} (withTopNatNerve.obj d) := hSmallW d
    exact small_of_injective Subtype.val_injective
  have hComp : ∀ b : B _⦋0⦌,
      IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (f.app (op ⦋0⦌) b) := by
    intro b
    have hne : (nerveEquiv b.val).down ≠ ⊤ := (mem_fullSubcategory_obj_zero P b.val).1 b.property
    cases h : (nerveEquiv b.val).down with
    | top => exact (hne h).elim
    | coe n =>
      have hbEq : f.app (op ⦋0⦌) b = nerveVertex (ULift.up.{1, 0} (n : WithTop ℕ)) := by
        apply nerveEquiv.injective
        apply ULift.ext
        simpa [f, nerveVertex] using h
      rw [hbEq]
      exact (isKappaCompactObject_nerveVertex_iff_isPosetCompact
        (ULift.up.{1, 0} (n : WithTop ℕ))).2 (isPosetCompact_uliftWithTopNat_coe n)
  refine isIndKappaAccessible_iff.2
    ⟨hHasCol, B, hBq, hBs, f, isFullyFaithful_fullSubcategory_ι P, hComp, fun x ↦ ?_⟩
  cases hx : (nerveEquiv x).down with
  | coe n =>
    have hxMem : x ∈ (fullSubcategory withTopNatNerve P).obj (op ⦋0⦌) :=
      (mem_fullSubcategory_obj_zero P x).2 (by
        change (nerveEquiv x).down ≠ ⊤
        rw [hx]
        exact WithTop.coe_ne_top)
    let xB : B _⦋0⦌ := ⟨x, hxMem⟩
    let d : posetNerve PUnit ⟶ B := SSet.const xB
    let c : simplicialRightCone (posetNerve PUnit) ⟶ withTopNatNerve := SSet.const x
    have hcd : simplicialRightConeDiagram.app (posetNerve PUnit) ≫ c = d ≫ f := by
      rw [SSet.comp_const, SSet.const_comp]
      rfl
    have hcCol : IsColimitDiagram c :=
      isColimitDiagram_const_of_isWeaklyContractible
        isKappaFiltered_punitNerve_aleph0.isWeaklyContractible x
    have hcApex : c.app (op ⦋0⦌) (simplicialRightConeVertex (posetNerve PUnit)) = x := by
      simp [c, SSet.const_app]
    exact ⟨posetNerve PUnit, small_nerve_liftedPoset PUnit, isKappaFiltered_punitNerve_aleph0,
      d, c, hcd, hcCol, ⟨eqToIso (congrArg HomotopyCategory.mk hcApex)⟩⟩
  | top =>
    have hxEq : x = topVertex := by
      apply nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact ULift.ext hx
    let d : posetNerve ℕ ⟶ B := Subcomplex.lift natToWithTopNat (by
      apply range_le_fullSubcategory_of_vertices
      intro k
      exact WithTop.coe_ne_top)
    have hcd : simplicialRightConeDiagram.app (posetNerve ℕ) ≫ natChainCone = d ≫ f := by
      rw [Subcomplex.lift_ι]
      exact natChainCone_base
    have hcApex : natChainCone.app (op ⦋0⦌) (simplicialRightConeVertex (posetNerve ℕ)) =
        topVertex := by
      have h1 := congrArg SSet.yonedaEquiv natChainCone_point
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h1
      exact h1
    exact ⟨posetNerve ℕ, small_nerve_liftedPoset ℕ, isKappaFiltered_natNerve_aleph0,
      d, natChainCone, hcd, natChainCone_isColimitDiagram,
      ⟨eqToIso (congrArg HomotopyCategory.mk (hcApex.trans hxEq.symm))⟩⟩

/-! ### 3. Negative control 1: cardinal enlargement is essential (both sides `ℵ₀`-accessible) -/

set_option backward.isDefEq.respectTransparency false in
/-- `⊤` is NOT `ℵ₀`-compact in `nerve (ULift (WithTop ℕ))`. -/
private theorem not_isKappaCompactObject_top_aleph0 :
    ¬ IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} topVertex := by
  intro hComp
  let : FunctorToTypes.Small.{0} (posetNerve ℕ) := small_nerve_liftedPoset ℕ
  obtain ⟨k, T, h₀, h₁⟩ := hComp.exists_triangle_along_filteredConeLeg
    isKappaFiltered_natNerve_aleph0 natChainCone natChainCone_isColimitDiagram
    natChainCone_point (Edge.id topVertex)
  let e : withTopNatNerve _⦋1⦌ := SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T)
  have hsrc : withTopNatNerve.δ 1 e = topVertex := by
    rw [show withTopNatNerve.δ 1 e =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ T) from
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm]
    have hd12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; rfl
    rw [← Category.assoc, hd12, Category.assoc, h₁, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact (Edge.id topVertex).src_eq
  have htgt : withTopNatNerve.δ 0 e =
      (simplicialRightConeDiagram.app (posetNerve ℕ) ≫ natChainCone).app (op ⦋0⦌) k := by
    rw [show withTopNatNerve.δ 0 e =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ T) from
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm]
    have hd02 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
      congr 1; ext i; fin_cases i; rfl
    rw [← Category.assoc, hd02, Category.assoc, h₀]
    have hLeg0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
      apply (Iso.comp_inv_eq _).2
      have hδ : stdSimplex.δ (1 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
      exact hδ.trans (simplicialJoinStdIso_inl 0 0).symm
    have hNat : simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫
        simplicialRightConeFunctor.map (SSet.const k) =
        SSet.const k ≫ simplicialRightConeDiagram.app (posetNerve ℕ) :=
      (simplicialRightConeDiagram.naturality (SSet.const k)).symm
    rw [← Category.assoc, hLeg0, ← Category.assoc, hNat,
      Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  have hle : (nerveEquiv (withTopNatNerve.δ 1 e)) ≤ (nerveEquiv (withTopNatNerve.δ 0 e)) :=
    leOfHom (e.map' 0 1 (Nat.zero_le 1) (by decide))
  rw [hsrc, htgt] at hle
  have htop : (nerveEquiv topVertex).down = (⊤ : WithTop ℕ) := by
    rw [Equiv.apply_symm_apply]
  have hval : (posetNerveEval (simplicialJoinInl (posetNerve ℕ) Δ[0] ≫ natChainCone) k).down =
      ((nerveEquiv k).down : WithTop ℕ) := by
    rw [natChainCone_base]
    rfl
  have hle' : (⊤ : WithTop ℕ) ≤ ((nerveEquiv k).down : WithTop ℕ) := by
    rw [← htop, ← hval]
    exact hle
  exact WithTop.coe_ne_top (top_unique hle')

private def pointToTop : posetNerve PUnit ⟶ withTopNatNerve :=
  SSet.const topVertex

private abbrev unitVertex : (posetNerve PUnit) _⦋0⦌ :=
  nerveEquiv.symm (ULift.up PUnit.unit)

/-- **Negative control 1 (cardinal enlargement is essential even when both `C` and `D` are
literally `ℵ₀`-accessible).** `pointToTop : nerve (ULift PUnit) ⟶ nerve (ULift (WithTop ℕ))`
is `ℵ₀`-continuous and literally accessible between two literally `ℵ₀`-accessible `∞`-categories,
and `()` is `ℵ₀`-compact, yet `pointToTop(()) = ⊤` is NOT `ℵ₀`-compact. Enlarging to `κ = ℵ₁`
restores `κ`-compactness. -/
example :
    IsIndKappaAccessible.{0} (posetNerve PUnit) Cardinal.aleph0.{0} ∧
      IsIndKappaAccessible.{0} withTopNatNerve Cardinal.aleph0.{0} ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} pointToTop ∧
      IsSmallKappaContinuous.{1, 0, 0} pointToTop Cardinal.aleph0.{0} ∧
      IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} unitVertex ∧
      ¬ IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0}
          (pointToTop.app (op ⦋0⦌) unitVertex) ∧
      IsKappaCompactObject.{1, 0, 0} aleph1 (pointToTop.app (op ⦋0⦌) unitVertex) := by
  have hPUnit : IsIndKappaAccessible.{0} (posetNerve PUnit) Cardinal.aleph0.{0} :=
    posetNerve_isIndKappaAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 PUnit)
  have hCont : IsSmallKappaContinuous.{1, 0, 0} pointToTop Cardinal.aleph0.{0} :=
    posetNerve_isSmallKappaContinuous Cardinal.isRegular_aleph0
      (hasCardinalLT_finite_aleph0 PUnit) pointToTop
  exact ⟨hPUnit, isIndKappaAccessible_withTopNat_aleph0,
    (isAccessibleFunctor_iff_isIndAccessible pointToTop).2
      ⟨⟨Cardinal.aleph0.{0}, hPUnit⟩, ⟨Cardinal.aleph0.{0}, hCont⟩⟩,
    hCont,
    posetNerve_isKappaCompact Cardinal.isRegular_aleph0
      (hasCardinalLT_finite_aleph0 PUnit) unitVertex,
    by simpa [pointToTop, SSet.const_app] using not_isKappaCompactObject_top_aleph0,
    posetNerve_isKappaCompact isRegular_aleph1
      (hasCardinalLT_countable_aleph1 (WithTop ℕ)) _⟩

/-! ### 4. Negative control 2: `κ`-continuity is essential at `κ = ℵ₀` -/

private def constFalseFn : WithTop ℕ → Bool := fun _ ↦ false

private def topOnlyFn (x : WithTop ℕ) : Bool :=
  match x with
  | ⊤ => true
  | some _ => false

private theorem topOnlyFn_monotone : Monotone topOnlyFn := by
  intro a b hab
  cases a with
  | top =>
    have hb : b = ⊤ := top_unique hab
    subst hb; rfl
  | coe _ =>
    cases b <;> simp [topOnlyFn]

private def constFalseF : withTopNatNerve ⟶ posetNerve Bool :=
  monotoneNerveMap (fun _ _ _ ↦ le_rfl : Monotone constFalseFn)

private def topOnlyF : withTopNatNerve ⟶ posetNerve Bool :=
  monotoneNerveMap topOnlyFn_monotone

private theorem restrict_aleph0_eq :
    (kappaCompactObjects.{1, 0, 0} withTopNatNerve Cardinal.aleph0.{0}).ι ≫ constFalseF =
      (kappaCompactObjects.{1, 0, 0} withTopNatNerve Cardinal.aleph0.{0}).ι ≫ topOnlyF := by
  apply nerve_poset_hom_ext
  intro x
  have hNotTop : (nerveEquiv x.val).down ≠ ⊤ := by
    intro hTop
    have hxEq : x.val = topVertex := by
      apply nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact ULift.ext hTop
    exact not_isKappaCompactObject_top_aleph0
      (hxEq ▸ (mem_kappaCompactObjects_obj_zero x.val).1 x.property)
  apply nerveEquiv.injective
  cases h : (nerveEquiv x.val).down with
  | top => exact (hNotTop h).elim
  | coe n =>
    apply ULift.ext
    change constFalseFn (nerveEquiv x.val).down = topOnlyFn (nerveEquiv x.val).down
    rw [h]
    rfl

private theorem not_areHomotopic_constFalseF_topOnlyF :
    ¬ AreHomotopic constFalseF topOnlyF := by
  intro hHom
  let : coherentIso.{1}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ constFalseF topOnlyF).1 hHom
  let edgeMap : (Δ[1] : SSet.{1}) ⟶ posetNerve Bool :=
    CartesianMonoidalCategory.lift (SSet.const topVertex)
      (SSet.yonedaEquiv.symm coherentIso.inv.edge) ≫ H
  let edgeBool : (posetNerve Bool) _⦋1⦌ := SSet.yonedaEquiv edgeMap
  have hle : (nerveEquiv ((posetNerve Bool).δ 1 edgeBool)) ≤
      (nerveEquiv ((posetNerve Bool).δ 0 edgeBool)) :=
    leOfHom (edgeBool.map' 0 1 (Nat.zero_le 1) (by decide))
  have hSrc : (posetNerve Bool).δ 1 edgeBool = topOnlyF.app (op ⦋0⦌) topVertex := by
    rw [show (posetNerve Bool).δ 1 edgeBool =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ edgeMap) from
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm]
    have hEq : stdSimplex.δ (1 : Fin 2) ≫ edgeMap = SSet.const topVertex ≫ topOnlyF := by
      dsimp only [edgeMap]
      rw [← h₁, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp only [
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.inv.src_eq, SSet.yonedaEquiv_symm_zero]
    rw [hEq, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hTgt : (posetNerve Bool).δ 0 edgeBool = constFalseF.app (op ⦋0⦌) topVertex := by
    rw [show (posetNerve Bool).δ 0 edgeBool =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edgeMap) from
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm]
    have hEq : stdSimplex.δ (0 : Fin 2) ≫ edgeMap = SSet.const topVertex ≫ constFalseF := by
      dsimp only [edgeMap]
      rw [← h₀, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp only [
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.inv.tgt_eq, SSet.yonedaEquiv_symm_zero]
    rw [hEq, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [hSrc, hTgt] at hle
  change true ≤ false at hle
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)

set_option backward.isDefEq.respectTransparency false in
private theorem not_isSmallKappaContinuous_topOnlyF_aleph0 :
    ¬ IsSmallKappaContinuous.{1, 0, 0} topOnlyF Cardinal.aleph0.{0} := by
  intro hCont
  let : FunctorToTypes.Small.{0} (posetNerve ℕ) := small_nerve_liftedPoset ℕ
  have hCol := hCont.preserves_colimit isKappaFiltered_natNerve_aleph0
    natChainCone natChainCone_isColimitDiagram
  rw [isColimitDiagram_nerve_iff] at hCol
  have hBound : ULift.up false ∈ upperBounds
      (Set.range (posetNerveEval (simplicialJoinInl (posetNerve ℕ) Δ[0] ≫
        (natChainCone ≫ topOnlyF)))) := by
    rintro _ ⟨k, rfl⟩
    have hBase : posetNerveEval (simplicialJoinInl (posetNerve ℕ) Δ[0] ≫ natChainCone) k =
        ULift.up ((nerveEquiv k).down : WithTop ℕ) := by
      rw [natChainCone_base]
      rfl
    change topOnlyFn
      (posetNerveEval (simplicialJoinInl (posetNerve ℕ) Δ[0] ≫ natChainCone) k).down ≤ false
    rw [hBase]
    rfl
  have hApexLe := hCol.2 hBound
  have hApex : rightConeApex (natChainCone ≫ topOnlyF) = ULift.up true := by
    have hpt : rightConeApex natChainCone = ULift.up (⊤ : WithTop ℕ) := by
      change posetNerveEval (simplicialRightConePoint.app (posetNerve ℕ) ≫ natChainCone)
        (stdSimplex.obj₀Equiv.symm 0) = _
      rw [natChainCone_point]
      simp [posetNerveEval, SSet.const_app]
    apply ULift.ext
    change topOnlyFn (rightConeApex natChainCone).down = true
    rw [hpt]
    rfl
  rw [hApex] at hApexLe
  change true ≤ false at hApexLe
  exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hApexLe)

/-- **Negative control 2 (isolating `κ`-continuity at `κ = ℵ₀` on a literally `ℵ₀`-accessible
domain).** `withTopNatNerve` is literally `ℵ₀`-accessible, `constFalseF` is `ℵ₀`-continuous, and
`constFalseF` agrees strictly with `topOnlyF` on `C^{ℵ₀}`, yet `¬ AreHomotopic constFalseF topOnlyF`
and `¬ IsSmallKappaContinuous topOnlyF ℵ₀`. Meanwhile `topOnlyF` IS literally accessible (at `ℵ₁`),
where `areHomotopic_of_areHomotopic_restrict_kappaCompact_of_isIndKappaAccessible` forces the
restrictions to `C^{ℵ₁}` not to be homotopic. -/
example :
    IsIndKappaAccessible.{0} withTopNatNerve Cardinal.aleph0.{0} ∧
    IsSmallKappaContinuous.{1, 0, 0} constFalseF Cardinal.aleph0.{0} ∧
    (kappaCompactObjects.{1, 0, 0} withTopNatNerve Cardinal.aleph0.{0}).ι ≫ constFalseF =
      (kappaCompactObjects.{1, 0, 0} withTopNatNerve Cardinal.aleph0.{0}).ι ≫ topOnlyF ∧
    ¬ AreHomotopic constFalseF topOnlyF ∧
    ¬ IsSmallKappaContinuous.{1, 0, 0} topOnlyF Cardinal.aleph0.{0} ∧
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} topOnlyF ∧
    ¬ AreHomotopic
      ((kappaCompactObjects.{1, 0, 0} withTopNatNerve aleph1).ι ≫ constFalseF)
      ((kappaCompactObjects.{1, 0, 0} withTopNatNerve aleph1).ι ≫ topOnlyF) := by
  have hConstEq : constFalseF = SSet.const (nerveEquiv.symm (ULift.up false)) := by
    apply nerve_poset_hom_ext
    intro x
    rfl
  have hConst0 : IsSmallKappaContinuous.{1, 0, 0} constFalseF Cardinal.aleph0.{0} := by
    rw [hConstEq]
    exact AccessibleFunctorsDefinition.isSmallKappaContinuous_const
      (isIndKappaAccessible_iff.1 isIndKappaAccessible_withTopNat_aleph0).1 _
  have hAcc1 : IsIndKappaAccessible.{0} withTopNatNerve aleph1 :=
    posetNerve_isIndKappaAccessible isRegular_aleph1 (hasCardinalLT_countable_aleph1 (WithTop ℕ))
  have hF1 : IsSmallKappaContinuous.{1, 0, 0} constFalseF aleph1 :=
    posetNerve_isSmallKappaContinuous isRegular_aleph1
      (hasCardinalLT_countable_aleph1 (WithTop ℕ)) constFalseF
  have hG1 : IsSmallKappaContinuous.{1, 0, 0} topOnlyF aleph1 :=
    posetNerve_isSmallKappaContinuous isRegular_aleph1
      (hasCardinalLT_countable_aleph1 (WithTop ℕ)) topOnlyF
  refine ⟨isIndKappaAccessible_withTopNat_aleph0, hConst0, restrict_aleph0_eq,
    not_areHomotopic_constFalseF_topOnlyF, not_isSmallKappaContinuous_topOnlyF_aleph0,
    (isAccessibleFunctor_iff_isIndAccessible topOnlyF).2
      ⟨⟨Cardinal.aleph0.{0}, isIndKappaAccessible_withTopNat_aleph0⟩, ⟨aleph1, hG1⟩⟩,
    fun hRestr ↦ not_areHomotopic_constFalseF_topOnlyF
      (areHomotopic_of_areHomotopic_restrict_kappaCompact_of_isIndKappaAccessible
        hAcc1 hF1 hG1 hRestr)⟩

end

end HigherToposTheory.Examples.LiteralAccessibleFunctorDetermination
