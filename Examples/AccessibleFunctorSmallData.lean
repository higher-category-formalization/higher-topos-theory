/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AccessibleFunctorSmallData
import HigherToposTheory.Chapter5.CardinalPowerBounds
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex

/-!
# Concrete Examples and Negative/Boundary Controls for HTT Remark 5.4.2.13

1. **Positive witness 1 (`boolToFin3 : nerve (ULift Bool) ⟶ nerve (ULift (Fin 3))`)**:
   A non-identity accessible functor between `ℵ₀`-accessible ∞-categories (`false ↦ 0, true ↦ 2`).
   Demonstrates the full `AccessibleFunctorSmallData` API: cardinal enlargement, cofinal sharp
   threshold, compact-preservation (`κ = ℵ₀`), `restrictToKappaCompact`, pointwise and §4.3.3
   left Kan extension, determination up to homotopy, and closure under identity and composition.
2. **Positive witness 2 (`Ind_{ℵ₀}(Δ[0])` determination)**:
   Exercises `areHomotopic_of_indObjects_restrict` on `Ind_{ℵ₀}(Δ[0])`.
3. **Negative / boundary control 1 (necessity of cardinal enlargement `τ ↦ κ`)**:
   The functor `pointToTop : nerve (ULift PUnit) ⟶ nerve (ULift (WithTop ℕ))` sending `() ↦ ⊤`
   is `ℵ₀`-continuous between accessible ∞-categories (`PUnit` is `ℵ₀`-accessible and `WithTop ℕ`
   is `ℵ₁`-accessible), and `()` is `ℵ₀`-compact, yet `⊤` is **not** `ℵ₀`-compact in
   `nerve (ULift (WithTop ℕ))`. Enlarging to `κ = ℵ₁ = Order.succ ℵ₀` restores preservation of
   `κ`-compact objects.
4. **Negative / boundary control 2 (necessity of `κ`-continuity for determination by `C^κ`)**:
   On `C := nerve (ULift (WithTop ℕ))` and `D := nerve (ULift Bool)`, the monotone functors
   `constFalse` (`x ↦ false`) and `topOnly` (`↑n ↦ false`, `⊤ ↦ true`) agree strictly on
   `kappaCompactObjects C ℵ₀` (since `⊤` is not `ℵ₀`-compact), yet `¬ AreHomotopic constFalse topOnly`
   and `¬ IsSmallKappaContinuous topOnly ℵ₀`. Meanwhile `topOnly` IS accessible (at `ℵ₁`), where
   `⊤` becomes `ℵ₁`-compact and the restrictions to `C^{ℵ₁}` are no longer homotopic.
-/

open CategoryTheory Limits MonoidalCategory Opposite Order SSet
open HigherToposTheory HigherToposTheory.AccessibleFunctorSmallData
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.AccessibleFunctorSmallDataExamples

noncomputable section

/-! ### Shared helpers for nerves of lifted small posets -/

private abbrev posetNerve (P : Type 0) [PartialOrder P] : SSet.{1} :=
  nerve (ULift.{1, 0} P)

private def monotoneNerveMap {P Q : Type 0} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} (hf : Monotone f) : posetNerve P ⟶ posetNerve Q :=
  nerveMap (show Monotone (fun x : ULift.{1, 0} P ↦ ULift.up.{1, 0} (f x.down)) from
    fun _ _ h ↦ hf h).functor

private theorem posetNerve_isKappaAccessible {P : Type 0} [PartialOrder P]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ) :
    IsKappaAccessibleQuasicategory.{1, 0, 0} (posetNerve P) κ :=
  isKappaAccessibleQuasicategory_of_smallPoset hκ hP
    (SSet.categoricalEquivalences.id_mem (posetNerve P))

private theorem posetNerve_isAccessible {P : Type 0} [PartialOrder P]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ) :
    IsAccessibleQuasicategory.{0, 1} (posetNerve P) :=
  let hAcc := posetNerve_isKappaAccessible hκ hP
  ⟨locallySmall_of_isKappaAccessible hAcc, κ, hAcc⟩

private theorem posetNerve_isSmallKappaContinuous {P Q : Type 0} [PartialOrder P] [PartialOrder Q]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) (hP : HasCardinalLT P κ)
    (F : posetNerve P ⟶ posetNerve Q) :
    IsSmallKappaContinuous.{1, 0, 0} F κ := by
  have hAcc := posetNerve_isKappaAccessible hκ hP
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

/-! ### 1. Positive witness: accessible functor `boolToFin3 : Bool ⟶ Fin 3` -/

private def boolToFin3Fn (b : Bool) : Fin 3 :=
  if b then 2 else 0

private theorem boolToFin3Fn_monotone : Monotone boolToFin3Fn := by
  intro a b hab
  cases a <;> cases b <;> simp [boolToFin3Fn] at hab ⊢
  exact absurd hab (by decide)

private def boolToFin3 : posetNerve Bool ⟶ posetNerve (Fin 3) :=
  monotoneNerveMap boolToFin3Fn_monotone

private theorem boolNerve_isKappaAccessible_aleph0 :
    IsKappaAccessibleQuasicategory.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0} :=
  posetNerve_isKappaAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 Bool)

private theorem fin3Nerve_isKappaAccessible_aleph0 :
    IsKappaAccessibleQuasicategory.{1, 0, 0} (posetNerve (Fin 3)) Cardinal.aleph0.{0} :=
  posetNerve_isKappaAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 (Fin 3))

private theorem boolToFin3_isSmallKappaContinuous_aleph0 :
    IsSmallKappaContinuous.{1, 0, 0} boolToFin3 Cardinal.aleph0.{0} :=
  posetNerve_isSmallKappaContinuous Cardinal.isRegular_aleph0
    (hasCardinalLT_finite_aleph0 Bool) boolToFin3

private theorem boolToFin3_isAccessibleFunctor : IsAccessibleFunctor boolToFin3 :=
  ⟨Cardinal.aleph0.{0}, boolToFin3_isSmallKappaContinuous_aleph0⟩

/-- Positive witness exercising the full combined HTT Remark 5.4.2.13 capstone theorem on
`boolToFin3 : nerve (ULift Bool) ⟶ nerve (ULift (Fin 3))`. -/
example :
    ∃ κ : Cardinal.{0}, κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{1, 0, 0} (posetNerve Bool) κ ∧
      IsKappaAccessibleQuasicategory.{1, 0, 0} (posetNerve (Fin 3)) κ ∧
      IsSmallKappaContinuous.{1, 0, 0} boolToFin3 κ ∧
      (∀ x : (posetNerve Bool) _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} κ x →
          IsKappaCompactObject.{1, 0, 0} κ (boolToFin3.app (op ⦋0⦌) x)) ∧
      FullInclusionKanExtension.IsPointwiseLeftKan
        (kappaCompactProperty.{1, 0, 0} (posetNerve Bool) κ) boolToFin3 ∧
      (∀ G : posetNerve Bool ⟶ posetNerve (Fin 3),
        IsSmallKappaContinuous.{1, 0, 0} G κ →
        AreHomotopic
          ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) κ).ι ≫ boolToFin3)
          ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) κ).ι ≫ G) →
        AreHomotopic boolToFin3 G) :=
  accessibleFunctor_smallData_and_determination
    (posetNerve_isAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 Bool))
    (posetNerve_isAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 (Fin 3)))
    boolToFin3_isAccessibleFunctor

/-- Concrete witness at `κ = ℵ₀` using `maps_kappaCompact_of_hasSharpCardinalBound` and
`cardinalPower_lt_of_lt_aleph0` (`HasSharpCardinalBound ℵ₀ ℵ₀`). -/
example :
    IsKappaAccessibleQuasicategory.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0} ∧
      IsKappaAccessibleQuasicategory.{1, 0, 0} (posetNerve (Fin 3)) Cardinal.aleph0.{0} ∧
      IsSmallKappaContinuous.{1, 0, 0} boolToFin3 Cardinal.aleph0.{0} ∧
      ∀ x : (posetNerve Bool) _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} x →
          IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (boolToFin3.app (op ⦋0⦌) x) :=
  maps_kappaCompact_of_hasSharpCardinalBound
    boolNerve_isKappaAccessible_aleph0
    fin3Nerve_isKappaAccessible_aleph0
    boolToFin3_isSmallKappaContinuous_aleph0
    le_rfl
    (fun x _ ↦ posetNerve_isKappaCompact Cardinal.isRegular_aleph0
      (hasCardinalLT_finite_aleph0 (Fin 3)) (boolToFin3.app (op ⦋0⦌) x))
    Cardinal.isRegular_aleph0
    (cardinalPower_lt_of_lt_aleph0 Cardinal.isRegular_aleph0)

/-- Restriction `boolToFin3|_{C^{ℵ₀}}` commutes with inclusions, and `boolToFin3` is a left Kan
extension determined up to homotopy by its restriction to `C^{ℵ₀}`. -/
example :
    let hPres : ∀ x : (posetNerve Bool) _⦋0⦌,
        IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} x →
          IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} (boolToFin3.app (op ⦋0⦌) x) :=
      fun x _ ↦ posetNerve_isKappaCompact Cardinal.isRegular_aleph0
        (hasCardinalLT_finite_aleph0 (Fin 3)) (boolToFin3.app (op ⦋0⦌) x)
    restrictToKappaCompact.{1, 0, 0} boolToFin3 hPres ≫
        (kappaCompactObjects.{1, 0, 0} (posetNerve (Fin 3)) Cardinal.aleph0.{0}).ι =
      (kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι ≫ boolToFin3 ∧
    (FullInclusionKanExtension.identityLeftExtension
      (kappaCompactProperty.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0})
      boolToFin3).IsLeftKan ∧
    AreHomotopic boolToFin3 boolToFin3 :=
  ⟨restrictToKappaCompact_ι _ _,
   identityLeftExtension_isLeftKan_of_isSmallKappaContinuous
     boolNerve_isKappaAccessible_aleph0 boolToFin3_isSmallKappaContinuous_aleph0,
   areHomotopic_of_restrict_kappaCompact_eq
     boolNerve_isKappaAccessible_aleph0
     boolToFin3_isSmallKappaContinuous_aleph0
     boolToFin3_isSmallKappaContinuous_aleph0 rfl⟩

/-- Closure of accessible functors under identity and composition. -/
example : IsAccessibleFunctor (𝟙 (posetNerve Bool) ≫ boolToFin3) :=
  isAccessibleFunctor_comp
    (isAccessibleFunctor_id
      (posetNerve_isAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 Bool)))
    boolToFin3_isAccessibleFunctor

/-! ### 2. Positive witness: direct `Ind_{ℵ₀}(Δ[0])` determination -/

example :
    AreHomotopic
      (𝟙 (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1}))
      (𝟙 (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1})) := by
  have hCol := hasSmallKappaFilteredColimits_indObjects_indKanExtension
    (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} Cardinal.isRegular_aleph0
  let : (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1}).Quasicategory :=
    hCol.quasicategory
  have hId := isSmallKappaContinuous_id hCol
  exact areHomotopic_of_indObjects_restrict (Δ[0] : SSet.{0}) Cardinal.isRegular_aleph0
    hId hId (AreHomotopic.refl _)

/-- Distinct restrictions to the compact objects can be equivalent: the two constant functors
from the lifted Boolean poset to the free-living isomorphism have different endpoints. -/
example : ∃ F G : posetNerve Bool ⟶ SSet.coherentIso.{1},
    ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι ≫ F) ≠
      ((kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}).ι ≫ G) ∧
    AreHomotopic F G := by
  letI : (SSet.coherentIso.{1}).KanComplex := coherentIso_kanComplex
  letI : (SSet.coherentIso.{1}).Quasicategory := inferInstance
  let F : posetNerve Bool ⟶ SSet.coherentIso.{1} := SSet.const SSet.coherentIso.x₀
  let G : posetNerve Bool ⟶ SSet.coherentIso.{1} := SSet.const SSet.coherentIso.x₁
  have hCont (H : posetNerve Bool ⟶ SSet.coherentIso.{1}) :
      IsSmallKappaContinuous.{1, 0, 0} H Cardinal.aleph0.{0} :=
    ⟨boolNerve_isKappaAccessible_aleph0.1, inferInstance, fun {K} _ hK c hc ↦
      isColimitDiagram_comp_of_smallPoset hK
        ((hasCardinalLT_finite_aleph0 Bool).of_injective ULift.down ULift.down_injective)
        (SSet.categoricalEquivalences.id_mem (posetNerve Bool)) c hc H⟩
  let Cκ := kappaCompactObjects.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}
  let ι : (Cκ : SSet.{1}) ⟶ posetNerve Bool := Cκ.ι
  have hRestr : AreHomotopic (ι ≫ F) (ι ≫ G) := by
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      (S := SSet.coherentIso.{1}) coherentIso_isWeaklyContractible
      coherentIso_x₀_ne_x₁ _ _).2 ⟨CartesianMonoidalCategory.snd _ _, ?_, ?_⟩
    · simp only [CartesianMonoidalCategory.lift_snd, F, SSet.comp_const]
    · simp only [CartesianMonoidalCategory.lift_snd, G, SSet.comp_const]
  refine ⟨F, G, ?_, areHomotopic_of_areHomotopic_restrict_kappaCompact
    boolNerve_isKappaAccessible_aleph0 (hCont F) (hCont G) hRestr⟩
  let v : (posetNerve Bool) _⦋0⦌ := nerveEquiv.symm (ULift.up false)
  let b : (Cκ : SSet.{1}) _⦋0⦌ := ⟨v, (mem_fullSubcategory_obj_zero
    (kappaCompactProperty.{1, 0, 0} (posetNerve Bool) Cardinal.aleph0.{0}) v).2
      (posetNerve_isKappaCompact Cardinal.isRegular_aleph0
        (hasCardinalLT_finite_aleph0 Bool) v)⟩
  intro h
  change ι ≫ F = ι ≫ G at h
  simp only [F, G, SSet.comp_const] at h
  exact coherentIso_x₀_ne_x₁ (congrArg
    (fun f : (Cκ : SSet.{1}) ⟶ SSet.coherentIso.{1} ↦ f.app (op ⦋0⦌) b) h)

/-! ### 3. Negative / boundary control 1: `⊤` in `WithTop ℕ` is not `ℵ₀`-compact -/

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

/-- **Negative / boundary control 1 (cardinal enlargement is essential).**
`pointToTop : nerve (ULift PUnit) ⟶ nerve (ULift (WithTop ℕ))` is an `ℵ₀`-continuous functor
between accessible ∞-categories, and `()` is `ℵ₀`-compact, yet `pointToTop(()) = ⊤` is NOT
`ℵ₀`-compact. Enlarging to `κ = ℵ₁` restores `κ`-compact preservation. -/
example :
    IsAccessibleQuasicategory.{0, 1} (posetNerve PUnit) ∧
      IsAccessibleQuasicategory.{0, 1} withTopNatNerve ∧
      IsSmallKappaContinuous.{1, 0, 0} pointToTop Cardinal.aleph0.{0} ∧
      IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0} unitVertex ∧
      ¬ IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0.{0}
          (pointToTop.app (op ⦋0⦌) unitVertex) ∧
      IsKappaCompactObject.{1, 0, 0} aleph1 (pointToTop.app (op ⦋0⦌) unitVertex) :=
  ⟨posetNerve_isAccessible Cardinal.isRegular_aleph0 (hasCardinalLT_finite_aleph0 PUnit),
   posetNerve_isAccessible isRegular_aleph1 (hasCardinalLT_countable_aleph1 (WithTop ℕ)),
   posetNerve_isSmallKappaContinuous Cardinal.isRegular_aleph0
     (hasCardinalLT_finite_aleph0 PUnit) pointToTop,
   posetNerve_isKappaCompact Cardinal.isRegular_aleph0
     (hasCardinalLT_finite_aleph0 PUnit) unitVertex,
   by simpa [pointToTop, SSet.const_app] using not_isKappaCompactObject_top_aleph0,
   posetNerve_isKappaCompact isRegular_aleph1
     (hasCardinalLT_countable_aleph1 (WithTop ℕ)) _⟩

/-! ### 4. Negative / boundary control 2: `κ`-continuity is essential for determination by `C^κ` -/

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
  | coe n =>
    cases b <;> simp [topOnlyFn]

private def constFalseF : withTopNatNerve ⟶ posetNerve Bool :=
  monotoneNerveMap (fun _ _ _ ↦ le_rfl : Monotone constFalseFn)

private def topOnlyF : withTopNatNerve ⟶ posetNerve Bool :=
  monotoneNerveMap topOnlyFn_monotone

/-- `constFalseF` and `topOnlyF` agree strictly on all `ℵ₀`-compact objects of
`nerve (ULift (WithTop ℕ))`. -/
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

/-- `constFalseF` and `topOnlyF` are NOT homotopic (their values at `⊤` are `false ≠ true`). -/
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
/-- `topOnlyF` is NOT `ℵ₀`-continuous (it fails to preserve the colimit of `↑0 < ↑1 < ⋯` with
apex `⊤`). -/
private theorem not_isSmallKappaContinuous_topOnlyF_aleph0 :
    ¬ IsSmallKappaContinuous.{1, 0, 0} topOnlyF Cardinal.aleph0.{0} := by
  intro hCont
  let : FunctorToTypes.Small.{0} (posetNerve ℕ) := small_nerve_liftedPoset ℕ
  have hCol := hCont.preserves_colimit isKappaFiltered_natNerve_aleph0
    natChainCone natChainCone_isColimitDiagram
  rw [isColimitDiagram_nerve_iff] at hCol
  have hBound : ULift.up false ∈ upperBounds
      (Set.range (posetNerveEval (simplicialJoinInl (posetNerve ℕ) Δ[0] ≫ (natChainCone ≫ topOnlyF)))) := by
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

/-- **Negative / boundary control 2 (`κ`-continuity is essential for determination by `C^κ`).**
`constFalseF` and `topOnlyF` agree strictly on `C^{ℵ₀}`, yet `¬ AreHomotopic constFalseF topOnlyF`
and `¬ IsSmallKappaContinuous topOnlyF ℵ₀`. Meanwhile `topOnlyF` IS accessible (at `ℵ₁`), where
the restrictions to `C^{ℵ₁}` are no longer homotopic by `areHomotopic_of_areHomotopic_restrict_kappaCompact`. -/
example :
    (kappaCompactObjects.{1, 0, 0} withTopNatNerve Cardinal.aleph0.{0}).ι ≫ constFalseF =
      (kappaCompactObjects.{1, 0, 0} withTopNatNerve Cardinal.aleph0.{0}).ι ≫ topOnlyF ∧
    ¬ AreHomotopic constFalseF topOnlyF ∧
    ¬ IsSmallKappaContinuous.{1, 0, 0} topOnlyF Cardinal.aleph0.{0} ∧
    IsAccessibleFunctor topOnlyF ∧
    ¬ AreHomotopic
      ((kappaCompactObjects.{1, 0, 0} withTopNatNerve aleph1).ι ≫ constFalseF)
      ((kappaCompactObjects.{1, 0, 0} withTopNatNerve aleph1).ι ≫ topOnlyF) := by
  have hAcc := posetNerve_isKappaAccessible isRegular_aleph1
    (hasCardinalLT_countable_aleph1 (WithTop ℕ))
  have hF1 := posetNerve_isSmallKappaContinuous isRegular_aleph1
    (hasCardinalLT_countable_aleph1 (WithTop ℕ)) constFalseF
  have hG1 := posetNerve_isSmallKappaContinuous isRegular_aleph1
    (hasCardinalLT_countable_aleph1 (WithTop ℕ)) topOnlyF
  refine ⟨restrict_aleph0_eq, not_areHomotopic_constFalseF_topOnlyF,
    not_isSmallKappaContinuous_topOnlyF_aleph0, ⟨aleph1, hG1⟩, fun hRestr ↦
      not_areHomotopic_constFalseF_topOnlyF
        (areHomotopic_of_areHomotopic_restrict_kappaCompact hAcc hF1 hG1 hRestr)⟩

end

end HigherToposTheory.AccessibleFunctorSmallDataExamples
