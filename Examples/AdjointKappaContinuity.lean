module

import HigherToposTheory.Chapter5.AdjointKappaContinuity
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction

/-!
# Examples for HTT Proposition 5.5.7.2 (`AdjointKappaContinuity`)

1. **Positive witness**: a non-equivalence Galois connection between finite posets
   `Fin 2 ⇄ Fin 3` (`F(0) = 0, F(1) = 1`; `G(0) = 0, G(1) = 1, G(2) = 1`).
   Both nerves are `ℵ₀`-accessible, `F` preserves `ℵ₀`-compact objects, and
   HTT Proposition 5.5.7.2(2) deduces `ℵ₀`-continuity of the right adjoint `G`.
2. **Negative control**: a genuine Galois connection `Fin 2 ⇄ WithTop ℕ`
   (`F'(0) = 0, F'(1) = ⊤`; `G'(x) = 1` iff `x = ⊤`).
   Here `nerve (ULift (Fin 2))` is `ℵ₀`-accessible and `nerve (ULift (WithTop ℕ))`
   has all small `ℵ₀`-filtered colimits, yet `G'` fails to preserve the `ℕ`-indexed
   filtered colimit `⨆ n : ℕ = ⊤`. The contrapositive of HTT Proposition 5.5.7.2
   then yields that `F'` fails to preserve `ℵ₀`-compact objects and that
   `⊤ : WithTop ℕ` is not compact.
-/

open CategoryTheory Limits Opposite SSet
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.AdjointKappaContinuity

noncomputable section

private abbrev P2 : Type 1 := ULift.{1, 0} (Fin 2)
private abbrev P3 : Type 1 := ULift.{1, 0} (Fin 3)
private abbrev PNatTop : Type 1 := ULift.{1, 0} (WithTop ℕ)
private abbrev PNat : Type 1 := ULift.{1, 0} ℕ

private abbrev C2 : SSet.{1} := nerve P2
private abbrev C3 : SSet.{1} := nerve P3
private abbrev CNatTop : SSet.{1} := nerve PNatTop
private abbrev KNat : SSet.{1} := nerve PNat

private theorem accessible_C2 :
    IsKappaAccessibleQuasicategory.{1, 0, 0} C2 Cardinal.aleph0 := by
  have hFin : HasCardinalLT (Fin 2) Cardinal.aleph0.{0} := by
    simp [HasCardinalLT]
  exact isKappaAccessibleQuasicategory_of_smallPoset
    Cardinal.isRegular_aleph0 hFin (categoricalEquivalences.of_isIso (𝟙 C2))

private theorem accessible_C3 :
    IsKappaAccessibleQuasicategory.{1, 0, 0} C3 Cardinal.aleph0 := by
  have hFin : HasCardinalLT (Fin 3) Cardinal.aleph0.{0} := by
    simp [HasCardinalLT]
  exact isKappaAccessibleQuasicategory_of_smallPoset
    Cardinal.isRegular_aleph0 hFin (categoricalEquivalences.of_isIso (𝟙 C3))

private theorem allCompact_C3 (y : C3 _⦋0⦌) :
    IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 y := by
  have hFin : HasCardinalLT P3 Cardinal.aleph0.{0} := by
    simp [HasCardinalLT]
  exact isKappaCompactObject_of_smallPoset hFin
    (hasKappaFilteredColimits_nerve Cardinal.isRegular_aleph0 hFin)
    (categoricalEquivalences.of_isIso (𝟙 C3)) y

/-! ### Positive witness: `Fin 2 ⇄ Fin 3` -/

private def fPosMap (x : P2) : P3 := ⟨⟨x.down.val, by omega⟩⟩

private def gPosMap (y : P3) : P2 := ⟨if y.down = 0 then 0 else 1⟩

private theorem galois_pos : GaloisConnection fPosMap gPosMap := by
  rintro ⟨a⟩ ⟨b⟩
  fin_cases a <;> fin_cases b <;> decide

private abbrev FPos : C2 ⟶ C3 := nerveMap galois_pos.monotone_l.functor
private abbrev GPos : C3 ⟶ C2 := nerveMap galois_pos.monotone_u.functor

private theorem adj_pos : IsQuasicategoryLeftAdjoint FPos GPos :=
  isQuasicategoryLeftAdjoint_nerveMap galois_pos.adjunction

/-- Positive witness of HTT Proposition 5.5.7.2(2): the right adjoint `GPos : Fin 3 ⟶ Fin 2`
is `ℵ₀`-continuous because `C2` is `ℵ₀`-accessible, `C3` has small `ℵ₀`-filtered colimits,
and `FPos` preserves `ℵ₀`-compact objects. -/
theorem isSmallKappaContinuous_GPos :
    IsSmallKappaContinuous.{1, 0, 0} GPos Cardinal.aleph0 :=
  adj_pos.isSmallKappaContinuous_of_preserves_isKappaCompactObject
    accessible_C2 accessible_C3.1 fun x _ ↦ allCompact_C3 (FPos.app (op ⦋0⦌) x)

/-- Positive witness of HTT Proposition 5.5.7.2(1): conversely, `FPos` carries every `ℵ₀`-compact
object of `C2` to an `ℵ₀`-compact object of `C3`. -/
theorem preservesCompact_FPos (x : C2 _⦋0⦌) (hx : IsCompactObject.{1, 0} x) :
    IsCompactObject.{1, 0} (FPos.app (op ⦋0⦌) x) :=
  ((adj_pos.isSmallKappaContinuous_aleph0_iff_preserves_isCompactObject
    accessible_C2 accessible_C3.1).1 isSmallKappaContinuous_GPos) x hx

/-! ### Negative control: `Fin 2 ⇄ WithTop ℕ` -/

private theorem hasSmallFilteredColimits_CNatTop :
    HasSmallKappaFilteredColimits.{1, 0, 0} CNatTop Cardinal.aleph0 where
  quasicategory := inferInstance
  isRegular := Cardinal.isRegular_aleph0
  exists_colimit {K} _ _ d :=
    (hasSmallColimits_nerve_iff.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩) K d

private def fNegMap (x : P2) : PNatTop :=
  ⟨if x.down = 0 then ((0 : ℕ) : WithTop ℕ) else ⊤⟩

private def gNegMap (y : PNatTop) : P2 :=
  ⟨if y.down = ⊤ then 1 else 0⟩

private theorem galois_neg : GaloisConnection fNegMap gNegMap := by
  rintro ⟨a⟩ ⟨x⟩
  fin_cases a
  · cases x with
    | top => simp [fNegMap, gNegMap]
    | coe n =>
      change ((0 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) ↔
        (0 : Fin 2) ≤ (if (n : WithTop ℕ) = ⊤ then 1 else 0)
      simp
  · cases x with
    | top => simp [fNegMap, gNegMap]
    | coe n =>
      change (⊤ : WithTop ℕ) ≤ (n : WithTop ℕ) ↔
        (1 : Fin 2) ≤ (if (n : WithTop ℕ) = ⊤ then 1 else 0)
      simp

private abbrev FNeg : C2 ⟶ CNatTop := nerveMap galois_neg.monotone_l.functor
private abbrev GNeg : CNatTop ⟶ C2 := nerveMap galois_neg.monotone_u.functor

private theorem adj_neg : IsQuasicategoryLeftAdjoint FNeg GNeg :=
  isQuasicategoryLeftAdjoint_nerveMap galois_neg.adjunction

private theorem isKappaFiltered_KNat :
    IsKappaFiltered KNat Cardinal.aleph0.{0} := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun S hS ↦ ?_
  have hFin : S.Finite := by
    simp only [HasCardinalLT, Cardinal.lift_aleph0, Cardinal.lift_id'] at hS
    exact Cardinal.lt_aleph0_iff_set_finite.1 hS
  obtain ⟨m, hm⟩ := hFin.bddAbove (α := PNat)
  exact ⟨m, fun a ha ↦ hm ha⟩

/-- Negative control: `GNeg : nerve (ULift (WithTop ℕ)) ⟶ nerve (ULift (Fin 2))` is NOT
`ℵ₀`-continuous because it sends the `ℕ`-indexed filtered colimit `⨆ n = ⊤` to a cocone
of constant base `0` with apex `1 ≠ 0`. -/
theorem not_isSmallKappaContinuous_GNeg :
    ¬ IsSmallKappaContinuous.{1, 0, 0} GNeg Cardinal.aleph0 := by
  intro hCont
  let inc : PNat ⥤ PNatTop :=
    Monotone.functor (f := fun n : PNat ↦ (⟨(n.down : WithTop ℕ)⟩ : PNatTop)) fun _ _ h ↦
      WithTop.coe_le_coe.2 h
  let d : KNat ⟶ CNatTop := nerveMap inc
  let q : (Δ[0] : SSet.{1}) ⟶ CNatTop := SSet.const (ComposableArrows.mk₀ (⟨⊤⟩ : PNatTop))
  let c : simplicialJoin KNat (Δ[0] : SSet.{1}) ⟶ CNatTop :=
    (nervePosetJoinHomEquiv KNat Δ[0] PNatTop).symm
      ⟨(d, q), fun k _ ↦ by
        change ((posetNerveEval d k).down : WithTop ℕ) ≤ ⊤
        exact le_top⟩
  have hcL : simplicialJoinInl KNat (Δ[0] : SSet.{1}) ≫ c = d :=
    nervePosetJoinHomEquiv_symm_inl _
  have hcR : simplicialJoinInr KNat (Δ[0] : SSet.{1}) ≫ c = q :=
    nervePosetJoinHomEquiv_symm_inr _
  have hcCol : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff, hcL]
    have hApex : rightConeApex c = (⟨⊤⟩ : PNatTop) := by
      dsimp only [rightConeApex]
      change nerveEquiv ((simplicialJoinInr KNat (Δ[0] : SSet.{1}) ≫ c).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = ⟨⊤⟩
      rw [hcR]; rfl
    rw [hApex]
    refine ⟨fun y hy ↦ by obtain ⟨k, rfl⟩ := hy; exact le_top, fun u hu ↦ ?_⟩
    cases h : u.down with
    | top =>
      change (⊤ : WithTop ℕ) ≤ u.down
      rw [h]
    | coe m =>
      have hle := hu ⟨ComposableArrows.mk₀ (ULift.up (m + 1)), rfl⟩
      change WithTop.some (m + 1) ≤ u.down at hle
      rw [h] at hle
      exact absurd (WithTop.coe_le_coe.1 hle) (Nat.not_succ_le_self m)
  let : FunctorToTypes.Small.{0} KNat := small_nerve_liftedPoset ℕ
  have hImageCol : IsColimitDiagram (c ≫ GNeg) :=
    hCont.preserves_colimit isKappaFiltered_KNat c hcCol
  have hImageLUB := (isColimitDiagram_nerve_iff (c ≫ GNeg)).1 hImageCol
  have hApexG : rightConeApex (c ≫ GNeg) = (⟨1⟩ : P2) := by
    dsimp only [rightConeApex]
    change nerveEquiv (((simplicialJoinInr KNat (Δ[0] : SSet.{1}) ≫ c) ≫ GNeg).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = ⟨1⟩
    rw [hcR]; rfl
  rw [hApexG] at hImageLUB
  have hBound : (⟨1⟩ : P2) ≤ (⟨0⟩ : P2) := hImageLUB.2 fun y hy ↦ by
    obtain ⟨k, rfl⟩ := hy
    change gNegMap (posetNerveEval (simplicialJoinInl KNat (Δ[0] : SSet.{1}) ≫ c) k) ≤ ⟨0⟩
    rw [hcL]
    change (if ((k.obj 0).down : WithTop ℕ) = ⊤ then (1 : Fin 2) else 0) ≤ 0
    simp
  exact absurd hBound (by decide)

/-- By the contrapositive of HTT Proposition 5.5.7.2(2), `FNeg` cannot preserve `ℵ₀`-compact
objects, and in fact `⊤ : WithTop ℕ` is not `ℵ₀`-compact. -/
theorem not_isCompactObject_top_withTopNat :
    ¬ IsCompactObject.{1, 0} (C := CNatTop) (ComposableArrows.mk₀ (⟨⊤⟩ : PNatTop)) := by
  intro hTop
  apply not_isSmallKappaContinuous_GNeg
  refine (adj_neg.isSmallKappaContinuous_aleph0_iff_preserves_isCompactObject
    accessible_C2 hasSmallFilteredColimits_CNatTop).2 fun x _ ↦ ?_
  have h0Comp : IsCompactObject.{1, 0} (C := CNatTop)
      (ComposableArrows.mk₀ (⟨((0 : ℕ) : WithTop ℕ)⟩ : PNatTop)) := by
    let P1 : Type 1 := ULift.{1, 0} PUnit
    let C1 : SSet.{1} := nerve P1
    let g0 : GaloisConnection (fun _ : P1 ↦ (⟨((0 : ℕ) : WithTop ℕ)⟩ : PNatTop))
        (fun _ : PNatTop ↦ ⟨PUnit.unit⟩) := fun _ ⟨y⟩ ↦ by
      constructor <;> intro _
      · exact le_rfl
      · change ((0 : ℕ) : WithTop ℕ) ≤ y
        cases y with
        | top => exact le_top
        | coe n => exact WithTop.coe_le_coe.2 (Nat.zero_le n)
    have hAdj0 : IsQuasicategoryLeftAdjoint (nerveMap g0.monotone_l.functor)
        (nerveMap g0.monotone_u.functor) :=
      isQuasicategoryLeftAdjoint_nerveMap g0.adjunction
    have hG0 : IsSmallKappaContinuous.{1, 0, 0} (nerveMap g0.monotone_u.functor) Cardinal.aleph0 :=
      { domain := hasSmallFilteredColimits_CNatTop
        codomain := inferInstance
        preserves_colimit := fun _ c _ ↦ by
          rw [isColimitDiagram_nerve_iff]
          exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩ }
    have hFin1 : HasCardinalLT P1 Cardinal.aleph0.{0} := by
      simp [HasCardinalLT]
    have hPt : IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0
        (C := C1) (ComposableArrows.mk₀ (⟨PUnit.unit⟩ : P1)) :=
      isKappaCompactObject_of_smallPoset hFin1
        (hasKappaFilteredColimits_nerve Cardinal.isRegular_aleph0 hFin1)
        (categoricalEquivalences.of_isIso (𝟙 C1)) _
    exact (isCompactObject_iff_isKappaCompactObject _).2
      (hAdj0.preserves_isKappaCompactObject_of_isSmallKappaContinuous hG0 _ hPt)
  have hFin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hFin2 (x.obj 0).down with h0 | h1
  · have hx : x = ComposableArrows.mk₀ (⟨0⟩ : P2) :=
      ComposableArrows.ext (fun i ↦ by fin_cases i; exact ULift.ext h0) (by subsingleton)
    subst hx
    exact h0Comp
  · have hx : x = ComposableArrows.mk₀ (⟨1⟩ : P2) :=
      ComposableArrows.ext (fun i ↦ by fin_cases i; exact ULift.ext h1) (by subsingleton)
    subst hx
    exact hTop

end

end HigherToposTheory.Examples.AdjointKappaContinuity
