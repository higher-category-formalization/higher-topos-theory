module

public import HigherToposTheory.Chapter6.RankZeroLocalizationAccessibility

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport

/-!
# Moving controls and three-element sieve-nucleus witness for `RankZeroLocalizationAccessibility`

Validates `HigherToposTheory.Chapter6.RankZeroLocalizationAccessibility` (Hub `#4090`, HTT
Remark 6.4.1.2 at rank `n = 0`):

1. **Two-object chain site `nerve (Fin 2)` and its three-element sieve frame
   (`chainSite`, `lowerZero`, `chainLowerSetOrderIso`, `chainInfinitySieveOrderIso`)**:
   - Explicitly identifies `LowerSet (SieveSupport (nerve (Fin 2)))` and
     `InfinitySieve (nerve (Fin 2))` as order-isomorphic to the three-element chain `Fin 3`
     (`⊥ < lowerZero < ⊤`), hence finite (`HasCardinalLT (InfinitySieve chainSite) ℵ₀`).
2. **Nontrivial join-with-`{0}` nucleus `A ↦ A ⊔ lowerZero` (`ChainFixedSieve`,
   `chainJoinZeroReflection`, `chainJoinZero_nucleus_values`)**:
   - Sends `⊥ ↦ lowerZero` while fixing both `lowerZero` and `⊤`, so it is neither the identity
     localization (`nucleus ⊥ ≠ ⊥`) nor a constant collapse (`nucleus lowerZero ≠ nucleus ⊤`).
3. **Actual presheaf localization `(L, i)`, observed support values, and continuity on an infinite
   `ℕ`-indexed `ℵ₀`-filtered diagram (`chainLocalization_support_and_filtered_colimit`,
   `chainLocalization_ambient_isNTopos_zero`)**:
   - Uses `chainJoinZeroReflection.exists_presheafReflection_at_rank` to obtain the genuine
     left-exact reflector `L` and fully faithful right adjoint `i` on
     `(SubterminalPresheaves chainSite).toSSet`.
   - Evaluates the literal `presheaves.supportSieve` of `(L ≫ i)` on the three `presheaves.ofSieve`
     vertices (`⊥ ↦ lowerZero`, `lowerZero ↦ lowerZero`, `⊤ ↦ ⊤`), confirming `L ≫ i ≠ 𝟙 _`.
   - Constructs a non-constant `ℕ`-indexed `ℵ₀`-filtered diagram on `nerve (ULift.{1} ℕ)` stepping
     from support `⊥` at `0` to `lowerZero` for `n ≥ 1` (and a second 3-level diagram stepping
     `⊥ → lowerZero → ⊤`), proves colimit preservation under `L ≫ i` via
     `subterminalFunctor_isKappaContinuousOfSize` and `rankZeroFunctor_isKappaContinuousOfSize`,
     and deduces `IsLiteralZeroTopos` and `IsNTopos 0` via the same `(chainSite, L, i)` without any
     accessibility hypothesis.
4. **Infinite poset site `nerve ℕ` (`not_hasCardinalLT_infinitySieve_nerve_nat_aleph0`,
   `infiniteChain_rankZeroEndofunctor_accessible`)**:
   - Witnesses that `InfinitySieve (nerve ℕ)` violates `HasCardinalLT _ ℵ₀`, yet
     `exists_isKappaContinuousOfSize_rankZeroLocalization` and `isNTopos_zero_of_leftExactLocalization`
     automatically supply an uncountable regular `κ : Cardinal.{0}` making any rank-zero
     left-exact localization on `nerve ℕ` `κ`-continuous.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace RankZeroLocalizationAccessibilityExample

open HigherToposTheory

noncomputable section

/-! ### 1. Two-object chain site `nerve (Fin 2)` and its three-element sieve frame -/

/-- The two-object chain site `Δ[1] ≅ nerve (Fin 2)`. -/
abbrev chainSite : SSet.{0} := nerve (Fin 2)

/-- The proper nonempty sieve `{0}` on `nerve (Fin 2)` in the lower-set model. -/
def lowerZero : LowerSet (SieveSupport chainSite) :=
  principalLocaleSieve (Fin 2) 0

/-- Vertex `0` of `SieveSupport (nerve (Fin 2))`. -/
def chainPoint0 : SieveSupport chainSite :=
  (nerveSieveSupportOrderIso (Fin 2)).symm 0

/-- Vertex `1` of `SieveSupport (nerve (Fin 2))`. -/
def chainPoint1 : SieveSupport chainSite :=
  (nerveSieveSupportOrderIso (Fin 2)).symm 1

theorem chainPoint0_notMem_bot : chainPoint0 ∉ (⊥ : LowerSet (SieveSupport chainSite)) :=
  fun h ↦ h

theorem chainPoint1_notMem_bot : chainPoint1 ∉ (⊥ : LowerSet (SieveSupport chainSite)) :=
  fun h ↦ h

theorem chainPoint0_mem_top : chainPoint0 ∈ (⊤ : LowerSet (SieveSupport chainSite)) :=
  trivial

theorem chainPoint1_mem_top : chainPoint1 ∈ (⊤ : LowerSet (SieveSupport chainSite)) :=
  trivial

theorem chainPoint0_mem_lowerZero : chainPoint0 ∈ lowerZero := by
  change nerveSieveSupportOrderIso (Fin 2) ((nerveSieveSupportOrderIso (Fin 2)).symm 0) ≤ 0
  rw [OrderIso.apply_symm_apply]

theorem chainPoint1_notMem_lowerZero : chainPoint1 ∉ lowerZero := by
  change ¬ nerveSieveSupportOrderIso (Fin 2) ((nerveSieveSupportOrderIso (Fin 2)).symm 1) ≤ 0
  rw [OrderIso.apply_symm_apply]
  decide

theorem bot_ne_lowerZero : (⊥ : LowerSet (SieveSupport chainSite)) ≠ lowerZero := by
  intro h
  have : chainPoint0 ∈ (⊥ : LowerSet (SieveSupport chainSite)) :=
    h.symm ▸ chainPoint0_mem_lowerZero
  exact this

theorem lowerZero_ne_top : lowerZero ≠ (⊤ : LowerSet (SieveSupport chainSite)) := by
  intro h
  have : chainPoint1 ∈ lowerZero := h.symm ▸ trivial
  exact chainPoint1_notMem_lowerZero this

/-- Every lower set of `SieveSupport (nerve (Fin 2))` is `⊥`, `lowerZero`, or `⊤`. -/
theorem chain_lowerSet_trichotomy (A : LowerSet (SieveSupport chainSite)) :
    A = ⊥ ∨ A = lowerZero ∨ A = ⊤ := by
  classical
  by_cases h1 : chainPoint1 ∈ A
  · right; right
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hx : nerveSieveSupportOrderIso (Fin 2) x ≤ 1 := Fin.le_last _
    have hle : x ≤ chainPoint1 := by
      rw [← (nerveSieveSupportOrderIso (Fin 2)).map_rel_iff]
      simpa [chainPoint1] using hx
    exact A.lower' hle h1
  · by_cases h0 : chainPoint0 ∈ A
    · right; left
      ext x
      constructor
      · intro hx
        change nerveSieveSupportOrderIso (Fin 2) x ≤ 0
        rcases Fin.exists_fin_two.1 ⟨nerveSieveSupportOrderIso (Fin 2) x, rfl⟩ with h | h
        · exact h.le
        · exfalso
          have hx1 : x = chainPoint1 :=
            (nerveSieveSupportOrderIso (Fin 2)).injective (by simpa [chainPoint1] using h)
          exact h1 (hx1 ▸ hx)
      · intro hx
        have hx' : nerveSieveSupportOrderIso (Fin 2) x ≤ 0 := hx
        have hle : x ≤ chainPoint0 := by
          rw [← (nerveSieveSupportOrderIso (Fin 2)).map_rel_iff]
          simpa [chainPoint0] using hx'
        exact A.lower' hle h0
    · left
      ext x
      refine ⟨fun hx ↦ ?_, False.elim⟩
      rcases Fin.exists_fin_two.1 ⟨nerveSieveSupportOrderIso (Fin 2) x, rfl⟩ with h | h
      · have hx0 : x = chainPoint0 :=
          (nerveSieveSupportOrderIso (Fin 2)).injective (by simpa [chainPoint0] using h)
        exact h0 (hx0 ▸ hx)
      · have hx1 : x = chainPoint1 :=
          (nerveSieveSupportOrderIso (Fin 2)).injective (by simpa [chainPoint1] using h)
        exact h1 (hx1 ▸ hx)

/-- Map sending the three lower sets `⊥`, `lowerZero`, `⊤` of `SieveSupport (nerve (Fin 2))` to
`0, 1, 2 : Fin 3`. -/
def chainLowerSetToFin (A : LowerSet (SieveSupport chainSite)) : Fin 3 :=
  @ite _ (chainPoint1 ∈ A) (Classical.propDecidable _) 2
    (@ite _ (chainPoint0 ∈ A) (Classical.propDecidable _) 1 0)

theorem chainLowerSetToFin_bot : chainLowerSetToFin ⊥ = 0 := by
  simp [chainLowerSetToFin]

theorem chainLowerSetToFin_lowerZero : chainLowerSetToFin lowerZero = 1 := by
  simp [chainLowerSetToFin, chainPoint1_notMem_lowerZero, chainPoint0_mem_lowerZero]

theorem chainLowerSetToFin_top : chainLowerSetToFin ⊤ = 2 := by
  simp [chainLowerSetToFin]

/-- Order isomorphism between `LowerSet (SieveSupport (nerve (Fin 2)))` and the three-element
chain `Fin 3` (`0 ↦ ⊥`, `1 ↦ lowerZero`, `2 ↦ ⊤`). -/
def chainLowerSetOrderIso : LowerSet (SieveSupport chainSite) ≃o Fin 3 where
  toFun := chainLowerSetToFin
  invFun
    | ⟨0, _⟩ => ⊥
    | ⟨1, _⟩ => lowerZero
    | ⟨2, _⟩ => ⊤
  left_inv A := by
    rcases chain_lowerSet_trichotomy A with rfl | rfl | rfl
    · rw [chainLowerSetToFin_bot]
    · rw [chainLowerSetToFin_lowerZero]
    · rw [chainLowerSetToFin_top]
  right_inv
    | ⟨0, _⟩ => chainLowerSetToFin_bot
    | ⟨1, _⟩ => chainLowerSetToFin_lowerZero
    | ⟨2, _⟩ => chainLowerSetToFin_top
  map_rel_iff' {A B} := by
    change chainLowerSetToFin A ≤ chainLowerSetToFin B ↔ A ≤ B
    rcases chain_lowerSet_trichotomy A with rfl | rfl | rfl <;>
      rcases chain_lowerSet_trichotomy B with rfl | rfl | rfl
    · rw [chainLowerSetToFin_bot]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · rw [chainLowerSetToFin_bot, chainLowerSetToFin_lowerZero]
      exact ⟨fun _ ↦ bot_le, fun _ ↦ by decide⟩
    · rw [chainLowerSetToFin_bot, chainLowerSetToFin_top]
      exact ⟨fun _ ↦ bot_le, fun _ ↦ by decide⟩
    · rw [chainLowerSetToFin_lowerZero, chainLowerSetToFin_bot]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h chainPoint0_mem_lowerZero) id⟩
    · rw [chainLowerSetToFin_lowerZero]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · rw [chainLowerSetToFin_lowerZero, chainLowerSetToFin_top]
      exact ⟨fun _ ↦ le_top, fun _ ↦ by decide⟩
    · rw [chainLowerSetToFin_top, chainLowerSetToFin_bot]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h chainPoint0_mem_top) id⟩
    · rw [chainLowerSetToFin_top, chainLowerSetToFin_lowerZero]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (h chainPoint1_mem_top)
        chainPoint1_notMem_lowerZero⟩
    · rw [chainLowerSetToFin_top]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- The sieve order `InfinitySieve (nerve (Fin 2))` is order-isomorphic to `Fin 3`. -/
def chainInfinitySieveOrderIso : InfinitySieve chainSite ≃o Fin 3 :=
  (InfinitySieve.lowerSetOrderIso chainSite).trans chainLowerSetOrderIso

theorem hasCardinalLT_chainInfinitySieve_aleph0 :
    HasCardinalLT (InfinitySieve chainSite) Cardinal.aleph0.{0} := by
  let : Finite (InfinitySieve chainSite) := Finite.of_equiv (Fin 3) chainInfinitySieveOrderIso.symm.toEquiv
  exact (hasCardinalLT_aleph0_iff _).2 inferInstance

/-! ### 2. Nontrivial join-with-`{0}` nucleus `A ↦ A ⊔ lowerZero` -/

/-- The fixed-point poset `{ A | lowerZero ≤ A }` of the nucleus `A ↦ A ⊔ lowerZero`, consisting of
`lowerZero` and `⊤`. -/
abbrev ChainFixedSieve : Type 0 :=
  { A : LowerSet (SieveSupport chainSite) // lowerZero ≤ A }

/-- The nontrivial `SieveReflection` sending `A ↦ A ⊔ lowerZero` on `nerve (Fin 2)`. -/
def chainJoinZeroReflection : SieveReflection chainSite ChainFixedSieve where
  reflect A := ⟨A ⊔ lowerZero, le_sup_right⟩
  inclusion p := p.1
  adj A p := ⟨fun h ↦ le_sup_left.trans h, fun h ↦ sup_le h p.2⟩
  counit p := Subtype.ext (sup_eq_left.2 p.2)
  map_inf a b := by
    ext x
    exact and_or_right

/-- `chainJoinZeroReflection.nucleus` sends `⊥` to `lowerZero` and fixes both `lowerZero` and `⊤`,
so it is neither the identity nor a constant collapse. -/
theorem chainJoinZero_nucleus_values :
    chainJoinZeroReflection.nucleus ⊥ = lowerZero ∧
      chainJoinZeroReflection.nucleus lowerZero = lowerZero ∧
      chainJoinZeroReflection.nucleus ⊤ = ⊤ ∧
      chainJoinZeroReflection.nucleus ⊥ ≠ ⊥ ∧
      chainJoinZeroReflection.nucleus lowerZero ≠ chainJoinZeroReflection.nucleus ⊤ := by
  have hBot : chainJoinZeroReflection.nucleus ⊥ = lowerZero := bot_sup_eq lowerZero
  have hMid : chainJoinZeroReflection.nucleus lowerZero = lowerZero := sup_idem lowerZero
  have hTop : chainJoinZeroReflection.nucleus ⊤ = ⊤ := top_sup_eq lowerZero
  exact ⟨hBot, hMid, hTop, hBot.symm ▸ bot_ne_lowerZero.symm,
    by rw [hMid, hTop]; exact lowerZero_ne_top⟩

/-! ### 3. Observed support values and continuity on an infinite `ℵ₀`-filtered diagram -/

/-- The three distinct sieves `S₀ < S₁ < S₂` in `InfinitySieve (nerve (Fin 2))`. -/
def sieveBot : InfinitySieve chainSite :=
  (InfinitySieve.lowerSetOrderIso chainSite).symm ⊥

def sieveZero : InfinitySieve chainSite :=
  (InfinitySieve.lowerSetOrderIso chainSite).symm lowerZero

def sieveTop : InfinitySieve chainSite :=
  (InfinitySieve.lowerSetOrderIso chainSite).symm ⊤

/-- The three corresponding subterminal presheaf vertices in `(SubterminalPresheaves chainSite).toSSet`. -/
def subterminalOfSieveVertex (S : InfinitySieve chainSite) :
    (SubterminalPresheaves chainSite).toSSet _⦋0⦌ :=
  ⟨presheaves.ofSieve S, (mem_fullSubcategory_obj_zero _ _).2 (presheaves.ofSieve_isTruncatedObject S)⟩

/-- `nerve (ULift.{1} ℕ)` is `ℵ₀`-filtered in `SSet.{1}`. -/
theorem isKappaFiltered_nerve_ulift_nat :
    IsKappaFiltered (nerve (ULift.{1} ℕ)) Cardinal.aleph0.{0} := by
  rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro S hS
  have hFin : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
  let : Fintype S := Fintype.ofFinite S
  refine ⟨ULift.up (Finset.univ.sup fun s : S ↦ s.1.down), fun a ha ↦ ?_⟩
  exact Finset.le_sup (f := fun s : S ↦ s.1.down) (Finset.mem_univ ⟨a, ha⟩)

/-- Non-constant monotone `ℕ`-sequence in `InfinitySieve (nerve (Fin 2))` starting at `sieveBot`
for `n = 0` and stepping to the proper sieve `sieveZero` for `n ≥ 1`. -/
def stepToZeroSeq : ULift.{1} ℕ →o ULift.{1} (InfinitySieve chainSite) where
  toFun n := ULift.up (match n.down with
    | 0 => sieveBot
    | _ + 1 => sieveZero)
  monotone' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    have hab' : a ≤ b := hab
    have h01 : sieveBot ≤ sieveZero :=
      (InfinitySieve.lowerSetOrderIso chainSite).symm.monotone bot_le
    match a, b with
    | 0, 0 => exact le_rfl
    | 0, _ + 1 => exact h01
    | _ + 1, 0 => omega
    | _ + 1, _ + 1 => exact le_rfl

/-- Three-stage monotone `ℕ`-sequence visiting all three sieves `sieveBot < sieveZero < sieveTop`. -/
def threeStageSeq : ULift.{1} ℕ →o ULift.{1} (InfinitySieve chainSite) where
  toFun n := ULift.up (match n.down with
    | 0 => sieveBot
    | 1 => sieveZero
    | _ + 2 => sieveTop)
  monotone' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    have hab' : a ≤ b := hab
    have h01 : sieveBot ≤ sieveZero :=
      (InfinitySieve.lowerSetOrderIso chainSite).symm.monotone bot_le
    have h12 : sieveZero ≤ sieveTop :=
      (InfinitySieve.lowerSetOrderIso chainSite).symm.monotone le_top
    match a, b with
    | 0, 0 => exact le_rfl
    | 0, 1 => exact h01
    | 0, _ + 2 => exact h01.trans h12
    | 1, 0 => omega
    | 1, 1 => exact le_rfl
    | 1, _ + 2 => exact h12
    | _ + 2, 0 => omega
    | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact le_rfl

/-- Main moving control on `nerve (Fin 2)`:
1. The presheaf localization `(L, i)` associated to `chainJoinZeroReflection` shifts the support
   of `subterminalOfSieveVertex sieveBot` from `sieveBot` to `sieveZero`, fixes `sieveZero`, and
   fixes `sieveTop` (`sieveZero ≠ sieveTop`, `sieveBot ≠ sieveZero`, so `L ≫ i` is neither `𝟙`
   nor constant).
2. On an actual non-constant `ℕ`-indexed `ℵ₀`-filtered colimit cone `c` in
   `(SubterminalPresheaves chainSite).toSSet` stepping from support `sieveBot` at stage `0` to
   `sieveZero` at stages `n + 1` (and likewise on a 3-stage cone stepping
   `sieveBot → sieveZero → sieveTop`), `subterminalFunctor_isKappaContinuousOfSize` proves
   `IsColimitDiagram (c ≫ (L ≫ i))`.
3. `isLiteralZeroTopos_of_leftExactLocalization` witnesses `IsLiteralZeroTopos` directly from
   `(chainSite, L, i)` with zero accessibility premise. -/
theorem chainLocalization_support_and_filtered_colimit :
    let L := chainJoinZeroReflection.presheafReflector
    ∃ i : nerve (ULift.{1} ChainFixedSieve) ⟶ (SubterminalPresheaves chainSite).toSSet,
      IsQuasicategoryLeftAdjoint L i ∧
      SimplicialMap.IsFullyFaithful i ∧
      IsLeftExact L ∧
      presheaves.supportSieve (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveBot)).val) =
        sieveZero ∧
      presheaves.supportSieve (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveZero)).val) =
        sieveZero ∧
      presheaves.supportSieve (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveTop)).val) =
        sieveTop ∧
      sieveBot ≠ sieveZero ∧
      sieveZero ≠ sieveTop ∧
      (L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveBot) ≠
        subterminalOfSieveVertex sieveBot ∧
      (∃ c : simplicialRightCone (nerve (ULift.{1} ℕ)) ⟶
          (SubterminalPresheaves chainSite).toSSet,
        IsColimitDiagram c ∧
        IsColimitDiagram (c ≫ (L ≫ i)) ∧
        posetNerveEval (simplicialRightConeDiagram.app _ ≫ c ≫
          presheaves.subterminalSupportMap chainSite) (nerveEquiv.symm (ULift.up 0)) =
            ULift.up sieveBot ∧
        posetNerveEval (simplicialRightConeDiagram.app _ ≫ c ≫
          presheaves.subterminalSupportMap chainSite) (nerveEquiv.symm (ULift.up 1)) =
            ULift.up sieveZero ∧
        posetNerveEval (simplicialRightConePoint.app _ ≫ c ≫
          presheaves.subterminalSupportMap chainSite) (stdSimplex.obj₀Equiv.symm 0) =
            ULift.up sieveZero) ∧
      (∃ c₃ : simplicialRightCone (nerve (ULift.{1} ℕ)) ⟶
          (SubterminalPresheaves chainSite).toSSet,
        IsColimitDiagram c₃ ∧
        IsColimitDiagram (c₃ ≫ (L ≫ i)) ∧
        posetNerveEval (simplicialRightConePoint.app _ ≫ c₃ ≫
          presheaves.subterminalSupportMap chainSite) (stdSimplex.obj₀Equiv.symm 0) =
            ULift.up sieveTop) ∧
      IsLiteralZeroTopos (nerve (ULift.{1} ChainFixedSieve)) := by
  intro L
  have hS : HasCardinalLT (InfinitySieve chainSite) Cardinal.aleph0.{0} :=
    hasCardinalLT_chainInfinitySieve_aleph0
  have hP : HasCardinalLT ChainFixedSieve Cardinal.aleph0.{0} := by
    let : Finite (LowerSet (SieveSupport chainSite)) :=
      Finite.of_equiv (Fin 3) chainLowerSetOrderIso.symm.toEquiv
    exact (hasCardinalLT_aleph0_iff _).2 inferInstance
  obtain ⟨i, hi, _, hAdj, hFF, _, _, _⟩ :=
    chainJoinZeroReflection.exists_presheafReflection_at_rank Cardinal.isRegular_aleph0 hS hP
  have hLex : IsLeftExact L := chainJoinZeroReflection.presheafReflector_isLeftExact
  -- Helper computing `supportSieve` of `(L ≫ i)` on any `subterminalOfSieveVertex S`:
  have hSupp (S : InfinitySieve chainSite) :
      presheaves.supportSieve (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex S)).val) =
        (InfinitySieve.lowerSetOrderIso chainSite).symm
          (chainJoinZeroReflection.nucleus (InfinitySieve.lowerSetOrderIso chainSite S)) := by
    have hv := presheaves.subterminalSupportMap_vertex chainSite
      ((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex S))
    have hComp : (L ≫ i) ≫ presheaves.subterminalSupportMap chainSite =
        L ≫ nerveMap chainJoinZeroReflection.liftedInclusion.monotone.functor := by
      rw [Category.assoc, hi]
    have hv' : posetNerveEval ((L ≫ i) ≫ presheaves.subterminalSupportMap chainSite)
        (subterminalOfSieveVertex S) =
        ULift.up (presheaves.supportSieve
          (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex S)).val)) := hv
    rw [hComp] at hv'
    have hEvalL : posetNerveEval (L ≫ nerveMap
        chainJoinZeroReflection.liftedInclusion.monotone.functor) (subterminalOfSieveVertex S) =
        ULift.up ((InfinitySieve.lowerSetOrderIso chainSite).symm
          (chainJoinZeroReflection.nucleus (InfinitySieve.lowerSetOrderIso chainSite S))) := by
      let v := subterminalOfSieveVertex S
      have h0 : nerveEquiv ((presheaves.subterminalSupportMap chainSite).app (op ⦋0⦌) v) =
          ULift.up S := by
        have h0' := presheaves.subterminalSupportMap_vertex chainSite v
        dsimp [posetNerveEval] at h0'
        rw [h0']
        exact congrArg ULift.up (presheaves.supportSieve_ofSieve S)
      change chainJoinZeroReflection.liftedInclusion
        (chainJoinZeroReflection.liftedReflect
          (SieveReflection.liftedSieveOrderIso chainSite
            (nerveEquiv ((presheaves.subterminalSupportMap chainSite).app (op ⦋0⦌) v)))) = _
      rw [h0]
      rfl
    exact ULift.up.inj (hv'.symm.trans hEvalL)
  obtain ⟨hNBot, hNMid, hNTop, _, _⟩ := chainJoinZero_nucleus_values
  have hSBot : presheaves.supportSieve
      (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveBot)).val) = sieveZero := by
    rw [hSupp sieveBot]
    simp [sieveBot, sieveZero, hNBot]
  have hSMid : presheaves.supportSieve
      (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveZero)).val) = sieveZero := by
    rw [hSupp sieveZero]
    simp [sieveZero, hNMid]
  have hSTop : presheaves.supportSieve
      (((L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveTop)).val) = sieveTop := by
    rw [hSupp sieveTop]
    simp [sieveTop, hNTop]
  have hBotNeZero : sieveBot ≠ sieveZero := fun h ↦
    bot_ne_lowerZero ((InfinitySieve.lowerSetOrderIso chainSite).symm.injective.eq_iff.mp h)
  have hZeroNeTop : sieveZero ≠ sieveTop := fun h ↦
    lowerZero_ne_top ((InfinitySieve.lowerSetOrderIso chainSite).symm.injective.eq_iff.mp h)
  have hMoveBot : (L ≫ i).app (op ⦋0⦌) (subterminalOfSieveVertex sieveBot) ≠
      subterminalOfSieveVertex sieveBot := by
    intro hEq
    have h1 := congrArg (fun v ↦ presheaves.supportSieve v.val) hEq
    rw [hSBot] at h1
    dsimp [subterminalOfSieveVertex] at h1
    rw [presheaves.supportSieve_ofSieve] at h1
    exact hBotNeZero h1.symm
  -- Lift actual infinite `ℕ`-indexed colimit cones along a section of `subterminalSupportMap`:
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (presheaves.subterminalSupportMap_trivialKanFibrations chainSite)
  let K := nerve (ULift.{1} ℕ)
  let : FunctorToTypes.Small.{0} K := small_nerve_liftedPoset ℕ
  have hKFilt : IsKappaFiltered K Cardinal.aleph0.{0} := isKappaFiltered_nerve_ulift_nat
  have hContSize : IsKappaContinuousOfSize (L ≫ i) Cardinal.aleph0.{0} :=
    subterminalFunctor_isKappaContinuousOfSize chainSite (L ≫ i) Cardinal.isRegular_aleph0 hS
  -- Cone 1: `stepToZeroSeq` (`0 ↦ sieveBot`, `n + 1 ↦ sieveZero`, apex `sieveZero`)
  let p₁ : K ⟶ nerve (ULift.{1} (InfinitySieve chainSite)) :=
    nerveMap stepToZeroSeq.monotone.functor
  let pt₁ : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} (InfinitySieve chainSite)) :=
    SSet.const (nerveEquiv.symm (ULift.up sieveZero))
  have hp₁ : ∀ y z, posetNerveEval p₁ y ≤ posetNerveEval pt₁ z := by
    intro y z
    change stepToZeroSeq (nerveEquiv y) ≤ nerveEquiv (pt₁.app (op ⦋0⦌) z)
    have hz : nerveEquiv (pt₁.app (op ⦋0⦌) z) = ULift.up sieveZero :=
      Equiv.apply_symm_apply nerveEquiv (ULift.up sieveZero)
    rw [hz]
    rcases nerveEquiv y with ⟨_ | n⟩
    · exact (InfinitySieve.lowerSetOrderIso chainSite).symm.monotone bot_le
    · exact le_rfl
  let c₁₀ : simplicialRightCone K ⟶ nerve (ULift.{1} (InfinitySieve chainSite)) :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) _).symm ⟨(p₁, pt₁), hp₁⟩
  have hBase₁ : simplicialRightConeDiagram.app K ≫ c₁₀ = p₁ :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint₁ : simplicialRightConePoint.app K ≫ c₁₀ = pt₁ :=
    nervePosetJoinHomEquiv_symm_inr _
  have hc₁₀ : IsColimitDiagram c₁₀ := by
    apply (isColimitDiagram_nerve_iff c₁₀).2
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c₁₀)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ c₁₀) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase₁, hPoint₁]
    apply IsGreatest.isLUB
    refine ⟨⟨nerveEquiv.symm (ULift.up 1), ?_⟩, ?_⟩
    · change stepToZeroSeq (nerveEquiv (nerveEquiv.symm (ULift.up (1 : ℕ)))) =
        nerveEquiv (nerveEquiv.symm (ULift.up sieveZero))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · rintro _ ⟨y, rfl⟩
      exact hp₁ y (stdSimplex.obj₀Equiv.symm 0)
  let c₁ : simplicialRightCone K ⟶ (SubterminalPresheaves chainSite).toSSet := c₁₀ ≫ s
  have hc₁_supp : c₁ ≫ presheaves.subterminalSupportMap chainSite = c₁₀ := by
    dsimp [c₁]; rw [Category.assoc, hs, Category.comp_id]
  have hc₁ : IsColimitDiagram c₁ :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (presheaves.subterminalSupportMap_categoricalEquivalence chainSite) c₁).1
        ((congrArg (IsColimitDiagram (K := K)) hc₁_supp).mpr hc₁₀)
  -- Cone 2: `threeStageSeq` (`0 ↦ sieveBot`, `1 ↦ sieveZero`, `n + 2 ↦ sieveTop`, apex `sieveTop`)
  let p₃ : K ⟶ nerve (ULift.{1} (InfinitySieve chainSite)) :=
    nerveMap threeStageSeq.monotone.functor
  let pt₃ : (Δ[0] : SSet.{1}) ⟶ nerve (ULift.{1} (InfinitySieve chainSite)) :=
    SSet.const (nerveEquiv.symm (ULift.up sieveTop))
  have hp₃ : ∀ y z, posetNerveEval p₃ y ≤ posetNerveEval pt₃ z := by
    intro y z
    change threeStageSeq (nerveEquiv y) ≤ nerveEquiv (pt₃.app (op ⦋0⦌) z)
    have hz : nerveEquiv (pt₃.app (op ⦋0⦌) z) = ULift.up sieveTop :=
      Equiv.apply_symm_apply nerveEquiv (ULift.up sieveTop)
    rw [hz]
    rcases nerveEquiv y with ⟨_ | _ | n⟩
    · exact (InfinitySieve.lowerSetOrderIso chainSite).symm.monotone bot_le
    · exact (InfinitySieve.lowerSetOrderIso chainSite).symm.monotone le_top
    · exact le_rfl
  let c₃₀ : simplicialRightCone K ⟶ nerve (ULift.{1} (InfinitySieve chainSite)) :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) _).symm ⟨(p₃, pt₃), hp₃⟩
  have hBase₃ : simplicialRightConeDiagram.app K ≫ c₃₀ = p₃ :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint₃ : simplicialRightConePoint.app K ≫ c₃₀ = pt₃ :=
    nervePosetJoinHomEquiv_symm_inr _
  have hc₃₀ : IsColimitDiagram c₃₀ := by
    apply (isColimitDiagram_nerve_iff c₃₀).2
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c₃₀)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ c₃₀) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase₃, hPoint₃]
    apply IsGreatest.isLUB
    refine ⟨⟨nerveEquiv.symm (ULift.up 2), ?_⟩, ?_⟩
    · change threeStageSeq (nerveEquiv (nerveEquiv.symm (ULift.up (2 : ℕ)))) =
        nerveEquiv (nerveEquiv.symm (ULift.up sieveTop))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    · rintro _ ⟨y, rfl⟩
      exact hp₃ y (stdSimplex.obj₀Equiv.symm 0)
  let c₃ : simplicialRightCone K ⟶ (SubterminalPresheaves chainSite).toSSet := c₃₀ ≫ s
  have hc₃_supp : c₃ ≫ presheaves.subterminalSupportMap chainSite = c₃₀ := by
    dsimp [c₃]; rw [Category.assoc, hs, Category.comp_id]
  have hc₃ : IsColimitDiagram c₃ :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (presheaves.subterminalSupportMap_categoricalEquivalence chainSite) c₃).1
        ((congrArg (IsColimitDiagram (K := K)) hc₃_supp).mpr hc₃₀)
  refine ⟨i, hAdj, hFF, hLex, hSBot, hSMid, hSTop, hBotNeZero, hZeroNeTop, hMoveBot,
    ⟨c₁, hc₁, hContSize.preserves_colimit hKFilt c₁ hc₁, ?_, ?_, ?_⟩,
    ⟨c₃, hc₃, hContSize.preserves_colimit hKFilt c₃ hc₃, ?_⟩,
    isLiteralZeroTopos_of_leftExactLocalization chainSite L i hAdj hFF hLex⟩
  · rw [hc₁_supp, hBase₁]
    change stepToZeroSeq (nerveEquiv (nerveEquiv.symm (ULift.up 0))) = ULift.up sieveBot
    rw [Equiv.apply_symm_apply]; rfl
  · rw [hc₁_supp, hBase₁]
    change stepToZeroSeq (nerveEquiv (nerveEquiv.symm (ULift.up 1))) = ULift.up sieveZero
    rw [Equiv.apply_symm_apply]; rfl
  · rw [hc₁_supp, hPoint₁]
    exact Equiv.apply_symm_apply nerveEquiv (ULift.up sieveZero)
  · rw [hc₃_supp, hPoint₃]
    exact Equiv.apply_symm_apply nerveEquiv (ULift.up sieveTop)

/-- Transporting `(L, i)` across `rankZeroPresheavesAmbientIso chainSite` exercises
`rankZeroEndofunctor_isKappaContinuousOfSize` and `isNTopos_zero_of_leftExactLocalization` directly
on the ambient `IsNTopos.{0, 1} 0` source category without any accessibility hypothesis. -/
theorem chainLocalization_ambient_isNTopos_zero :
    IsNTopos.{0, 1} 0 (nerve (ULift.{1} ChainFixedSieve)) := by
  have hS : HasCardinalLT (InfinitySieve chainSite) Cardinal.aleph0.{0} :=
    hasCardinalLT_chainInfinitySieve_aleph0
  have hP : HasCardinalLT ChainFixedSieve Cardinal.aleph0.{0} := by
    let : Finite (LowerSet (SieveSupport chainSite)) :=
      Finite.of_equiv (Fin 3) chainLowerSetOrderIso.symm.toEquiv
    exact (hasCardinalLT_aleph0_iff _).2 inferInstance
  obtain ⟨i, _, _, hAdj, hFF, _, _, hLim⟩ :=
    chainJoinZeroReflection.exists_presheafReflection_at_rank Cardinal.isRegular_aleph0 hS hP
  let e := rankZeroPresheavesAmbientIso chainSite
  let L' := e.hom ≫ chainJoinZeroReflection.presheafReflector
  let R' := i ≫ e.inv
  have hAdj' : IsQuasicategoryLeftAdjoint L' R' :=
    IsQuasicategoryLeftAdjoint.of_endpointIso hAdj e (Iso.refl _)
      (Category.comp_id _).symm (by simp [R'])
  have hFF' : SimplicialMap.IsFullyFaithful R' :=
    (SimplicialMap.postcomp_geometricEquivalence_iff i e.inv
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1.2 hFF
  have hLex' : IsLeftExact L' := by
    rw [isLeftExact_iff_preservesFiniteLimitDiagrams
      (isNTopos_truncatedPresheaves.{0, 1} chainSite 0).admitsFiniteColimits_op]
    intro K _ q hq
    have hqe : IsLimitDiagram (q ≫ e.hom) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso e.hom) q).2 hq
    exact (congrArg (IsLimitDiagram (K := K)) (Category.assoc q e.hom _)).mp
      (hLim K (q ≫ e.hom) hqe)
  have _hCont : IsKappaContinuousOfSize (L' ≫ R') Cardinal.aleph0.{0} :=
    rankZeroEndofunctor_isKappaContinuousOfSize chainSite (L' ≫ R') Cardinal.isRegular_aleph0 hS
  exact isNTopos_zero_of_leftExactLocalization chainSite L' R' hAdj' hFF' hLex'

/-! ### 4. Infinite poset site `nerve ℕ` — failure of `ℵ₀` bound and automatic regular rank -/

/-- On the infinite chain site `nerve ℕ`, `InfinitySieve (nerve ℕ)` is infinite, so `κ = ℵ₀`
violates `HasCardinalLT (InfinitySieve (nerve ℕ)) ℵ₀`. -/
theorem not_hasCardinalLT_infinitySieve_nerve_nat_aleph0 :
    ¬ HasCardinalLT (InfinitySieve (nerve ℕ)) Cardinal.aleph0.{0} := by
  rw [hasCardinalLT_aleph0_iff]
  intro hFin
  let f : ℕ → InfinitySieve (nerve ℕ) := fun n ↦
    (InfinitySieve.lowerSetOrderIso (nerve ℕ)).symm (principalLocaleSieve ℕ n)
  have hf : Function.Injective f := by
    intro m n hmn
    have hLow : principalLocaleSieve ℕ m = principalLocaleSieve ℕ n :=
      (InfinitySieve.lowerSetOrderIso (nerve ℕ)).symm.injective hmn
    have hm : (nerveSieveSupportOrderIso ℕ).symm m ∈ principalLocaleSieve ℕ n := by
      rw [← hLow]
      change nerveSieveSupportOrderIso ℕ ((nerveSieveSupportOrderIso ℕ).symm m) ≤ m
      rw [OrderIso.apply_symm_apply]
    have hn : (nerveSieveSupportOrderIso ℕ).symm n ∈ principalLocaleSieve ℕ m := by
      rw [hLow]
      change nerveSieveSupportOrderIso ℕ ((nerveSieveSupportOrderIso ℕ).symm n) ≤ n
      rw [OrderIso.apply_symm_apply]
    have hmn1 : m ≤ n := by
      change nerveSieveSupportOrderIso ℕ ((nerveSieveSupportOrderIso ℕ).symm m) ≤ n at hm
      rwa [OrderIso.apply_symm_apply] at hm
    have hnm1 : n ≤ m := by
      change nerveSieveSupportOrderIso ℕ ((nerveSieveSupportOrderIso ℕ).symm n) ≤ m at hn
      rwa [OrderIso.apply_symm_apply] at hn
    exact le_antisymm hmn1 hnm1
  let : Finite (InfinitySieve (nerve ℕ)) := hFin
  exact Infinite.not_finite (Finite.of_injective f hf)

/-- Despite `¬ HasCardinalLT (InfinitySieve (nerve ℕ)) ℵ₀`, every endofunctor `F` of the ambient
rank-zero presheaf category on `nerve ℕ` admits an uncountable regular `κ : Cardinal.{0}` strictly
bounding `InfinitySieve (nerve ℕ)` at which `F` satisfies `IsKappaContinuousOfSize F κ`. -/
theorem infiniteChain_rankZeroEndofunctor_accessible
    (F : (truncatedObjects (((0 : ℕ) : ℤ) - 1)
        (PresheafAmbient.presheaves.{0, 1} (nerve ℕ))).toSSet ⟶
      (truncatedObjects (((0 : ℕ) : ℤ) - 1)
        (PresheafAmbient.presheaves.{0, 1} (nerve ℕ))).toSSet) :
    ∃ κ : Cardinal.{0}, κ.IsRegular ∧ Cardinal.aleph0.{0} < κ ∧
      HasCardinalLT (InfinitySieve (nerve ℕ)) κ ∧ IsKappaContinuousOfSize F κ := by
  obtain ⟨κ, hκ, hS, _, _, hSize⟩ :=
    exists_regular_cardinal_rankZeroFunctor_isKappaContinuousOfSize (nerve ℕ) F
  have hLt : Cardinal.aleph0.{0} < κ := by
    by_contra hNotLt
    have hLe : κ ≤ Cardinal.aleph0.{0} := not_lt.mp hNotLt
    exact not_hasCardinalLT_infinitySieve_nerve_nat_aleph0 (hS.of_le hLe)
  exact ⟨κ, hκ, hLt, hS, hSize⟩

end

end RankZeroLocalizationAccessibilityExample