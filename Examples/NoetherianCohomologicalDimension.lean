module

import HigherToposTheory.Chapter7.NoetherianCohomologicalDimension
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Examples for HTT Corollary 7.2.4.20 (`NoetherianCohomologicalDimension`)

Concrete positive witnesses and negative controls exercising the exported theorems of
`HigherToposTheory.Chapter7.NoetherianCohomologicalDimension` on actual Book `∞`-topoi:

1. **Krull dimension `1` — `Shv(Spec ℤ)` (`grothendieckVanishing_noetherianSpace`,
   `grothendieckVanishing_noetherianSpace_of_krullDim_le`, and
   `grothendieckVanishing_noetherianSpace_subsingleton_cohomology`):**
   `Spec ℤ` is a Noetherian space of Krull dimension `≤ 1`, so `Shv(Spec ℤ)` admits a final
   object `t`, has literal cohomological dimension `≤ 1` (`HasAbelianCohomologicalDimensionLE`),
   fails cohomological dimension `≤ -1`, and satisfies `H^2(Shv(Spec ℤ); A) = 0` for every abelian
   group object `A : CommGrp (Disc (Shv(Spec ℤ)))`.
2. **Strict bound on a non-discrete Noetherian space — `Shv(Spec ℚ⟦X⟧)`
   (`exact_zero_abelianCohomologicalDimension_primeSpectrum_of_isLocalRing`):**
   The Zariski spectrum of the DVR `ℚ⟦X⟧` has Krull dimension `1` (giving cohomological dimension
   `≤ 1` via Grothendieck's vanishing theorem), while its exact literal cohomological dimension is
   `0` (`≤ 0` and not `≤ -1`).
3. **Sharpness at `n = 0` and negative control at `k = n = 0` — `Shv(Spec ℚ)`:**
   `Spec ℚ` is a Noetherian space of Krull dimension `0`: `grothendieckVanishing_noetherianSpace`
   gives literal cohomological dimension `≤ 0` (so `H^k(Shv(Spec ℚ); A) = 0` for all `k ≥ 1`),
   whereas `not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace` yields a genuine abelian
   group object `A : CommGrp (Disc (Shv(Spec ℚ)))` with two distinct classes in
   `H^0(Shv(Spec ℚ); A)`, witnessing that `k > n` cannot be weakened to `k ≥ n`.
4. **Empty space (`n = -1`) — `Shv(PEmpty)` (`hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace_iff_isEmpty`):**
   `PEmpty` is Noetherian of Krull dimension `⊥` (`-1`), and `Shv(PEmpty)` has literal
   cohomological dimension `≤ -1` (vanishing in every degree `k ≥ 0`, including `H^0`),
   contrasting sharply with every nonempty space.
5. **Heyting spaces and monoidal-structure invariance (`SierpinskiTwo` & symbolic universe `u`):**
   Exercises `HasHeytingDimLE.hasAbelianCohomologicalDimensionLE_sheavesOfSpace`,
   `grothendieckVanishing_heytingSpace`, `grothendieckVanishing_noetherianSpace_forall_monoidal`,
   and `hasAbelianCohomologicalDimensionLE_iff_of_cartesianMonoidal` both on `SierpinskiTwo.{0}`
   and at an arbitrary symbolic universe `u`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open TopologicalSpace
open HigherToposTheory HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.NoetherianCohomologicalDimension
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial PowerSeries

namespace HigherToposTheory.Examples.NoetherianCohomologicalDimension

noncomputable section

/-! ### Example 1: `Shv(Spec ℤ)` (Krull dimension `1`, literal Definition 7.2.2.18) -/

/-- `PrimeSpectrum ℤ` has `topologicalKrullDim ≤ 1` and ordinal `krullDim ≤ 1`. -/
private theorem topologicalKrullDim_primeSpectrum_int_le_one :
    topologicalKrullDim (PrimeSpectrum ℤ) ≤ ((1 : ℕ) : WithBot ℕ).map fun k : ℕ ↦ (k : ℕ∞) := by
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact Ring.krullDimLE_iff.1 (inferInstance : Ring.KrullDimLE 1 ℤ)

/-- Grothendieck's vanishing theorem for `Shv(Spec ℤ)`: admits a final object `t`, has literal
cohomological dimension `≤ 1`, fails `≤ -1`, and `H^2(Shv(Spec ℤ); A)` is trivial for every
`A : CommGrp (Disc (Shv(Spec ℤ)))`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ))
    letI := discreteObjectsCartesianMonoidal hX
    letI := discreteObjectsBraided hX
    ∃ t, IsFinal X t ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) ∧
      ¬ HasAbelianCohomologicalDimensionLE X hX t ⊥ ∧
      ∀ A : CommGrp (discreteObjectsCategory X),
        Subsingleton (abelianCohomologySet hX t 2 A) := by
  let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0}
  let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ))
  let := discreteObjectsCartesianMonoidal hX
  let := discreteObjectsBraided hX
  obtain ⟨⟨t, ht⟩, hVan⟩ :=
    grothendieckVanishing_noetherianSpace (PrimeSpectrum ℤ)
      topologicalKrullDim_primeSpectrum_int_le_one
  refine ⟨t, ht, hVan t ht, ?_, fun A ↦ ?_⟩
  · have : Nonempty (PrimeSpectrum ℤ) := ⟨⊥⟩
    exact not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace ht
  · exact (grothendieckVanishing_noetherianSpace_subsingleton_cohomology (PrimeSpectrum ℤ)
      topologicalKrullDim_primeSpectrum_int_le_one t ht 2 (by decide) A).1

/-- Ordinal `krullDim` formulation (HTT Proposition 7.2.4.7) on `PrimeSpectrum ℤ`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ))
    letI := discreteObjectsCartesianMonoidal hX
    letI := discreteObjectsBraided hX
    ∃ t, IsFinal X t ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) := by
  have hOrd : krullDim (PrimeSpectrum ℤ) ≤
      ((1 : ℕ) : WithBot ℕ).map fun k : ℕ ↦ (k : Ordinal.{0}) :=
    (krullDim_le_nat_iff_topologicalKrullDim_le (PrimeSpectrum ℤ) 1).2
      topologicalKrullDim_primeSpectrum_int_le_one
  obtain ⟨⟨t, ht⟩, hVan⟩ :=
    grothendieckVanishing_noetherianSpace_of_krullDim_le (PrimeSpectrum ℤ) hOrd
  exact ⟨t, ht, hVan t ht⟩

/-! ### Example 2: DVR `Spec ℚ⟦X⟧` (Krull dim `1`, exact literal cohomological dim `0`) -/

/-- For the discrete valuation ring `ℚ⟦X⟧`, `Spec ℚ⟦X⟧` has Krull dimension `1`, while
`Shv(Spec ℚ⟦X⟧)` has exact literal cohomological dimension `0` (`≤ 0` and not `≤ -1`). -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧)) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧))
    letI := discreteObjectsCartesianMonoidal hX
    letI := discreteObjectsBraided hX
    topologicalKrullDim (PrimeSpectrum ℚ⟦X⟧) = 1 ∧
      ∃ t, IsFinal X t ∧
        HasAbelianCohomologicalDimensionLE X hX t ((0 : ℕ) : WithBot ℕ) ∧
        ¬ HasAbelianCohomologicalDimensionLE X hX t ⊥ := by
  obtain ⟨⟨t, ht⟩, hExact⟩ :=
    exact_zero_abelianCohomologicalDimension_primeSpectrum_of_isLocalRing ℚ⟦X⟧
  refine ⟨(PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one _), t, ht, hExact t ht⟩

/-! ### Example 3: Sharpness at `n = 0` and negative control `k = n = 0` on `Shv(Spec ℚ)` -/

/-- `Spec ℚ` is a Noetherian space of Krull dimension `0`: `Shv(Spec ℚ)` has literal cohomological
dimension `≤ 0` (every `H^k` with `k ≥ 1` vanishes), yet there exists an abelian group object
`A : CommGrp (Disc (Shv(Spec ℚ)))` with two distinct classes in `H^0(Shv(Spec ℚ); A)` — showing
that the strict bound `k > n` cannot be weakened to `k ≥ n`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ)) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ))
    letI := discreteObjectsCartesianMonoidal hX
    letI := discreteObjectsBraided hX
    ∃ t, IsFinal X t ∧
      HasAbelianCohomologicalDimensionLE X hX t ((0 : ℕ) : WithBot ℕ) ∧
      ∃ A : CommGrp (discreteObjectsCategory X),
        ∃ u v : abelianCohomologySet hX t 0 A, u ≠ v := by
  let X : SSet.{1} := sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ)) spaces.{0}
  let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ))
  let := discreteObjectsCartesianMonoidal hX
  let := discreteObjectsBraided hX
  have hDim0 : topologicalKrullDim (PrimeSpectrum ℚ) ≤
      ((0 : ℕ) : WithBot ℕ).map fun k : ℕ ↦ (k : ℕ∞) := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact Ring.krullDimLE_iff.1 (inferInstance : Ring.KrullDimLE 0 ℚ)
  obtain ⟨⟨t, ht⟩, hVan⟩ := grothendieckVanishing_noetherianSpace (PrimeSpectrum ℚ) hDim0
  have hNotBot : ¬ HasAbelianCohomologicalDimensionLE X hX t ⊥ := by
    have : Nonempty (PrimeSpectrum ℚ) := ⟨IsLocalRing.closedPoint ℚ⟩
    exact not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace ht
  have hWitness : ∃ A : CommGrp (discreteObjectsCategory X),
      ∃ u v : abelianCohomologySet hX t 0 A, u ≠ v := by
    by_contra hAll
    push Not at hAll
    refine hNotBot fun k _ A ↦ ?_
    cases k with
    | zero => exact ⟨fun u v ↦ hAll A u v⟩
    | succ m => exact hVan t ht (m + 1) (WithBot.coe_lt_coe.2 (Nat.zero_lt_succ m)) A
  exact ⟨t, ht, hVan t ht, hWitness⟩

/-! ### Example 4: Boundary case `n = -1` (`PEmpty`) vs nonempty spaces -/

/-- The empty space `PEmpty.{1}` is Noetherian of Krull dimension `-1` (`⊥`), and `Shv(PEmpty)`
has literal cohomological dimension `≤ -1` (all `H^k`, including `k = 0`, vanish). -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} PEmpty.{1}) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} PEmpty.{1})
    letI := discreteObjectsCartesianMonoidal hX
    letI := discreteObjectsBraided hX
    ∃ t, IsFinal X t ∧
      HasAbelianCohomologicalDimensionLE X hX t ⊥ ∧
      ∀ A : CommGrp (discreteObjectsCategory X),
        Subsingleton (abelianCohomologySet hX t 0 A) := by
  let X : SSet.{1} := sheavesOfSpace (ULift.{1} PEmpty.{1}) spaces.{0}
  let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} PEmpty.{1})
  let := discreteObjectsCartesianMonoidal hX
  let := discreteObjectsBraided hX
  have hBot : topologicalKrullDim PEmpty.{1} ≤ (⊥ : WithBot ℕ).map fun k : ℕ ↦ (k : ℕ∞) := by
    have hEmptyIrred : IsEmpty (IrreducibleCloseds PEmpty.{1}) :=
      ⟨fun K ↦ let ⟨x, _⟩ := K.isIrreducible.nonempty; x.elim⟩
    exact le_of_eq (Order.krullDim_eq_bot_iff.2 hEmptyIrred)
  obtain ⟨⟨t, ht⟩, hVan⟩ := grothendieckVanishing_noetherianSpace PEmpty.{1} hBot
  have hIff : HasAbelianCohomologicalDimensionLE X hX t ⊥ ↔ IsEmpty PEmpty.{1} :=
    hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace_iff_isEmpty ht
  exact ⟨t, ht, hIff.2 inferInstance, fun A ↦ hVan t ht 0 (WithBot.bot_lt_coe 0) A⟩

/-! ### Example 5: Heyting space (`SierpinskiTwo`), monoidal invariance, and symbolic universe `u` -/

/-- `SierpinskiTwo.{0}` is a Heyting space of Heyting dimension `≤ 1`, so `Shv(SierpinskiTwo)`
has literal cohomological dimension `≤ 1` and fails `≤ -1`. -/
example :
    let X : SSet.{1} := sheavesOfSpace (ULift.{1} SierpinskiTwo.{0}) spaces.{0}
    let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} SierpinskiTwo.{0})
    letI := discreteObjectsCartesianMonoidal hX
    letI := discreteObjectsBraided hX
    ∃ t, IsFinal X t ∧
      HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) ∧
      ¬ HasAbelianCohomologicalDimensionLE X hX t ⊥ := by
  let X : SSet.{1} := sheavesOfSpace (ULift.{1} SierpinskiTwo.{0}) spaces.{0}
  let hX := isInfinityTopos_sheavesOfSpace (ULift.{1} SierpinskiTwo.{0})
  let := discreteObjectsCartesianMonoidal hX
  let := discreteObjectsBraided hX
  obtain ⟨e, -⟩ := exists_homeomorph_sierpinskiTwo_of_isDiscreteValuationRing ℚ⟦X⟧
  have hHey : HasHeytingDimLE SierpinskiTwo.{0} ((1 : ℕ) : Ordinal.{0}) := by
    have hDVR : HasHeytingDimLE (PrimeSpectrum ℚ⟦X⟧) ((1 : ℕ) : Ordinal.{0}) :=
      (hasHeytingDimLE_primeSpectrum_iff_of_isDiscreteValuationRing ℚ⟦X⟧ 1).2 le_rfl
    exact hDVR.of_homeomorph e
  obtain ⟨⟨t, ht⟩, hVan⟩ := grothendieckVanishing_heytingSpace SierpinskiTwo.{0} hHey
  have : Nonempty SierpinskiTwo.{0} := ⟨SierpinskiTwo.closedPt⟩
  have _ : HasAbelianCohomologicalDimensionLE X hX t ((1 : ℕ) : WithBot ℕ) :=
    hHey.hasAbelianCohomologicalDimensionLE_sheavesOfSpace ht
  exact ⟨t, ht, hVan t ht,
    not_hasAbelianCohomologicalDimensionLE_bot_sheavesOfSpace ht⟩

/-- Symbolic-universe check: Grothendieck vanishing and monoidal-structure independence infer
cleanly at an arbitrary universe `u`. -/
example {T : Type u} [TopologicalSpace T] [NoetherianSpace T] {n : WithBot ℕ}
    (hT : topologicalKrullDim T ≤ n.map fun k : ℕ ↦ (k : ℕ∞))
    (M : CartesianMonoidalCategory
      (discreteObjectsCategory (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1})))
    (B : @BraidedCategory _ _ M.toMonoidalCategory) :
    ∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}) t ∧
      (@HasAbelianCohomologicalDimensionLE
        (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1})
        (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T)) M B t n ↔
        @HasAbelianCohomologicalDimensionLE
          (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1})
          (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T))
          (discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T)))
          (discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T))) t n) ∧
      @HasAbelianCohomologicalDimensionLE
        (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1})
        (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T)) M B t n := by
  obtain ⟨⟨t, ht⟩, hAll⟩ := grothendieckVanishing_noetherianSpace_forall_monoidal T hT
  exact ⟨t, ht,
    hasAbelianCohomologicalDimensionLE_iff_of_cartesianMonoidal
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T)) M
      (discreteObjectsCartesianMonoidal (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T)))
      B (discreteObjectsBraided (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} T))) t n,
    @hAll M B t ht⟩

end

end HigherToposTheory.Examples.NoetherianCohomologicalDimension
