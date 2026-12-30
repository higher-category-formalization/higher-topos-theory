module

public import HigherToposTheory.Chapter7.CohomologicalDimension
public import HigherToposTheory.Chapter7.HeytingSheafHomotopyDimension
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter7.HomotopyDimensionParacompact
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.StrictSheafGlobalSections
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Grothendieck's vanishing theorem for sheaves of spaces

A Noetherian space `X` of Krull dimension `≤ n` has cohomological dimension `≤ n`. This is [HTT
Corollary 7.2.4.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766) (April 9, 2017, printed
p. 748). As in HTT, it follows from the bound for the homotopy dimension of `Shv(X)` and from the
first sentence of HTT Corollary 7.2.2.30. The same holds for Heyting spaces of Heyting dimension
`≤ n`. Throughout, `Shv(X)` is `sheavesOfSpace (ULift X) spaces`.

## Main results

- `hasCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace`: Grothendieck's vanishing theorem,
  for the Krull dimension `topologicalKrullDim` of Mathlib and `n ≥ -1`.
- `HasHeytingDimLE.hasCohomologicalDimensionLE_sheavesOfSpace`: the case of Heyting spaces.
- `hasHomotopyDimensionLE_sheavesOfSpace_of_noetherianSpace`: the bound for the homotopy dimension.
- `hasHomotopyDimensionLE_zero_sheavesOfSpace_of_forall_eq_top`: if a point of `Y` has no open
  neighbourhood except `Y`, then `Shv(Y)` has homotopy dimension `≤ 0`.
- `homotopyDimension_and_heytingDim_primeSpectrum_of_isDiscreteValuationRing`: HTT Remark 7.2.4.19,
  for the Zariski spectrum of a discrete valuation ring. By
  `exists_homeomorph_sierpinskiTwo_of_isDiscreteValuationRing` this is the space with two points of
  which one is closed.

## The meaning of the vanishing theorem

Cohomological dimension is `HasCohomologicalDimensionLE`, so cohomology groups are the sets
`π₀ Map(1, E)` for the abelian Eilenberg-MacLane objects `E` of `Shv(X)`. That every such `E` is
`K(A, k)` for a sheaf `A` of abelian groups on `X` (HTT Proposition 7.2.2.12) and that
`π₀ Map(1, K(A, k))` is the `k`-th cohomology group of `X` in the sense of classical sheaf theory
(HTT Remark 7.2.2.17) is not proved here. So there is no statement about the sheaf cohomology groups
of Mathlib.

## The spectrum of a discrete valuation ring

HTT Remark 7.2.4.19 refers to Example 7.2.1.3 for the homotopy dimension of `Shv(X)`. There sheaves
on `X` are presheaves on a category with a final object. We argue with local sections instead: a
sheaf which locally has sections has a section on a neighbourhood of the closed point. The only such
neighbourhood is `X`. This works for the spectrum of every local ring. -/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-! ### Heyting spaces and Noetherian spaces -/

section Vanishing

variable {X : Type u} [TopologicalSpace X]

/-- **Heyting spaces.** Let `X` be a Heyting space of Heyting dimension `≤ n`. Then `Shv(X)` has
cohomological dimension `≤ n`. -/
theorem HasHeytingDimLE.hasCohomologicalDimensionLE_sheavesOfSpace [IsHeytingSpace X] {n : ℕ}
    (hX : HasHeytingDimLE X (n : Ordinal.{u}))
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    HasCohomologicalDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n :=
  (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)).hasCohomologicalDimensionLE ht
    (hX.hasHomotopyDimensionLE_sheavesOfSpace ht)

/-- Let `X` be a Noetherian space of Krull dimension `≤ n`, where `n ≥ -1`. Then `Shv(X)` has
homotopy dimension `≤ n`. -/
theorem hasHomotopyDimensionLE_sheavesOfSpace_of_noetherianSpace [NoetherianSpace X]
    {n : WithBot ℕ} (hX : topologicalKrullDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞))
    {t : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n := by
  cases n with
  | bot =>
    have : IsEmpty X := by
      have h := Order.krullDim_eq_bot_iff.1 (le_bot_iff.1 hX)
      exact ⟨fun x ↦ h.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact hasHomotopyDimensionLE_bot_sheavesOfSpace_of_isEmpty ht
  | coe n =>
    exact ((hasHeytingDimLE_nat_iff_topologicalKrullDim_le X n).2
      hX).hasHomotopyDimensionLE_sheavesOfSpace ht

variable (X) in
/-- **HTT Corollary 7.2.4.20, Grothendieck's vanishing theorem.** Let `X` be a Noetherian space of
Krull dimension `≤ n`, where `n ≥ -1`. Then `Shv(X)` has a final object, and it has cohomological
dimension `≤ n` in the sense of `HasCohomologicalDimensionLE`: up to homotopy, every abelian
Eilenberg-MacLane object of `Shv(X)` of degree `k > n` has only one global section. -/
theorem hasCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace [NoetherianSpace X]
    {n : WithBot ℕ} (hX : topologicalKrullDim X ≤ n.map fun k : ℕ ↦ (k : ℕ∞)) :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t) ∧
      ∀ t, IsFinal (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t →
        HasCohomologicalDimensionLE
          (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) t n :=
  ⟨exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩, fun _ ht ↦
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)).hasCohomologicalDimensionLE ht
      (hasHomotopyDimensionLE_sheavesOfSpace_of_noetherianSpace hX ht)⟩

end Vanishing

/-! ### Homotopy dimension zero -/

section Local

variable {Y : Type (u + 1)} [TopologicalSpace Y]
  {t : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌}

/-- Let `y` be a point of `Y` whose only open neighbourhood is `Y`. Then `Shv(Y)` has homotopy
dimension `≤ 0`: a sheaf with local sections has a section on a neighbourhood of `y`. -/
theorem hasHomotopyDimensionLE_zero_sheavesOfSpace_of_forall_eq_top (y : Y)
    (hy : ∀ U : Opens Y, y ∈ U → U = ⊤) (ht : IsFinal _ t) :
    HasHomotopyDimensionLE (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) t 0 := by
  intro F f hf
  obtain ⟨V, hyV, hV⟩ :=
    (isNConnective_zero_iff_forall_exists_nonempty_sheafSections ht f).1 hf y
  exact (nonempty_edge_iff_nonempty_sheafSections_top ht F).2 (hy V hyV ▸ hV)

/-- If `Y` is not empty, then `Shv(Y)` does not have homotopy dimension `≤ -1`: the initial sheaf
has no global section. -/
theorem not_hasHomotopyDimensionLE_bot_sheavesOfSpace [Nonempty Y] (ht : IsFinal _ t) :
    ¬ HasHomotopyDimensionLE (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) t ⊥ := by
  intro h
  have := nonempty_sheafSections_openSubterminal_iff.1
    ((nonempty_edge_iff_nonempty_sheafSections_top ht (openSubterminal (⊥ : Opens Y))).1
      ((hasHomotopyDimensionLE_bot_iff ht).1 h _))
  exact this (Set.mem_univ (Classical.arbitrary Y))

end Local

section LocalRing

variable (R : Type u) [CommRing R]

/-- For a local ring `R` the `∞`-topos `Shv(Spec R)` has homotopy dimension `≤ 0`, because the only
open neighbourhood of the closed point is `Spec R`. -/
theorem hasHomotopyDimensionLE_zero_sheavesOfSpace_primeSpectrum [IsLocalRing R]
    {t : (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal _ t) : HasHomotopyDimensionLE
      (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) t 0 := by
  refine hasHomotopyDimensionLE_zero_sheavesOfSpace_of_forall_eq_top
    (ULift.up (IsLocalRing.closedPoint R)) (fun U hU ↦ ?_) ht
  refine eq_top_iff.2 fun x _ ↦ ?_
  exact ((IsLocalRing.specializes_closedPoint x.down).map continuous_uliftUp).mem_open U.2 hU

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The spectrum of a discrete valuation ring has Heyting dimension exactly `1`. -/
theorem hasHeytingDimLE_primeSpectrum_iff_of_isDiscreteValuationRing (n : ℕ) :
    HasHeytingDimLE (PrimeSpectrum R) (n : Ordinal.{u}) ↔ 1 ≤ n := by
  rw [hasHeytingDimLE_nat_iff_topologicalKrullDim_le,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, IsDiscreteValuationRing.ringKrullDim_eq_one]
  exact_mod_cast Iff.rfl

/-- The bijection of `PrimeSpectrum R` with `SierpinskiTwo` that takes the closed point to the
closed point. -/
private noncomputable def toSierpinskiTwo (x : PrimeSpectrum R) : SierpinskiTwo.{u} :=
  open Classical in
  if x = IsLocalRing.closedPoint R then SierpinskiTwo.closedPt else SierpinskiTwo.openPt

private theorem bot_ne_closedPoint : (⊥ : PrimeSpectrum R) ≠ IsLocalRing.closedPoint R :=
  fun h ↦ IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal h).symm

private theorem eq_bot_or_eq_closedPoint (x : PrimeSpectrum R) :
    x = ⊥ ∨ x = IsLocalRing.closedPoint R :=
  IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top x

private theorem toSierpinskiTwo_closedPoint :
    toSierpinskiTwo R (IsLocalRing.closedPoint R) = SierpinskiTwo.closedPt :=
  ite_eq_left rfl

private theorem toSierpinskiTwo_bot : toSierpinskiTwo R ⊥ = SierpinskiTwo.openPt :=
  ite_eq_right (bot_ne_closedPoint R)

private theorem bijective_toSierpinskiTwo : Function.Bijective (toSierpinskiTwo R) := by
  constructor
  · intro x y h
    rcases eq_bot_or_eq_closedPoint R x with rfl | rfl <;>
      rcases eq_bot_or_eq_closedPoint R y with rfl | rfl
    · rfl
    · rw [toSierpinskiTwo_closedPoint, toSierpinskiTwo_bot] at h
      exact absurd h SierpinskiTwo.openPt_ne_closedPt
    · rw [toSierpinskiTwo_closedPoint, toSierpinskiTwo_bot] at h
      exact absurd h.symm SierpinskiTwo.openPt_ne_closedPt
    · rfl
  · intro y
    rcases SierpinskiTwo.eq_openPt_or_closedPt y with rfl | rfl
    · exact ⟨_, toSierpinskiTwo_bot R⟩
    · exact ⟨_, toSierpinskiTwo_closedPoint R⟩

private theorem preimage_openPt :
    toSierpinskiTwo R ⁻¹' {SierpinskiTwo.openPt} = {IsLocalRing.closedPoint R}ᶜ := by
  ext x
  rcases eq_bot_or_eq_closedPoint R x with rfl | rfl
  · simp [toSierpinskiTwo_bot, bot_ne_closedPoint R]
  · simp [toSierpinskiTwo_closedPoint, SierpinskiTwo.openPt_ne_closedPt.symm]

private theorem isHomeomorph_toSierpinskiTwo : IsHomeomorph (toSierpinskiTwo R) where
  continuous := by
    refine ⟨?_⟩
    rintro s (rfl | rfl | rfl)
    · exact isOpen_empty
    · rw [preimage_openPt]
      exact (IsLocalRing.isClosed_singleton_closedPoint R).isOpen_compl
    · exact isOpen_univ
  isOpenMap U hU := by
    by_cases h : IsLocalRing.closedPoint R ∈ U
    · have : U = Set.univ :=
        congrArg Opens.carrier ((IsLocalRing.closedPoint_mem_iff ⟨U, hU⟩).1 h)
      rw [this, Set.image_univ_of_surjective (bijective_toSierpinskiTwo R).2]
      exact isOpen_univ
    · have : toSierpinskiTwo R '' U ⊆ {SierpinskiTwo.openPt} := by
        rw [Set.image_subset_iff, preimage_openPt]
        exact fun x hx hx' ↦ h (hx' ▸ hx)
      rcases Set.subset_singleton_iff_eq.1 this with h | h
      · exact .inl h
      · exact .inr (.inl h)
  bijective := bijective_toSierpinskiTwo R

/-- The spectrum of a discrete valuation ring is the space with two points of which exactly one is
closed. This is the description in HTT Remark 7.2.4.19. -/
theorem exists_homeomorph_sierpinskiTwo_of_isDiscreteValuationRing :
    ∃ e : PrimeSpectrum R ≃ₜ SierpinskiTwo.{u},
      e (IsLocalRing.closedPoint R) = SierpinskiTwo.closedPt :=
  ⟨(isHomeomorph_toSierpinskiTwo R).homeomorph, toSierpinskiTwo_closedPoint R⟩

/-- **HTT Remark 7.2.4.19.** Let `X` be the Zariski spectrum of a discrete valuation ring. Then `X`
is a Heyting space, its Heyting dimension is `≤ 1` and not `≤ 0`, and the homotopy dimension of
`Shv(X)` is `≤ 0` and not `≤ -1`. So a bound for the homotopy dimension of `Shv(X)` is in general
not a bound for the Heyting dimension of `X`. -/
theorem homotopyDimension_and_heytingDim_primeSpectrum_of_isDiscreteValuationRing :
    IsHeytingSpace (PrimeSpectrum R) ∧
      (∃ t, IsFinal
        (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) t) ∧
      (∀ t, IsFinal
        (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) t →
          HasHomotopyDimensionLE
            (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) t 0 ∧
          ¬ HasHomotopyDimensionLE
            (sheavesOfSpace (ULift.{u + 1} (PrimeSpectrum R)) spaces.{u} : SSet.{u + 1}) t ⊥) ∧
      HasHeytingDimLE (PrimeSpectrum R) ((1 : ℕ) : Ordinal.{u}) ∧
      ¬ HasHeytingDimLE (PrimeSpectrum R) ((0 : ℕ) : Ordinal.{u}) :=
  ⟨inferInstance, exists_isFinal_sheavesOfSpace _ ⟨_, isFinal_onePointSpace⟩,
    fun _ ht ↦ ⟨hasHomotopyDimensionLE_zero_sheavesOfSpace_primeSpectrum R ht,
      not_hasHomotopyDimensionLE_bot_sheavesOfSpace ht⟩,
    (hasHeytingDimLE_primeSpectrum_iff_of_isDiscreteValuationRing R 1).2 le_rfl,
    fun h ↦ absurd ((hasHeytingDimLE_primeSpectrum_iff_of_isDiscreteValuationRing R 0).1 h)
      (by decide)⟩

end LocalRing

end HigherToposTheory
