module

public import HigherToposTheory.Chapter7.PadicOrdinaryFiniteCohomology
public import HigherToposTheory.Chapter7.PadicContinuousH2
public import HigherToposTheory.Chapter7.CyclicPeriodicInflation
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Continuous integral cohomological dimension of the p-adic integers

Every ordinary finite-stage class in degree at least three is killed by
refinement from level `m` to level `m + m`. By the actual finite-stage
comparison the continuous cohomology in these degrees vanishes for all
small-universe discrete integral coefficients with continuous orbit maps.
Together with the nonzero degree-two carry class this gives the exact
continuous integral cohomological dimension in this universe, as used
in HTT Warning 7.2.2.31 (April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Rep TopRep
open HigherToposTheory.CyclicPeriodicInflation

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]
local notation "QG" "[" p "," k "]" => Multiplicative (ZMod (p ^ k))

/-- Reduction between actual finite quotients is surjective, since the
reduction from the p-adic integers onto either quotient is surjective. -/
theorem finiteLevelReductionHom_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (finiteLevelReductionHom p h) := by
  intro x
  obtain ⟨y, rfl⟩ := padicReductionHom_surjective m x
  exact ⟨padicReductionHom p n y, finiteLevelReductionHom_apply h y⟩

/-- The class of one generates each finite cyclic quotient. -/
theorem finiteQuotient_generator (n : ℕ) :
    ∀ x : QG[p,n], x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod (p ^ n))) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  intro x
  refine ⟨(x.toAdd.val : ℤ), ?_⟩
  change (x.toAdd.val : ℤ) • (1 : ZMod (p ^ n)) = x.toAdd
  rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The actual finite cyclic quotient of level `n` has cardinality `p ^ n`. -/
theorem card_finiteQuotient (n : ℕ) : Nat.card QG[p,n] = p ^ n := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  change Nat.card (ZMod (p ^ n)) = _
  simp [Nat.card_eq_fintype_card]

/-- The kernel of the actual reduction from level `n` to level `m` has
cardinality `p ^ (n - m)`. -/
theorem card_finiteLevelReductionKer {m n : ℕ} (h : m ≤ n) :
    Nat.card (finiteLevelReductionHom p h).ker = p ^ (n - m) := by
  let q := finiteLevelReductionHom p h
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup q.ker
  have hqcard := Nat.card_congr (QuotientGroup.liftEquiv _
    (finiteLevelReductionHom_surjective (p := p) h) rfl).toEquiv
  rw [card_finiteQuotient, hqcard, card_finiteQuotient] at hc
  have he : p ^ n = p ^ m * p ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le h]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos) (hc.symm.trans he)

/-- Inflation in every ordinary degree at least three vanishes on the actual
reduction from level `m+m` to level `m`, for any coefficient intertwiner. -/
theorem finiteLevelReduction_double_map_eq_zero {R : Type} [CommRing R] (m : ℕ)
    {A : Rep R QG[p,m]} {B : Rep R QG[p,m+m]}
    (f : Rep.res (finiteLevelReductionHom p (Nat.le_add_right m m)) A ⟶ B)
    (d : ℕ) (hd : 3 ≤ d) :
    groupCohomology.map (finiteLevelReductionHom p (Nat.le_add_right m m)) f d = 0 := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  let q := finiteLevelReductionHom p (Nat.le_add_right m m)
  have hq := finiteLevelReductionHom_surjective (p := p) (Nat.le_add_right m m)
  have hk : Nat.card q.ker = p ^ m := by
    change Nat.card (finiteLevelReductionHom p (Nat.le_add_right m m)).ker = _
    rw [card_finiteLevelReductionKer, Nat.add_sub_cancel_left]
  rcases Nat.even_or_odd d with he | ho
  · apply groupCohomology_map_even_eq_zero q hq (Multiplicative.ofAdd 1)
      (finiteQuotient_generator (p := p) (m + m)) f d he (by omega)
    rw [card_finiteQuotient, hk, ← pow_mul]
    have h : 2 ≤ d / 2 := by
      obtain ⟨n, hn⟩ := he
      omega
    apply pow_dvd_pow
    simpa [Nat.mul_two] using Nat.mul_le_mul_left m h
  · apply groupCohomology_map_odd_eq_zero q hq (Multiplicative.ofAdd 1)
      (finiteQuotient_generator (p := p) (m + m)) f d ho
    rw [card_finiteQuotient, hk, ← pow_mul]
    apply pow_dvd_pow
    simpa using Nat.mul_le_mul_left m (show 1 ≤ d / 2 by omega)

/-- The actual ordinary finite-stage refinement for the kernel-fixed coefficients
of any small integral p-adic representation vanishes at the doubled level. -/
theorem ordinaryFiniteClassMap_double_eq_zero (A : TopRep.{0} ℤ (PG p)) (m d : ℕ)
    (hd : 3 ≤ d) :
    ordinaryFiniteClassMap A (Nat.le_add_right m m) d = 0 :=
  finiteLevelReduction_double_map_eq_zero m _ d hd

/-- The actual continuous integral cohomology of the p-adic integers vanishes
above degree two, for small discrete coefficient representations with continuous
orbit maps. -/
theorem continuousCohomology_subsingleton_of_three_le (A : TopRep.{0} ℤ (PG p))
    [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (d : ℕ) (hd : 3 ≤ d) : Subsingleton (continuousCohomology d A) := by
  apply (continuousCohomology_subsingleton_iff_eventualOrdinary A hA d).2
  intro m z
  refine ⟨m + m, Nat.le_add_right m m, ?_⟩
  rw [ordinaryFiniteClassMap_double_eq_zero A m d hd]
  rfl

/-- The exact continuous integral cohomological dimension for small discrete
coefficient representations: every degree above two vanishes, and some such
coefficient representation has nonzero degree-two cohomology. -/
theorem continuousIntegralCohomologicalDimensionTwo (p : ℕ) [Fact p.Prime] :
    (∀ (A : TopRep.{0} ℤ (PG p)), DiscreteTopology A →
      (∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)) →
      ∀ d : ℕ, 3 ≤ d → Subsingleton (continuousCohomology d A)) ∧
    (∃ A : TopRep.{0} ℤ (PG p), DiscreteTopology A ∧
      (∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)) ∧
      Nontrivial (continuousCohomology 2 A)) := by
  constructor
  · intro A hdisc hA d hd
    let := hdisc
    exact continuousCohomology_subsingleton_of_three_le A hA d hd
  · refine ⟨integralTrivialRep p, inferInstance, ?_, nontrivial_continuousH2 p⟩
    intro a
    change Continuous (fun _ : ℤ_[p] ↦ a)
    exact continuous_const

end HigherToposTheory.WielandProfiniteSite
