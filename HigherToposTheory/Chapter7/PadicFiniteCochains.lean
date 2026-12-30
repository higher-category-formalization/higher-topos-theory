module

public import HigherToposTheory.Chapter7.WielandProfiniteSite
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UniformSpace.DiscreteUniformity
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Finite-quotient factorization of continuous p-adic cochains

A continuous map from a finite power of the p-adic integers into a discrete
set factors through the reduction modulo `p^k` in every coordinate, for one
common `k`. If the target is a continuous `ℤ_[p]`-set, the same level can be
chosen so that its kernel fixes every value of the resulting finite map.
This is an input to the continuous group cohomological-dimension calculation
cited in HTT Warning 7.2.2.31 (April 2017, printed p. 736 / PDF p. 754).
-/

@[expose] public section

noncomputable section

open Set Filter UniformSpace

universe u v

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [hp : Fact p.Prime]

/-- Actual coordinatewise reduction to the finite p-adic quotient at level `k`. -/
def reduceTuple {ι : Type u} (k : ℕ) (x : ι → ℤ_[p]) : ι → ZMod (p ^ k) :=
  fun i ↦ PadicInt.toZModPow k (x i)

/-- Every tuple in the finite quotient has a lift. -/
theorem reduceTuple_surjective {ι : Type u} (k : ℕ) :
    Function.Surjective (reduceTuple (p := p) (ι := ι) k) := by
  intro q
  choose z hz using fun i ↦ ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k) (q i)
  exact ⟨z, funext hz⟩

/-- Equality modulo a larger power of `p` implies equality modulo a smaller power. -/
theorem reduction_eq_of_le {m n : ℕ} (hmn : m ≤ n) {a b : ℤ_[p]}
    (h : PadicInt.toZModPow n a = PadicInt.toZModPow n b) :
    PadicInt.toZModPow m a = PadicInt.toZModPow m b := by
  rw [← PadicInt.zmod_cast_comp_toZModPow (p := p) m n hmn]
  simp only [RingHom.comp_apply]
  exact congrArg _ h

/-- The finite quotient map is continuous for the discrete target topology, by the
actual quotient action on the level-`k` orbit. -/
theorem continuous_padicReduction (k : ℕ) :
    @Continuous ℤ_[p] (ZMod (p ^ k)) _ ⊥ (PadicInt.toZModPow k) := by
  let X := quotientContinuousZpSet p k
  let x : X.carrier := (0 : ZMod (p ^ k))
  have hc := (isOpen_stabilizer_iff_continuous_vadd x).mp (X.isOpen_stabilizer x)
  change @Continuous ℤ_[p] (ZMod (p ^ k)) _ ⊥
    (fun g ↦ PadicInt.toZModPow k g + 0) at hc
  simpa only [add_zero] using hc

/-- The coordinatewise quotient of any finite product is continuous for the discrete
finite-power target topology. -/
theorem continuous_reduceTuple {ι : Type u} [Fintype ι] (k : ℕ) :
    @Continuous (ι → ℤ_[p]) (ι → ZMod (p ^ k)) _ ⊥ (reduceTuple k) := by
  let : TopologicalSpace (ZMod (p ^ k)) := ⊥
  let : DiscreteTopology (ZMod (p ^ k)) := ⟨rfl⟩
  have h : DiscreteTopology (ι → ZMod (p ^ k)) := inferInstance
  rw [← h.eq_bot]
  exact continuous_pi fun i ↦ (continuous_padicReduction k).comp (continuous_apply i)

/-- A continuous map to a discrete set is constant on the fibers of one common
finite quotient, by uniform continuity on the compact metric finite product. -/
theorem exists_level_const_on_fibers {ι : Type u} [Fintype ι] {A : Type v}
    (f : (ι → ℤ_[p]) → A) (hf : @Continuous (ι → ℤ_[p]) A _ ⊥ f) :
    ∃ k : ℕ, ∀ x y, reduceTuple k x = reduceTuple k y → f x = f y := by
  let : UniformSpace A := ⊥
  have hu : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have hdiag : SetRel.id ∈ uniformity A := discreteUniformity_iff_setRelId_mem_uniformity.mp inferInstance
  obtain ⟨ε, hε, hclose⟩ := Metric.mem_uniformity_dist.mp
    (uniformContinuous_def.mp hu SetRel.id hdiag)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨k, fun x y hxy ↦ hclose ((dist_pi_lt_iff hε).mpr fun i ↦ ?_)⟩
  have hi := congrFun hxy i
  change PadicInt.toZModPow k (x i) = PadicInt.toZModPow k (y i) at hi
  have hsub : PadicInt.toZModPow k (x i - y i) = 0 := by
    rw [map_sub, hi, sub_self]
  have hmem : x i - y i ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker]
  rw [dist_eq_norm]
  exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr hmem).trans_lt hk

/-- Factor a map through the actual quotient once it is constant on its fibers. -/
theorem factorAtLevel {ι : Type u} {A : Type v} (f : (ι → ℤ_[p]) → A) (k : ℕ)
    (h : ∀ x y, reduceTuple k x = reduceTuple k y → f x = f y) :
    ∃ F : (ι → ZMod (p ^ k)) → A, ∀ x, f x = F (reduceTuple k x) := by
  obtain ⟨s, hs⟩ := (reduceTuple_surjective (p := p) (ι := ι) k).hasRightInverse
  exact ⟨f ∘ s, fun x ↦ h x (s (reduceTuple k x)) (hs (reduceTuple k x)).symm⟩

/-- The actual finite-level factorization of every continuous finite-arity map to
a discrete type, including arity zero. -/
theorem continuous_iff_factorsThroughReduction {ι : Type u} [Fintype ι] {A : Type v}
    (f : (ι → ℤ_[p]) → A) : @Continuous (ι → ℤ_[p]) A _ ⊥ f ↔
    ∃ k : ℕ, ∃ F : (ι → ZMod (p ^ k)) → A, ∀ x, f x = F (reduceTuple k x) := by
  constructor
  · intro hf
    obtain ⟨k, hk⟩ := exists_level_const_on_fibers f hf
    exact ⟨k, factorAtLevel f k hk⟩
  · rintro ⟨k, F, hF⟩
    let : TopologicalSpace A := ⊥
    let : TopologicalSpace (ι → ZMod (p ^ k)) := ⊥
    let : DiscreteTopology (ι → ZMod (p ^ k)) := ⟨rfl⟩
    exact ((continuous_of_discreteTopology (f := F)).comp (continuous_reduceTuple k)).congr
      (fun x ↦ (hF x).symm)

/-- A common congruence subgroup fixes every element of any finite set of a continuous
p-adic action. -/
theorem exists_common_level_fixed (X : ContinuousZpSet.{v} p) (s : Set X.carrier)
    (hs : s.Finite) : ∃ k : ℕ, ∀ x ∈ s, ∀ g : ℤ_[p],
      PadicInt.toZModPow k g = 0 → g +ᵥ x = x := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x s hx hs ih =>
    obtain ⟨m, hm⟩ := X.exists_level_fixed x
    obtain ⟨n, hn⟩ := ih
    refine ⟨max m n, fun y hy g hg ↦ ?_⟩
    have hzero : PadicInt.toZModPow (max m n) g = PadicInt.toZModPow (max m n) 0 := by
      simpa only [map_zero] using hg
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hm g (by simpa only [map_zero] using reduction_eq_of_le (le_max_left m n) hzero)
    · exact hn y hy g (by simpa only [map_zero] using reduction_eq_of_le (le_max_right m n) hzero)

/-- For cochains with values in a continuous p-adic action, the level can be chosen so
that the quotient kernel also fixes every value of the resulting finite map. -/
theorem exists_factorization_fixed_values {ι : Type u} [Fintype ι]
    (X : ContinuousZpSet.{v} p) (f : (ι → ℤ_[p]) → X.carrier)
    (hf : @Continuous (ι → ℤ_[p]) X.carrier _ ⊥ f) :
    ∃ k : ℕ, ∃ F : (ι → ZMod (p ^ k)) → X.carrier,
      (∀ x, f x = F (reduceTuple k x)) ∧
        ∀ y (g : ℤ_[p]), PadicInt.toZModPow k g = 0 → g +ᵥ F y = F y := by
  let : TopologicalSpace X.carrier := ⊥
  let : DiscreteTopology X.carrier := ⟨rfl⟩
  obtain ⟨m, hm⟩ := exists_level_const_on_fibers f hf
  obtain ⟨n, hn⟩ := exists_common_level_fixed X (Set.range f) (isCompact_range hf).finite_of_discrete
  let k := max m n
  have hk : ∀ x y, reduceTuple k x = reduceTuple k y → f x = f y := by
    intro x y hxy
    exact hm x y (funext fun i ↦ reduction_eq_of_le (le_max_left m n) (congrFun hxy i))
  obtain ⟨F, hF⟩ := factorAtLevel f k hk
  refine ⟨k, F, hF, fun y g hg ↦ ?_⟩
  obtain ⟨x, rfl⟩ := reduceTuple_surjective k y
  rw [← hF x]
  apply hn (f x) (Set.mem_range_self x) g
  have hzero : PadicInt.toZModPow k g = PadicInt.toZModPow k 0 := by
    simpa only [map_zero] using hg
  simpa only [map_zero] using reduction_eq_of_le (le_max_right m n) hzero

end HigherToposTheory.WielandProfiniteSite
