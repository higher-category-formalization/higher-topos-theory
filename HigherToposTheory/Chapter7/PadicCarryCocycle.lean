module

public import HigherToposTheory.Chapter7.WielandProfiniteSite
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# A non-coboundary continuous integral cocycle of the p-adic integers

For the cohomological-dimension calculation cited in HTT Warning 7.2.2.31
(April 2017, printed p. 736 / PDF p. 754), the degree-two inhomogeneous
continuous group cochains with discrete integral coefficients and trivial action
have an explicit nontrivial class. The carry in the least nonnegative residues
modulo `p` is a continuous normalized cocycle. It cannot be a continuous
coboundary, since the difference between `p` times a proposed primitive and
the residue function would be a continuous additive map into the discrete
integers. The latter map must vanish by compactness.

We prove the cocycle and non-coboundary equations directly. The comparison
with the derived cohomology of the sheaf topos and the upper bound on its
cohomological dimension remain separate steps.
-/

@[expose] public section

noncomputable section

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [hp : Fact p.Prime]

/-- The least nonnegative residue of a p-adic integer modulo `p`, regarded as an integer. -/
def residue (g : ℤ_[p]) : ℤ := (PadicInt.toZModPow 1 g).val

@[simp]
theorem residue_zero : residue (0 : ℤ_[p]) = 0 := by simp [residue]

@[simp]
theorem residue_one : residue (1 : ℤ_[p]) = 1 := by
  unfold residue
  rw [map_one, ZMod.val_one'']
  · rfl
  · simpa using hp.out.ne_one

/-- The ordinary residue map respects addition modulo `p`. -/
theorem residue_add (g h : ℤ_[p]) :
    residue (g + h) = (residue g + residue h) % (p : ℤ) := by
  let : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  unfold residue
  rw [map_add, ZMod.val_add]
  simp only [pow_one, Int.natCast_mod, Int.natCast_add]

/-- The reduction map is continuous, by the actual finite quotient action of Wieland's site. -/
theorem continuous_residue : Continuous (residue (p := p)) := by
  let X := quotientContinuousZpSet p 1
  let x : X.carrier := (0 : ZMod (p ^ 1))
  have hc := (isOpen_stabilizer_iff_continuous_vadd x).mp (X.isOpen_stabilizer x)
  change @Continuous ℤ_[p] (ZMod (p ^ 1)) _ ⊥
    (fun g ↦ PadicInt.toZModPow 1 g + 0) at hc
  simp only [add_zero] at hc
  let : TopologicalSpace (ZMod (p ^ 1)) := ⊥
  let : DiscreteTopology (ZMod (p ^ 1)) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun z : ZMod (p ^ 1) ↦ (z.val : ℤ))).comp hc

/-- The integer carry in the sum of two least nonnegative residues. -/
def carry (g h : ℤ_[p]) : ℤ := (residue g + residue h) / (p : ℤ)

/-- The carry measures the failure of the residue lift to be additive. -/
theorem mul_carry (g h : ℤ_[p]) :
    (p : ℤ) * carry g h = residue g + residue h - residue (g + h) := by
  have he := Int.emod_add_ediv_mul (residue g + residue h) (p : ℤ)
  rw [← residue_add] at he
  unfold carry
  rw [mul_comm]
  omega

/-- The carry is a continuous degree-two cochain with discrete integral coefficients. -/
theorem continuous_carry : Continuous (fun q : ℤ_[p] × ℤ_[p] ↦ carry q.1 q.2) :=
  (continuous_of_discreteTopology (f := fun n : ℤ ↦ n / (p : ℤ))).comp
    ((continuous_residue.comp continuous_fst).add (continuous_residue.comp continuous_snd))

/-- The carry as an actual continuous map, for use in the continuous cochain complex. -/
def carryCochain (p : ℕ) [Fact p.Prime] : C(ℤ_[p] × ℤ_[p], ℤ) :=
  ⟨fun q ↦ carry q.1 q.2, continuous_carry⟩

@[simp]
theorem carry_zero_left (h : ℤ_[p]) : carry 0 h = 0 := by
  have he := mul_carry (0 : ℤ_[p]) h
  simp only [residue_zero, zero_add, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hp.out.ne_zero)

@[simp]
theorem carry_zero_right (g : ℤ_[p]) : carry g 0 = 0 := by
  have he := mul_carry g 0
  simp only [residue_zero, add_zero, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hp.out.ne_zero)

/-- The inhomogeneous continuous group two-cocycle identity for the trivial integral action. -/
theorem carry_cocycle (g h k : ℤ_[p]) :
    carry h k - carry (g + h) k + carry g (h + k) - carry g h = 0 := by
  have he : (p : ℤ) * (carry h k - carry (g + h) k + carry g (h + k) - carry g h) = 0 := by
    simp only [mul_sub, mul_add, mul_carry, add_assoc]
    ring
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hp.out.ne_zero)

/-- Every continuous additive homomorphism from a compact additive monoid into discrete
integers vanishes. A nonzero value would give infinitely many values under natural multiples. -/
theorem addHom_int_eq_zero_of_compact {A : Type*} [AddMonoid A] [TopologicalSpace A]
    [CompactSpace A] (f : A →+ ℤ) (hf : Continuous f) : f = 0 := by
  ext a
  change f a = 0
  by_contra ha
  have hfinite := (isCompact_range hf).finite_of_discrete
  let : Finite (Set.range f) := hfinite.to_subtype
  let j : ℕ → Set.range f := fun n ↦ ⟨f (n • a), ⟨n • a, rfl⟩⟩
  have hj : Function.Injective j := by
    intro m n h
    have h' : f (m • a) = f (n • a) := congrArg Subtype.val h
    simp only [map_nsmul, nsmul_eq_mul] at h'
    exact_mod_cast mul_right_cancel₀ ha h'
  let : Finite ℕ := Finite.of_injective j hj
  exact not_finite ℕ

/-- The carry cocycle is not the coboundary of any continuous integral one-cochain. -/
theorem carry_not_coboundary : ¬ ∃ b : C(ℤ_[p], ℤ),
    ∀ g h, carry g h = b g + b h - b (g + h) := by
  rintro ⟨b, hb⟩
  let f : ℤ_[p] →+ ℤ :=
    { toFun := fun g ↦ (p : ℤ) * b g - residue g
      map_zero' := by
        have h := hb 0 0
        simp only [carry_zero_left, zero_add, add_sub_cancel_right] at h
        simp [← h]
      map_add' := fun g h ↦ by
        have he := mul_carry g h
        rw [hb, mul_sub, mul_add] at he
        linarith }
  have hf : Continuous f := (continuous_const.mul b.continuous).sub continuous_residue
  have hf0 := DFunLike.congr_fun (addHom_int_eq_zero_of_compact f hf) 1
  change (p : ℤ) * b 1 - residue (1 : ℤ_[p]) = 0 at hf0
  rw [residue_one] at hf0
  have hdiv : (p : ℤ) ∣ (1 : ℤ) := ⟨b 1, by omega⟩
  have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdiv)
  exact hp.out.ne_one (Nat.dvd_one.mp hp1)

end HigherToposTheory.WielandProfiniteSite
