module

public import HigherToposTheory.Chapter7.PadicFiniteCochains
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Finite-level descent of actual homogeneous p-adic cochains

For Mathlib's homogeneous continuous cochain complex with discrete coefficients,
evaluation on additive p-adic tuples is faithful and continuous. A genuine
invariant cochain descends to one finite quotient, with all its finite-level
values fixed by the quotient kernel and with the actual diagonal equivariance
formula for each group element. This is the finite-level input for the
cohomological-dimension upper-bound calculation cited in HTT Warning 7.2.2.31
(April 2017, printed p. 736 / PDF p. 754).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

universe v

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- Evaluate Mathlib's iterated coinduced representation on a finite additive tuple.
The length of the tuple is the number of nested continuous-map variables. -/
def evalPadicResolution (A : TopRep.{v} ℤ (PG p)) :
    (n : ℕ) → A.resolutionX n → (Fin n → ℤ_[p]) → A
  | 0, a, _ => a
  | n + 1, a, x => evalPadicResolution A n (a (Multiplicative.ofAdd (x 0))) (Fin.tail x)

/-- Evaluation is jointly continuous in the actual iterated cochain and its tuple. -/
theorem continuous_evalPadicResolution (A : TopRep.{v} ℤ (PG p)) (n : ℕ) :
    Continuous (fun q : A.resolutionX n × (Fin n → ℤ_[p]) ↦ evalPadicResolution A n q.1 q.2) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    change Continuous (fun q : C(PG p, A.resolutionX n) × (Fin (n + 1) → ℤ_[p]) ↦
      evalPadicResolution A n (q.1 (Multiplicative.ofAdd (q.2 0))) (Fin.tail q.2))
    have harg : Continuous (fun q : C(PG p, A.resolutionX n) × (Fin (n + 1) → ℤ_[p]) ↦
        Multiplicative.ofAdd (q.2 0)) := (continuous_apply 0).comp continuous_snd
    have hev := continuous_eval.comp (continuous_fst.prodMk harg)
    have htail : Continuous (fun q : C(PG p, A.resolutionX n) × (Fin (n + 1) → ℤ_[p]) ↦
        Fin.tail q.2) := continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_snd
    exact ih.comp (hev.prodMk htail)

/-- Every actual iterated cochain is determined by its evaluation on all tuples. -/
theorem evalPadicResolution_injective (A : TopRep.{v} ℤ (PG p)) (n : ℕ) :
    Function.Injective (evalPadicResolution A n) := by
  induction n with
  | zero => intro a b h; exact congrFun h Fin.elim0
  | succ n ih =>
    intro a b h
    apply ContinuousMap.ext
    intro g
    apply ih
    funext x
    exact congrFun h (Fin.cons g.toAdd x)

/-- The coinduced action acts on tuple evaluations by simultaneous inverse translation
followed by the original coefficient action. -/
theorem evalPadicResolution_action (A : TopRep.{v} ℤ (PG p)) (n : ℕ)
    (σ : A.resolutionX n) (g : ℤ_[p]) (x : Fin n → ℤ_[p]) :
    evalPadicResolution A n ((A.resolutionX n).ρ (Multiplicative.ofAdd g) σ) x =
      A.ρ (Multiplicative.ofAdd g) (evalPadicResolution A n σ (fun i ↦ -g + x i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Unfold the actual `coind₁` action to simultaneous inverse translation.
    change evalPadicResolution A n
        ((A.resolutionX n).ρ (Multiplicative.ofAdd g)
          (σ (Multiplicative.ofAdd (-g + x 0))))
        (Fin.tail x) = _
    rw [ih]
    rfl

/-- Evaluation of an actual invariant homogeneous cochain is equivariant for diagonal
translation, with the original coefficient action. -/
theorem evalHomogeneous_translate (A : TopRep.{v} ℤ (PG p)) (n : ℕ)
    (σ : (A.homogeneousCochains).X n) (g : ℤ_[p]) (x : Fin (n + 1) → ℤ_[p]) :
    evalPadicResolution A (n + 1) σ.val (fun i ↦ g + x i) =
      A.ρ (Multiplicative.ofAdd g) (evalPadicResolution A (n + 1) σ.val x) := by
  have h := evalPadicResolution_action A (n + 1) σ.val g (fun i ↦ g + x i)
  rw [σ.property (Multiplicative.ofAdd g)] at h
  simpa only [neg_add_cancel_left] using h

/-- The actual discrete coefficient carrier, regarded as a continuous p-adic set.
Continuity of each orbit map is sufficient for the open-stabilizer property. -/
abbrev representationContinuousZpSet (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)) :
    ContinuousZpSet.{v} p where
  carrier := A
  action := {
    vadd := fun g a ↦ A.ρ (Multiplicative.ofAdd g) a
    zero_vadd := by
      intro a
      change A.ρ 1 a = a
      rw [map_one]
      rfl
    add_vadd := by
      intro g h a
      change A.ρ (Multiplicative.ofAdd g * Multiplicative.ofAdd h) a =
        A.ρ (Multiplicative.ofAdd g) (A.ρ (Multiplicative.ofAdd h) a)
      rw [map_mul]
      rfl }
  isOpen_stabilizer := fun a ↦ (isOpen_discrete ({a} : Set A)).preimage (hA a)

/-- An actual invariant homogeneous cochain in every degree descends through one
finite quotient, with all finite-stage values fixed by its kernel and the
original coefficient action supplying diagonal equivariance for all lifts. -/
theorem exists_finiteLevel_homogeneous (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (n : ℕ) (σ : (A.homogeneousCochains).X n) :
    ∃ k : ℕ, ∃ F : (Fin (n + 1) → ZMod (p ^ k)) → A,
      (∀ x, evalPadicResolution A (n + 1) σ.val x = F (reduceTuple k x)) ∧
      (∀ y (g : ℤ_[p]), PadicInt.toZModPow k g = 0 → A.ρ (Multiplicative.ofAdd g) (F y) = F y) ∧
      ∀ y (g : ℤ_[p]), F (fun i ↦ PadicInt.toZModPow k g + y i) =
        A.ρ (Multiplicative.ofAdd g) (F y) := by
  let f := evalPadicResolution A (n + 1) σ.val
  let X := representationContinuousZpSet A hA
  have hc : @Continuous (Fin (n + 1) → ℤ_[p]) X.carrier _ ⊥ f := by
    change @Continuous (Fin (n + 1) → ℤ_[p]) A _ ⊥ f
    rw [← DiscreteTopology.eq_bot (α := A)]
    exact (continuous_evalPadicResolution A (n + 1)).comp (continuous_const.prodMk continuous_id)
  obtain ⟨k, F, hF, hfix⟩ := exists_factorization_fixed_values X f hc
  refine ⟨k, F, hF, hfix, fun y g ↦ ?_⟩
  obtain ⟨x, rfl⟩ := reduceTuple_surjective k y
  have hred : reduceTuple k (fun i ↦ g + x i) =
      (fun i ↦ PadicInt.toZModPow k g + reduceTuple k x i) := funext fun i ↦ map_add _ g (x i)
  rw [← hred, ← hF (fun i ↦ g + x i), ← hF x]
  exact evalHomogeneous_translate A n σ g x

end HigherToposTheory.WielandProfiniteSite
