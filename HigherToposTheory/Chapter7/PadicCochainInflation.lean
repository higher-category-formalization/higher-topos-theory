module

public import HigherToposTheory.Chapter7.PadicFiniteRepresentation
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Finite-level inflation of actual p-adic continuous cochains

The finite quotient coefficient representations give actual inflation maps of
Mathlib's homogeneous continuous cochain complexes. Each map is injective in
every degree, and every actual invariant cochain for discrete continuous
integral coefficients is inflated from a finite level. In particular a closed
cochain lifts to a closed finite-stage cochain. This is a finite-level input
for the cohomological dimension of the p-adic group cited in HTT Warning
7.2.2.31 (April 2017, printed p. 736 / PDF p. 754).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation ContinuousCohomology

universe u v

namespace HigherToposTheory.WielandProfiniteSite

/-- The finite cyclic quotient carries the discrete topology. The declaration is scoped
so other uses of the multiplicative notation for `ZMod` need not adopt this topology. -/
scoped instance discreteZModGroupTopology (m : ℕ) : TopologicalSpace (Multiplicative (ZMod m)) := ⊥

/-- The topology just chosen is discrete. -/
scoped instance discreteZModGroup (m : ℕ) : DiscreteTopology (Multiplicative (ZMod m)) := ⟨rfl⟩

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]
local notation "QG" "[" p "," k "]" => Multiplicative (ZMod (p ^ k))

/-- The finite reduction as an actual continuous monoid homomorphism. -/
def padicReductionContinuousHom (p k : ℕ) [Fact p.Prime] : (PG p) →ₜ* QG[p,k] where
  toMonoidHom := padicReductionHom p k
  continuous_toFun := continuous_padicReduction k

variable {R : Type u} [Ring R] [TopologicalSpace R]

/-- The genuine coefficient inclusion as a morphism from the restricted finite-stage
representation to the original one. -/
def finiteInflationInclusion (A : TopRep.{v} R (PG p)) (k : ℕ) :
    TopRep.res (padicReductionHom p k) (finiteQuotientTopRep A k) ⟶ A :=
  TopRep.ofHom (finiteQuotientInclusion A k)

/-- The actual inflation cochain map supplied by Mathlib's continuous-cohomology functoriality. -/
abbrev finiteInflationCochains (A : TopRep.{v} R (PG p)) (k : ℕ) :=
  ContinuousCohomology.cochainsMap (padicReductionContinuousHom p k) (finiteInflationInclusion A k)

/-- Repeated currying over the discrete finite quotient gives an actual iterated
continuous cochain from a finite tuple function. -/
def finiteTupleCochain (B : TopRep.{v} ℤ QG[p,k]) :
    (n : ℕ) → ((Fin n → QG[p,k]) → B) → B.resolutionX n
  | 0, F => F Fin.elim0
  | n + 1, F => ⟨fun q ↦ finiteTupleCochain B n (fun x ↦ F (Fin.cons q x)),
      continuous_of_discreteTopology⟩

omit [Fact p.Prime] in
/-- The actual coinduced group action on a finite tuple cochain is simultaneous inverse
translation followed by the original coefficient action. -/
theorem finiteTupleCochain_action (B : TopRep.{v} ℤ QG[p,k]) (n : ℕ)
    (F : (Fin n → QG[p,k]) → B) (g : QG[p,k]) :
    (B.resolutionX n).ρ g (finiteTupleCochain B n F) =
      finiteTupleCochain B n (fun x ↦ B.ρ g (F (fun i ↦ g⁻¹ * x i))) := by
  induction n with
  | zero =>
    change B.ρ g (F Fin.elim0) = B.ρ g (F (fun i ↦ g⁻¹ * Fin.elim0 i))
    congr 2
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    apply ContinuousMap.ext
    intro x
    change (B.resolutionX n).ρ g (finiteTupleCochain B n (fun y ↦ F (Fin.cons (g⁻¹ * x) y))) =
      finiteTupleCochain B n (fun y ↦ B.ρ g (F (fun i ↦ g⁻¹ * (Fin.cons x y : Fin (n + 1) → QG[p,k]) i)))
    rw [ih]
    congr 1
    funext y
    have h : Fin.cons (g⁻¹ * x) (fun i ↦ g⁻¹ * y i) =
        fun i ↦ g⁻¹ * (Fin.cons x y : Fin (n + 1) → QG[p,k]) i := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
    rw [h]

/-- A finite quotient tuple function satisfying actual diagonal equivariance defines
a genuine invariant homogeneous cochain of the finite quotient. -/
def finiteTupleInvariant (B : TopRep.{v} ℤ QG[p,k]) (n : ℕ)
    (F : (Fin (n + 1) → QG[p,k]) → B)
    (hF : ∀ y g, F (fun i ↦ g * y i) = B.ρ g (F y)) : (B.homogeneousCochains).X n :=
  ⟨finiteTupleCochain B (n + 1) F, by
    intro g
    change (B.resolutionX (n + 1)).ρ g (finiteTupleCochain B (n + 1) F) = _
    rw [finiteTupleCochain_action]
    congr 1
    funext y
    simpa only [mul_inv_cancel_left] using (hF (fun i ↦ g⁻¹ * y i) g).symm⟩

/-- On actual iterated cochains, Mathlib's resolution inflation evaluates by exactly the
coordinatewise quotient homomorphism and the original submodule inclusion. -/
theorem evalResolutionInflation (A : TopRep.{v} ℤ (PG p)) (k n : ℕ)
    (F : (Fin n → QG[p,k]) → kernelFixedSubmodule A k) (x : Fin n → ℤ_[p]) :
    evalPadicResolution A n ((ContinuousCohomology.resolutionMap
      (padicReductionContinuousHom p k) (finiteInflationInclusion A k) n).hom
      (finiteTupleCochain (finiteQuotientTopRep A k) n F)) x =
        (F (fun i ↦ padicReductionHom p k (Multiplicative.ofAdd (x i)))).val := by
  induction n with
  | zero =>
    change (F Fin.elim0).val = (F (fun i ↦ padicReductionHom p k (Multiplicative.ofAdd (x i)))).val
    congr 2
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    change evalPadicResolution A n ((ContinuousCohomology.resolutionMap
      (padicReductionContinuousHom p k) (finiteInflationInclusion A k) n).hom
      (finiteTupleCochain (finiteQuotientTopRep A k) n
        (fun y ↦ F (Fin.cons (padicReductionHom p k (Multiplicative.ofAdd (x 0))) y))))
      (Fin.tail x) = _
    rw [ih]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

/-- The resolution inflation map is injective in every degree, by the actual surjectivity
of reduction and injectivity of the coefficient inclusion. -/
theorem inflationResolution_injective (A : TopRep.{v} ℤ (PG p)) (k n : ℕ) :
    Function.Injective (ContinuousCohomology.resolutionMap (padicReductionContinuousHom p k)
      (finiteInflationInclusion A k) n).hom := by
  induction n with
  | zero => exact Subtype.val_injective
  | succ n ih =>
    intro x y h
    apply ContinuousMap.ext
    intro q
    obtain ⟨g, rfl⟩ := padicReductionHom_surjective k q
    apply ih
    exact congrArg (fun f : C(PG p, A.resolutionX n) ↦ f g) h

/-- The actual finite-level inflation cochain map is degreewise injective. -/
theorem finiteInflationCochains_injective (A : TopRep.{v} ℤ (PG p)) (k n : ℕ) :
    Function.Injective ((finiteInflationCochains A k).f n) := by
  intro σ τ h
  apply Subtype.ext
  apply inflationResolution_injective A k (n + 1)
  exact congrArg Subtype.val h

/-- Every actual invariant homogeneous cochain with discrete continuous coefficients
comes from an actual invariant cochain at one finite quotient stage. -/
theorem exists_finiteInflation_cochain (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (n : ℕ) (σ : (A.homogeneousCochains).X n) :
    ∃ k : ℕ, ∃ τ : ((finiteQuotientTopRep A k).homogeneousCochains).X n,
      (finiteInflationCochains A k).f n τ = σ := by
  obtain ⟨k, F, hF, hequiv⟩ := exists_finiteRepresentation_factor A hA n σ
  let τ := finiteTupleInvariant (finiteQuotientTopRep A k) n F hequiv
  refine ⟨k, τ, ?_⟩
  apply Subtype.ext
  apply evalPadicResolution_injective A (n + 1)
  funext x
  change evalPadicResolution A (n + 1) ((ContinuousCohomology.resolutionMap
    (padicReductionContinuousHom p k) (finiteInflationInclusion A k) (n + 1)).hom
    (finiteTupleCochain (finiteQuotientTopRep A k) (n + 1) F)) x = _
  rw [evalResolutionInflation, hF]

/-- Every genuine closed cochain admits a closed lift at a finite quotient stage:
the inflation map commutes with the differential and is injective in the next degree. -/
theorem exists_finiteInflation_closed (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (n : ℕ) (σ : (A.homogeneousCochains).X n)
    (hσ : (A.homogeneousCochains.d n (n + 1)) σ = 0) :
    ∃ k : ℕ, ∃ τ : ((finiteQuotientTopRep A k).homogeneousCochains).X n,
      (finiteInflationCochains A k).f n τ = σ ∧
      ((finiteQuotientTopRep A k).homogeneousCochains.d n (n + 1)) τ = 0 := by
  obtain ⟨k, τ, hτ⟩ := exists_finiteInflation_cochain A hA n σ
  refine ⟨k, τ, hτ, ?_⟩
  apply finiteInflationCochains_injective A k (n + 1)
  have hc := (ConcreteCategory.congr_hom ((finiteInflationCochains A k).comm n (n + 1)) τ).symm
  change (finiteInflationCochains A k).f (n + 1)
      (((finiteQuotientTopRep A k).homogeneousCochains.d n (n + 1)) τ) =
    (A.homogeneousCochains.d n (n + 1)) ((finiteInflationCochains A k).f n τ) at hc
  rw [hτ, hσ] at hc
  simpa using hc

end HigherToposTheory.WielandProfiniteSite
