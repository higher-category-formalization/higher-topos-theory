module

public import HigherToposTheory.Chapter7.PadicHomogeneousDescent
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The actual coefficient representation at a finite p-adic quotient

For the finite-stage cochain calculation toward HTT Warning 7.2.2.31 (April 2017,
printed p. 736 / PDF p. 754), take the actual kernel invariants of a continuous
representation over a topological ring of the p-adic group. The original action preserves this
submodule and descends to the finite cyclic group `Multiplicative (ZMod (p^k))`.
Every actual homogeneous continuous cochain with discrete continuous coefficients
has a factor into one of these genuine finite quotient representations.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation
open scoped ContRepresentation

universe u v

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]
local notation "QG" "[" p "," k "]" => Multiplicative (ZMod (p ^ k))

/-- The actual p-adic reduction as a homomorphism of multiplicatively written groups. -/
def padicReductionHom (p k : ℕ) [Fact p.Prime] : (PG p) →* (QG[p,k]) :=
  (PadicInt.toZModPow k).toAddMonoidHom.toMultiplicative

@[simp]
theorem padicReductionHom_ofAdd (k : ℕ) (g : ℤ_[p]) :
    padicReductionHom p k (Multiplicative.ofAdd g) =
      Multiplicative.ofAdd (PadicInt.toZModPow k g) := rfl

/-- The actual group reduction to each finite cyclic quotient is surjective. -/
theorem padicReductionHom_surjective (k : ℕ) : Function.Surjective (padicReductionHom p k) := by
  intro q
  obtain ⟨g, hg⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k) q.toAdd
  exact ⟨Multiplicative.ofAdd g, hg⟩

variable {R : Type u} [Ring R] [TopologicalSpace R]

/-- The actual submodule of invariants under the kernel of the finite quotient. -/
abbrev kernelFixedSubmodule (A : TopRep.{v} R (PG p)) (k : ℕ) : Submodule R A :=
  (A.ρ.restrict (padicReductionHom p k).ker.subtype).invariants

/-- Membership in the invariant submodule is exactly fixation by the kernel of the
original additive p-adic reduction. -/
theorem mem_kernelFixedSubmodule_iff (A : TopRep.{v} R (PG p)) (k : ℕ) (x : A) :
    x ∈ kernelFixedSubmodule A k ↔ ∀ g : ℤ_[p], PadicInt.toZModPow k g = 0 →
      A.ρ (Multiplicative.ofAdd g) x = x := by
  constructor
  · intro hx g hg
    change ∀ h : (padicReductionHom p k).ker, A.ρ h.val x = x at hx
    exact hx ⟨Multiplicative.ofAdd g, hg⟩
  · intro hx
    change ∀ h : (padicReductionHom p k).ker, A.ρ h.val x = x
    intro g
    exact hx g.val.toAdd g.property

/-- Commutativity of the p-adic group makes its kernel-fixed submodule invariant
under the whole original group action. -/
theorem kernelFixedSubmodule_invariant (A : TopRep.{v} R (PG p)) (k : ℕ) (g : PG p)
    (x : A) (hx : x ∈ kernelFixedSubmodule A k) :
    A.ρ g x ∈ kernelFixedSubmodule A k := by
  change ∀ h : (padicReductionHom p k).ker, A.ρ h.val x = x at hx
  change ∀ h : (padicReductionHom p k).ker, A.ρ h.val (A.ρ g x) = A.ρ g x
  intro h
  rw [ContRepresentation.apply_apply, mul_comm, ← ContRepresentation.apply_apply]
  exact congrArg (fun y : A ↦ A.ρ g y) (hx h)

/-- The original continuous linear action, restricted to the actual invariant submodule. -/
def kernelFixedRepresentation (A : TopRep.{v} R (PG p)) (k : ℕ) :
    ContRepresentation R (PG p) (kernelFixedSubmodule A k) :=
  ContRepresentation.ofMonoidHom {
    toFun g := (A.ρ g).restrict (kernelFixedSubmodule_invariant A k g)
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      change A.ρ 1 x.val = x.val
      rw [map_one]
      rfl
    map_mul' g h := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      change A.ρ (g * h) x.val = A.ρ g (A.ρ h x.val)
      rw [← ContRepresentation.apply_apply] }

/-- The quotient kernel acts trivially on the kernel-fixed submodule. -/
theorem kernelFixedRepresentation_kernel (A : TopRep.{v} R (PG p)) (k : ℕ) :
    (padicReductionHom p k).ker ≤ (kernelFixedRepresentation A k).toMonoidHom.ker := by
  intro g hg
  change kernelFixedRepresentation A k g = 1
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact (mem_kernelFixedSubmodule_iff A k x.val).mp x.property g.toAdd hg

/-- The actual quotient group is identified with the multiplicative notation for
`ZMod (p ^ k)` by the surjective reduction homomorphism. -/
def padicReductionEquiv (p k : ℕ) [Fact p.Prime] :
    (PG p) ⧸ (padicReductionHom p k).ker ≃* (QG[p,k]) :=
  QuotientGroup.liftEquiv _ (padicReductionHom_surjective k) rfl

/-- The genuine finite quotient representation of the actual invariant submodule. -/
def finiteQuotientRepresentation (A : TopRep.{v} R (PG p)) (k : ℕ) :
    ContRepresentation R (QG[p,k]) (kernelFixedSubmodule A k) :=
  ContRepresentation.ofMonoidHom
    ((QuotientGroup.lift _ (kernelFixedRepresentation A k).toMonoidHom
      (kernelFixedRepresentation_kernel A k)).comp (padicReductionEquiv p k).symm.toMonoidHom)

/-- The finite quotient representation evaluated on the reduction of a p-adic group
element agrees with its original action on every invariant coefficient. -/
@[simp]
theorem finiteQuotientRepresentation_apply (A : TopRep.{v} R (PG p)) (k : ℕ)
    (g : PG p) (x : kernelFixedSubmodule A k) :
    ((finiteQuotientRepresentation A k (padicReductionHom p k g)) x).val = A.ρ g x.val := by
  have h : (padicReductionEquiv p k).symm (padicReductionHom p k g) =
      (g : (PG p) ⧸ (padicReductionHom p k).ker) := by
    apply (padicReductionEquiv p k).injective
    rw [MulEquiv.apply_symm_apply]
    exact (QuotientGroup.liftEquiv_coe _ _ _ g).symm
  change ((QuotientGroup.lift _ (kernelFixedRepresentation A k).toMonoidHom
    (kernelFixedRepresentation_kernel A k)) ((padicReductionEquiv p k).symm
    (padicReductionHom p k g)) x).val = _
  rw [h, QuotientGroup.lift_mk]
  rfl

/-- The finite quotient representation, bundled in Mathlib's category of topological
representations. -/
abbrev finiteQuotientTopRep (A : TopRep.{v} R (PG p)) (k : ℕ) :
    TopRep.{v} R (QG[p,k]) := TopRep.of (finiteQuotientRepresentation A k)

/-- The actual invariant-submodule inclusion is an intertwining map after restricting
the finite quotient action along the p-adic reduction. -/
def finiteQuotientInclusion (A : TopRep.{v} R (PG p)) (k : ℕ) :
    (finiteQuotientRepresentation A k).restrict (padicReductionHom p k) →ⁱL A.ρ where
  toContinuousLinearMap := (kernelFixedSubmodule A k).subtypeL
  isIntertwining' g := by
    ext x
    exact finiteQuotientRepresentation_apply A k g x

/-- The actual coefficient intertwining map is the underlying submodule inclusion. -/
@[simp]
theorem finiteQuotientInclusion_apply (A : TopRep.{v} R (PG p)) (k : ℕ)
    (x : kernelFixedSubmodule A k) : finiteQuotientInclusion A k x = x.val := rfl

/-- An actual invariant homogeneous cochain factors through an equivariant function
on finite quotient group tuples with values in the actual invariant submodule. -/
theorem exists_finiteRepresentation_factor (A : TopRep.{v} ℤ (PG p)) [DiscreteTopology A]
    (hA : ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a))
    (n : ℕ) (σ : (A.homogeneousCochains).X n) :
    ∃ k : ℕ, ∃ F : (Fin (n + 1) → QG[p,k]) → kernelFixedSubmodule A k,
      (∀ x, evalPadicResolution A (n + 1) σ.val x =
        (F (fun i ↦ padicReductionHom p k (Multiplicative.ofAdd (x i)))).val) ∧
      ∀ y q, F (fun i ↦ q * y i) = finiteQuotientRepresentation A k q (F y) := by
  obtain ⟨k, F, hF, hfix, hequiv⟩ := exists_finiteLevel_homogeneous A hA n σ
  let F' : (Fin (n + 1) → QG[p,k]) → kernelFixedSubmodule A k := fun y ↦
    ⟨F (fun i ↦ (y i).toAdd),
      (mem_kernelFixedSubmodule_iff A k _).mpr (hfix _)⟩
  refine ⟨k, F', hF, fun y q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := padicReductionHom_surjective k q
  apply Subtype.ext
  rw [finiteQuotientRepresentation_apply]
  exact hequiv (fun i ↦ (y i).toAdd) g.toAdd

end HigherToposTheory.WielandProfiniteSite
