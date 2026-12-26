module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Finiteness.Prod

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Reduced projective class group `K̃₀(R)` and Wall's algebraic finiteness obstruction

This module develops the algebraic K-theory behind
[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440) (April 2017,
printed pp. 422–423) and Wall's finiteness obstruction ([Wall 1965, *Finiteness Conditions
for CW-Complexes*]):

* `ReducedK0 R`: the reduced projective class group `K̃₀(R)` of a ring `R`, defined as the
  quotient of finitely generated projective `R`-modules by stable isomorphism
  (`P ⊕ Rᵐ ≃ₗ[R] Q ⊕ Rⁿ`). It forms an `AddCommGroup`, with `[P] = 0` iff `P` is stably
  free (`ReducedK0.ofModule_eq_zero_iff`).
* `ReducedK0.subsingleton_of_pid` and `ReducedK0.subsingleton_int`: `K̃₀(ℤ) = 0`, explaining
  why Wall's obstruction vanishes automatically for simply connected spaces.
* `ReducedK0.map`: functoriality of `K̃₀` along arbitrary (not necessarily commutative) ring
  homomorphisms `φ : R →+* S`, defined via idempotent matrix presentations.
* `wallEulerChar`: the Euler characteristic `∑ (-1)^i [C_i] ∈ K̃₀(R)` of a bounded chain
  complex of finitely generated projective `R`-modules, proved to vanish on bounded acyclic
  complexes (`wallEulerChar_eq_zero_of_exact`), vanish on bounded free complexes
  (`wallEulerChar_eq_zero_of_free`), and be invariant under quasi-isomorphisms
  (`wallEulerChar_eq_of_quasiIso`).
-/

public section

open CategoryTheory

universe u v

namespace HigherToposTheory

/-! ### Part 1: The reduced projective class group `K̃₀(R)` -/

/-- A finitely generated projective `R`-module in the same universe as `R`. -/
structure FgProjMod (R : Type u) [Ring R] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]

attribute [instance] FgProjMod.addCommGroup FgProjMod.module FgProjMod.finite FgProjMod.projective

/-- Left `R`-linear map `(Fin m → R) →ₗ[R] (Fin n → R)` given by right multiplication by an
`m × n` matrix `A`. Works for arbitrary (possibly noncommutative) rings `R`. -/
@[expose] def rightMulLinear {R : Type u} [Ring R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    (Fin m → R) →ₗ[R] (Fin n → R) where
  toFun v j := ∑ i : Fin m, v i * A i j
  map_add' u v := by ext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by ext j; simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem rightMulLinear_apply {R : Type u} [Ring R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (v : Fin m → R) (j : Fin n) :
    rightMulLinear A v j = ∑ i : Fin m, v i * A i j := rfl

theorem rightMulLinear_comp {R : Type u} [Ring R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    (rightMulLinear B).comp (rightMulLinear A) = rightMulLinear (A * B) := by
  apply LinearMap.ext; intro v; ext j
  simp only [LinearMap.comp_apply, rightMulLinear_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

theorem rightMulLinear_one {R : Type u} [Ring R] (n : ℕ) :
    rightMulLinear (1 : Matrix (Fin n) (Fin n) R) = LinearMap.id := by
  apply LinearMap.ext; intro v; ext j
  simp [rightMulLinear_apply, Matrix.one_apply]

/-- Matrix of an `R`-linear map `(Fin m → R) →ₗ[R] (Fin n → R)` with respect to the standard
basis, for right-multiplication action: `A i j = f (Pi.single i 1) j`. -/
def rightMatrixOfLinear {R : Type u} [Ring R] {m n : ℕ}
    (f : (Fin m → R) →ₗ[R] (Fin n → R)) : Matrix (Fin m) (Fin n) R :=
  fun i j ↦ f (Pi.single i 1) j

theorem rightMulLinear_rightMatrixOfLinear {R : Type u} [Ring R] {m n : ℕ}
    (f : (Fin m → R) →ₗ[R] (Fin n → R)) :
    rightMulLinear (rightMatrixOfLinear f) = f := by
  apply LinearMap.ext; intro v; ext j
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : R) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp [rightMulLinear_apply, rightMatrixOfLinear, map_sum, map_smul, Finset.sum_apply]

theorem rightMatrixOfLinear_rightMulLinear {R : Type u} [Ring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) :
    rightMatrixOfLinear (rightMulLinear A) = A := by
  ext i j
  simp [rightMatrixOfLinear, rightMulLinear_apply, Pi.single_apply]

namespace FgProjMod

variable {R : Type u} [Ring R]

/-- The free `R`-module `Fin n → R` as a finitely generated projective module. -/
@[expose] def free (R : Type u) [Ring R] (n : ℕ) : FgProjMod R where
  carrier := Fin n → R

/-- Direct sum of two finitely generated projective `R`-modules. -/
@[expose] def prod (P Q : FgProjMod R) : FgProjMod R where
  carrier := P.carrier × Q.carrier

/-- Package any finitely generated projective `R`-module (from any universe `v`) into `FgProjMod R`
using `Shrink.{u}`. -/
noncomputable def ofModule (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : FgProjMod R :=
  haveI : Small.{u} M := Module.Finite.small.{u} R M
  let e : M ≃ₗ[R] Shrink.{u} M := (Shrink.linearEquiv R M).symm
  { carrier := Shrink.{u} M
    addCommGroup := inferInstance
    module := inferInstance
    finite := Module.Finite.equiv e
    projective := Module.Projective.of_equiv e }

/-- The finitely generated projective `R`-module cut out as the range of an idempotent matrix
`E : Matrix (Fin n) (Fin n) R` (`E * E = E`). -/
@[expose] def ofIdempotent {n : ℕ} (E : Matrix (Fin n) (Fin n) R) (hE : E * E = E) : FgProjMod R :=
  let f := rightMulLinear E
  have hidem : ∀ v, f (f v) = f v := fun v ↦ by
    have h := LinearMap.congr_fun (rightMulLinear_comp E E) v
    rw [hE] at h
    exact h
  let r : (Fin n → R) →ₗ[R] LinearMap.range f := f.rangeRestrict
  let i : LinearMap.range f →ₗ[R] (Fin n → R) := (LinearMap.range f).subtype
  have hri : r.comp i = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, v, rfl⟩
    apply Subtype.ext
    exact hidem v
  have hr_surj : Function.Surjective r := fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩
  { carrier := LinearMap.range f
    addCommGroup := inferInstance
    module := inferInstance
    finite := Module.Finite.of_surjective r hr_surj
    projective := Module.Projective.of_split i r hri }

/-- Every finitely generated projective `R`-module is a direct summand of `Fin n → R`. -/
theorem exists_complement (P : FgProjMod R) :
    ∃ (n : ℕ) (Q : FgProjMod R), Nonempty ((P.carrier × Q.carrier) ≃ₗ[R] (Fin n → R)) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := P.carrier)
  let eFin : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let π : (Fin s.card → R) →ₗ[R] P.carrier :=
    { toFun := fun v ↦ ∑ i : Fin s.card, v i • (eFin.symm i).1
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs]
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      refine ⟨Pi.single (M := fun _ : Fin s.card ↦ R) (eFin ⟨y, hy⟩) (1 : R), ?_⟩
      change ∑ i : Fin s.card,
        Pi.single (M := fun _ : Fin s.card ↦ R) (eFin ⟨y, hy⟩) (1 : R) i • (eFin.symm i).1 = y
      simp [Pi.single_apply]
    · exact ⟨0, map_zero π⟩
    · rintro y z _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, map_add π a b⟩
    · rintro r y _ ⟨a, rfl⟩
      exact ⟨r • a, map_smul π r a⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hπσ : ∀ x, π (σ x) = x := fun x ↦ LinearMap.congr_fun hσ x
  let Qcarrier := LinearMap.ker π
  let e : (P.carrier × Qcarrier) ≃ₗ[R] (Fin s.card → R) :=
    { toFun := fun pq ↦ σ pq.1 + pq.2.1
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
      map_smul' := fun r a ↦ by
        change σ (r • a.1) + (r • a.2).1 = r • (σ a.1 + a.2.1)
        simp [map_smul, smul_add]
      invFun := fun v ↦ (π v, ⟨v - σ (π v), by rw [LinearMap.mem_ker, map_sub, hπσ, sub_self]⟩)
      left_inv := fun ⟨p, ⟨q, hq⟩⟩ ↦ by
        rw [LinearMap.mem_ker] at hq
        apply Prod.ext
        · change π (σ p + q) = p
          rw [map_add, hπσ, hq, add_zero]
        · apply Subtype.ext
          change (σ p + q) - σ (π (σ p + q)) = q
          rw [map_add, hπσ, hq, add_zero, add_sub_cancel_left]
      right_inv := fun v ↦ add_sub_cancel _ _ }
  have hQfin : Module.Finite R Qcarrier :=
    Module.Finite.of_surjective (LinearMap.snd R P.carrier Qcarrier ∘ₗ e.symm.toLinearMap)
      ((LinearMap.snd_surjective (R := R)).comp e.symm.surjective)
  have hQproj : Module.Projective R Qcarrier :=
    Module.Projective.of_split (e.toLinearMap ∘ₗ LinearMap.inr R P.carrier Qcarrier)
      (LinearMap.snd R P.carrier Qcarrier ∘ₗ e.symm.toLinearMap)
      (LinearMap.ext fun q ↦ by
        change (e.symm (e (0, q))).2 = q
        rw [LinearEquiv.symm_apply_apply])
  exact ⟨s.card, { carrier := Qcarrier, finite := hQfin, projective := hQproj }, ⟨e⟩⟩

/-- Every finitely generated projective `R`-module is isomorphic to the range of an idempotent
matrix. -/
theorem exists_idempotent_matrix (P : FgProjMod R) :
    ∃ (n : ℕ) (E : Matrix (Fin n) (Fin n) R) (hE : E * E = E),
      Nonempty (P.carrier ≃ₗ[R] (ofIdempotent E hE).carrier) := by
  obtain ⟨n, Q, ⟨e⟩⟩ := P.exists_complement
  let proj : (Fin n → R) →ₗ[R] (Fin n → R) :=
    e.toLinearMap ∘ₗ LinearMap.inl R P.carrier Q.carrier ∘ₗ
      LinearMap.fst R P.carrier Q.carrier ∘ₗ e.symm.toLinearMap
  have hproj_idem : proj.comp proj = proj := by
    apply LinearMap.ext; intro v
    simp [proj]
  let E : Matrix (Fin n) (Fin n) R := rightMatrixOfLinear proj
  have hE_lin : rightMulLinear E = proj := rightMulLinear_rightMatrixOfLinear proj
  have hE : E * E = E := by
    rw [← rightMatrixOfLinear_rightMulLinear (E * E), ← rightMulLinear_comp, hE_lin,
      hproj_idem, ← hE_lin, rightMatrixOfLinear_rightMulLinear]
  refine ⟨n, E, hE, ⟨{
    toFun := fun p ↦ ⟨e (p, 0), by
      rw [hE_lin]
      exact ⟨e (p, 0), by simp [proj]⟩⟩
    map_add' := fun a b ↦ by
      apply Subtype.ext
      change e (a + b, 0) = e (a, 0) + e (b, 0)
      rw [← map_add]; simp
    map_smul' := fun r a ↦ by
      apply Subtype.ext
      change e (r • a, 0) = r • e (a, 0)
      rw [← map_smul]; simp
    invFun := fun x ↦ (e.symm x.1).1
    left_inv := fun p ↦ by simp
    right_inv := fun ⟨x, v, hv⟩ ↦ by
      apply Subtype.ext
      change e ((e.symm x).1, 0) = x
      have hv' : proj v = x := hE_lin ▸ hv
      rw [← hv']
      simp [proj] }⟩⟩

/-- Helper equivalence `(Fin m → R) × (Fin n → R) ≃ₗ[R] (Fin (m + n) → R)`. -/
@[expose] def freeProdEquiv (R : Type u) [Ring R] (m n : ℕ) :
    ((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin (m + n) → R) where
  toFun uv k := (finSumFinEquiv.symm k).elim uv.1 uv.2
  map_add' a b := by
    ext k
    cases hk : finSumFinEquiv.symm k <;> simp [hk]
  map_smul' r a := by
    ext k
    cases hk : finSumFinEquiv.symm k <;> simp [hk]
  invFun w := (fun i ↦ w (finSumFinEquiv (Sum.inl i)), fun j ↦ w (finSumFinEquiv (Sum.inr j)))
  left_inv uv := by
    apply Prod.ext <;> ext i <;> simp
  right_inv w := by
    ext k
    cases hk : finSumFinEquiv.symm k with
    | inl i =>
      have hk' : k = finSumFinEquiv (Sum.inl i) := (finSumFinEquiv.symm_apply_eq).1 hk
      simp [hk']
    | inr j =>
      have hk' : k = finSumFinEquiv (Sum.inr j) := (finSumFinEquiv.symm_apply_eq).1 hk
      simp [hk']

/-- Stable isomorphism relation on finitely generated projective `R`-modules. -/
def StableEquiv (P Q : FgProjMod R) : Prop :=
  ∃ m n : ℕ, Nonempty ((P.carrier × (Fin m → R)) ≃ₗ[R] (Q.carrier × (Fin n → R)))

theorem stableEquiv_refl (P : FgProjMod R) : StableEquiv P P :=
  ⟨0, 0, ⟨LinearEquiv.refl R _⟩⟩

theorem stableEquiv_symm {P Q : FgProjMod R} (h : StableEquiv P Q) : StableEquiv Q P := by
  obtain ⟨m, n, ⟨e⟩⟩ := h
  exact ⟨n, m, ⟨e.symm⟩⟩

theorem stableEquiv_trans {P Q S : FgProjMod R} (h1 : StableEquiv P Q) (h2 : StableEquiv Q S) :
    StableEquiv P S := by
  obtain ⟨m₁, n₁, ⟨e₁⟩⟩ := h1
  obtain ⟨m₂, n₂, ⟨e₂⟩⟩ := h2
  refine ⟨m₁ + m₂, n₂ + n₁, ⟨?_⟩⟩
  exact
    ((LinearEquiv.refl R P.carrier).prodCongr (freeProdEquiv R m₁ m₂).symm).trans
      ((LinearEquiv.prodAssoc R P.carrier (Fin m₁ → R) (Fin m₂ → R)).symm.trans
        ((e₁.prodCongr (LinearEquiv.refl R _)).trans
          ((LinearEquiv.prodAssoc R _ _ _).trans
            (((LinearEquiv.refl R Q.carrier).prodCongr
              (LinearEquiv.prodComm R (Fin n₁ → R) (Fin m₂ → R))).trans
              ((LinearEquiv.prodAssoc R _ _ _).symm.trans
                ((e₂.prodCongr (LinearEquiv.refl R _)).trans
                  ((LinearEquiv.prodAssoc R _ _ _).trans
                    ((LinearEquiv.refl R S.carrier).prodCongr (freeProdEquiv R n₂ n₁)))))))))

/-- Setoid of stable isomorphism on `FgProjMod R`. -/
@[expose] def stableSetoid (R : Type u) [Ring R] : Setoid (FgProjMod R) where
  r := StableEquiv
  iseqv := ⟨stableEquiv_refl, stableEquiv_symm, stableEquiv_trans⟩

theorem stableEquiv_prod {P₁ P₂ Q₁ Q₂ : FgProjMod R}
    (h1 : StableEquiv P₁ P₂) (h2 : StableEquiv Q₁ Q₂) :
    StableEquiv (P₁.prod Q₁) (P₂.prod Q₂) := by
  obtain ⟨m₁, n₁, ⟨e₁⟩⟩ := h1
  obtain ⟨m₂, n₂, ⟨e₂⟩⟩ := h2
  refine ⟨m₁ + m₂, n₁ + n₂, ⟨?_⟩⟩
  let swap₁ : ((P₁.carrier × Q₁.carrier) × ((Fin m₁ → R) × (Fin m₂ → R))) ≃ₗ[R]
      ((P₁.carrier × (Fin m₁ → R)) × (Q₁.carrier × (Fin m₂ → R))) :=
    { toFun := fun ⟨⟨p, q⟩, ⟨a, b⟩⟩ ↦ ((p, a), (q, b))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨p, a⟩, ⟨q, b⟩⟩ ↦ ((p, q), (a, b))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let swap₂ : ((P₂.carrier × (Fin n₁ → R)) × (Q₂.carrier × (Fin n₂ → R))) ≃ₗ[R]
      ((P₂.carrier × Q₂.carrier) × ((Fin n₁ → R) × (Fin n₂ → R))) :=
    { toFun := fun ⟨⟨p, a⟩, ⟨q, b⟩⟩ ↦ ((p, q), (a, b))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨p, q⟩, ⟨a, b⟩⟩ ↦ ((p, a), (q, b))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact
    ((LinearEquiv.refl R _).prodCongr (freeProdEquiv R m₁ m₂).symm).trans
      (swap₁.trans ((e₁.prodCongr e₂).trans
        (swap₂.trans ((LinearEquiv.refl R _).prodCongr (freeProdEquiv R n₁ n₂)))))

end FgProjMod

/-- The reduced projective class group `K̃₀(R)` of a ring `R`: finitely generated projective
`R`-modules modulo stable isomorphism. -/
@[expose] def ReducedK0 (R : Type u) [Ring R] : Type (u + 1) :=
  Quotient (FgProjMod.stableSetoid R)

namespace ReducedK0

variable {R : Type u} [Ring R]

/-- The class in `K̃₀(R)` of a bundled `FgProjMod R`. -/
@[expose] def mk (P : FgProjMod R) : ReducedK0 R :=
  Quotient.mk (FgProjMod.stableSetoid R) P

/-- The class in `K̃₀(R)` of any finitely generated projective `R`-module (in any universe). -/
@[expose] noncomputable def ofModule (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : ReducedK0 R :=
  mk (FgProjMod.ofModule R M)

/-- The class in `K̃₀(R)` of the range of an idempotent matrix `E * E = E`. -/
@[expose] def ofIdempotent {n : ℕ} (E : Matrix (Fin n) (Fin n) R) (hE : E * E = E) : ReducedK0 R :=
  mk (FgProjMod.ofIdempotent E hE)

theorem mk_eq_mk_iff {P Q : FgProjMod R} :
    mk P = mk Q ↔ FgProjMod.StableEquiv P Q :=
  Quotient.eq (r := FgProjMod.stableSetoid R)

theorem mk_congr {P Q : FgProjMod R} (e : P.carrier ≃ₗ[R] Q.carrier) : mk P = mk Q :=
  mk_eq_mk_iff.2 ⟨0, 0, ⟨e.prodCongr (LinearEquiv.refl R _)⟩⟩

theorem ofModule_congr {M : Type v} {N : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (e : M ≃ₗ[R] N) :
    ofModule R M = ofModule R N := by
  have : Small.{u} M := Module.Finite.small.{u} R M
  have : Small.{u} N := Module.Finite.small.{u} R N
  exact mk_congr ((Shrink.linearEquiv R M).trans (e.trans (Shrink.linearEquiv R N).symm))

theorem mk_eq_ofModule (P : FgProjMod R) : mk P = ofModule R P.carrier := by
  have : Small.{u} P.carrier := Module.Finite.small.{u} R P.carrier
  exact mk_congr (Shrink.linearEquiv R P.carrier).symm

/-- Equivalence `((Fin 0 → R) × M) ≃ₗ[R] M`. -/
private def zeroProdEquiv (M : Type u) [AddCommGroup M] [Module R M] :
    ((Fin 0 → R) × M) ≃ₗ[R] M where
  toFun p := p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := (0, m)
  left_inv _p := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

/-- Equivalence `(M × (Fin 0 → R)) ≃ₗ[R] M`. -/
private def prodZeroEquiv (M : Type u) [AddCommGroup M] [Module R M] :
    (M × (Fin 0 → R)) ≃ₗ[R] M where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := (m, 0)
  left_inv _p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

theorem neg_wellDefined (P Q : FgProjMod R) (h : FgProjMod.StableEquiv P Q) :
    mk P.exists_complement.choose_spec.choose = mk Q.exists_complement.choose_spec.choose := by
  obtain ⟨m, n, ⟨e⟩⟩ := h
  let nP := P.exists_complement.choose
  let QP := P.exists_complement.choose_spec.choose
  let eP : (P.carrier × QP.carrier) ≃ₗ[R] (Fin nP → R) :=
    P.exists_complement.choose_spec.choose_spec.some
  let nQ := Q.exists_complement.choose
  let QQ := Q.exists_complement.choose_spec.choose
  let eQ : (Q.carrier × QQ.carrier) ≃ₗ[R] (Fin nQ → R) :=
    Q.exists_complement.choose_spec.choose_spec.some
  change mk QP = mk QQ
  rw [mk_eq_mk_iff]
  refine ⟨nQ + n, nP + m, ⟨?_⟩⟩
  let r1 : (QP.carrier × ((Q.carrier × QQ.carrier) × (Fin n → R))) ≃ₗ[R]
      (QQ.carrier × ((Q.carrier × (Fin n → R)) × QP.carrier)) :=
    { toFun := fun ⟨qp, ⟨⟨q, qq⟩, b⟩⟩ ↦ (qq, ((q, b), qp))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨qq, ⟨⟨q, b⟩, qp⟩⟩ ↦ (qp, ((q, qq), b))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let r2 : ((P.carrier × (Fin m → R)) × QP.carrier) ≃ₗ[R]
      ((P.carrier × QP.carrier) × (Fin m → R)) :=
    { toFun := fun ⟨⟨p, a⟩, qp⟩ ↦ ((p, qp), a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨⟨p, qp⟩, a⟩ ↦ ((p, a), qp)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact
    ((LinearEquiv.refl R _).prodCongr (FgProjMod.freeProdEquiv R nQ n).symm).trans
      (((LinearEquiv.refl R _).prodCongr (eQ.symm.prodCongr (LinearEquiv.refl R _))).trans
        (r1.trans
          (((LinearEquiv.refl R _).prodCongr (e.symm.prodCongr (LinearEquiv.refl R _))).trans
            (((LinearEquiv.refl R _).prodCongr r2).trans
              (((LinearEquiv.refl R _).prodCongr (eP.prodCongr (LinearEquiv.refl R _))).trans
                ((LinearEquiv.refl R _).prodCongr (FgProjMod.freeProdEquiv R nP m)))))))

instance : Zero (ReducedK0 R) where
  zero := mk (FgProjMod.free R 0)

instance : Add (ReducedK0 R) where
  add := Quotient.lift₂ (fun P Q : FgProjMod R ↦ mk (P.prod Q))
    fun _ _ _ _ h1 h2 ↦ mk_eq_mk_iff.2 (FgProjMod.stableEquiv_prod h1 h2)

noncomputable instance : Neg (ReducedK0 R) where
  neg := Quotient.lift (fun P : FgProjMod R ↦ mk P.exists_complement.choose_spec.choose)
    neg_wellDefined

noncomputable instance : AddCommGroup (ReducedK0 R) where
  add_assoc a b c := by
    induction a using Quotient.ind with | _ P =>
    induction b using Quotient.ind with | _ Q =>
    induction c using Quotient.ind with | _ S =>
    exact mk_congr (P := (P.prod Q).prod S) (Q := P.prod (Q.prod S))
      (LinearEquiv.prodAssoc R P.carrier Q.carrier S.carrier)
  zero_add a := by
    induction a using Quotient.ind with | _ P =>
    exact mk_congr (P := (FgProjMod.free R 0).prod P) (Q := P) (zeroProdEquiv P.carrier)
  add_zero a := by
    induction a using Quotient.ind with | _ P =>
    exact mk_congr (P := P.prod (FgProjMod.free R 0)) (Q := P) (prodZeroEquiv P.carrier)
  add_comm a b := by
    induction a using Quotient.ind with | _ P =>
    induction b using Quotient.ind with | _ Q =>
    exact mk_congr (P := P.prod Q) (Q := Q.prod P) (LinearEquiv.prodComm R P.carrier Q.carrier)
  neg_add_cancel a := by
    induction a using Quotient.ind with | _ P =>
    let nP := P.exists_complement.choose
    let QP := P.exists_complement.choose_spec.choose
    let eP : (P.carrier × QP.carrier) ≃ₗ[R] (Fin nP → R) :=
      P.exists_complement.choose_spec.choose_spec.some
    change mk (QP.prod P) = mk (FgProjMod.free R 0)
    rw [mk_eq_mk_iff]
    refine ⟨0, nP, ⟨?_⟩⟩
    exact (prodZeroEquiv (QP.carrier × P.carrier)).trans
      ((LinearEquiv.prodComm R QP.carrier P.carrier).trans
        (eP.trans (zeroProdEquiv (Fin nP → R)).symm))
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem mk_prod (P Q : FgProjMod R) : mk (P.prod Q) = mk P + mk Q := by
  rfl

theorem ofModule_prod (M : Type v) (N : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] :
    ofModule R (M × N) = ofModule R M + ofModule R N := by
  have : Small.{u} M := Module.Finite.small.{u} R M
  have : Small.{u} N := Module.Finite.small.{u} R N
  have : Small.{u} (M × N) := Module.Finite.small.{u} R (M × N)
  change mk (FgProjMod.ofModule R (M × N)) = mk ((FgProjMod.ofModule R M).prod (FgProjMod.ofModule R N))
  exact mk_congr ((Shrink.linearEquiv R (M × N)).trans
    ((Shrink.linearEquiv R M).symm.prodCongr (Shrink.linearEquiv R N).symm))

/-- A finitely generated projective `R`-module represents `0` in `K̃₀(R)` if and only if it is
stably free. -/
theorem ofModule_eq_zero_iff (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ofModule R M = 0 ↔ Module.IsStablyFree R M := by
  have : Small.{u} M := Module.Finite.small.{u} R M
  change mk (FgProjMod.ofModule R M) = mk (FgProjMod.free R 0) ↔ _
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨m, n, ⟨e⟩⟩
    have e' : (M × (Fin m → R)) ≃ₗ[R] (Fin n → R) :=
      ((Shrink.linearEquiv R M).symm.prodCongr (LinearEquiv.refl R _)).trans
        (e.trans (zeroProdEquiv (Fin n → R)))
    have : Module.Free R (M × (Fin m → R)) := Module.Free.of_equiv e'.symm
    exact Module.IsStablyFree.of_free_prod R M (Fin m → R)
  · intro h
    classical
    obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod R M
    let bN := Module.Free.chooseBasis R N
    let bMN := Module.Free.chooseBasis R (M × N)
    let eN : N ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R N)) → R) :=
      bN.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
    let eMN : (M × N) ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R (M × N))) → R) :=
      bMN.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivFin _).symm)
    refine ⟨Fintype.card (Module.Free.ChooseBasisIndex R N),
      Fintype.card (Module.Free.ChooseBasisIndex R (M × N)), ⟨?_⟩⟩
    exact ((Shrink.linearEquiv R M).prodCongr eN.symm).trans
      (eMN.trans (zeroProdEquiv _).symm)

/-- Every finitely generated free `R`-module vanishes in `K̃₀(R)`. -/
theorem ofModule_eq_zero_of_free (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] :
    ofModule R M = 0 :=
  (ofModule_eq_zero_iff M).2 inferInstance

/-- Every subsingleton `R`-module vanishes in `K̃₀(R)`. -/
theorem ofModule_eq_zero_of_subsingleton (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [Subsingleton M] :
    ofModule R M = 0 := by
  have : Module.Free R M := Module.Free.of_equiv
    ({ toFun := fun _ ↦ 0
       map_add' := fun _ _ ↦ by simp
       map_smul' := fun _ _ ↦ by simp
       invFun := fun _ ↦ 0
       left_inv := fun _ ↦ Subsingleton.elim _ _
       right_inv := fun _ ↦ Subsingleton.elim _ _ } : (Fin 0 → R) ≃ₗ[R] M)
  exact ofModule_eq_zero_of_free M

/-- Over a principal ideal domain, every finitely generated projective module is free, so
`K̃₀(R) = 0`. -/
theorem subsingleton_of_pid (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Subsingleton (ReducedK0 R) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices ∀ x : ReducedK0 R, x = 0 by rw [this a, this b]
  intro x
  induction x using Quotient.ind with | _ P =>
  change mk P = 0
  rw [mk_eq_ofModule]
  obtain ⟨n, Q, ⟨e⟩⟩ := P.exists_complement
  have hinj : Function.Injective (e.toLinearMap ∘ₗ LinearMap.inl R P.carrier Q.carrier) :=
    e.injective.comp (fun _ _ h ↦ (Prod.mk.inj h).1)
  have htf : Module.IsTorsionFree R P.carrier := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r x hr
    have h1 : r • (e (x, 0)) = 0 := by rw [← map_smul]; change e (r • x, r • (0 : Q.carrier)) = 0; simp [hr]
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Or.inl rfl
    · right
      have hx0 : e (x, 0) = 0 := by
        ext i
        have hi := congrFun h1 i
        simpa [hr0] using hi
      exact hinj (hx0.trans (map_zero _).symm)
  have : Module.Free R P.carrier := Module.free_of_finite_type_torsion_free'
  exact ofModule_eq_zero_of_free P.carrier

/-- `K̃₀(ℤ) = 0`. In particular, Wall's finiteness obstruction automatically vanishes for
simply connected spaces (whose fundamental group ring is `ℤ`). -/
instance subsingleton_int : Subsingleton (ReducedK0 ℤ) :=
  subsingleton_of_pid ℤ

/-! ### Part 2: Functoriality of `K̃₀` along arbitrary ring homomorphisms -/

section Map

variable {S : Type*} [Ring S]

private theorem matrix_map_mul {m n k : ℕ} (φ : R →+* S)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Block-diagonal sum of two matrices `Fin m × Fin m` and `Fin n × Fin n` on `Fin (m + n)`. -/
private def blockDiagFin {m n : ℕ} (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

private theorem blockDiagFin_mul {m n : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    blockDiagFin A₁ B₁ * blockDiagFin A₂ B₂ = blockDiagFin (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [blockDiagFin, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [Matrix.mul_apply]

private theorem blockDiagFin_map {m n : ℕ} (φ : R →+* S)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (blockDiagFin A B).map φ = blockDiagFin (A.map φ) (B.map φ) := by
  ext i j
  simp only [Matrix.map_apply, blockDiagFin, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private def ofIdempotent_blockDiagFin_equiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (hA : A * A = A)
    (B : Matrix (Fin n) (Fin n) R) (hB : B * B = B) :
    ((FgProjMod.ofIdempotent A hA).carrier × (FgProjMod.ofIdempotent B hB).carrier) ≃ₗ[R]
      (FgProjMod.ofIdempotent (blockDiagFin A B)
        (by rw [blockDiagFin_mul, hA, hB])).carrier := by
  have hmul : ∀ (u : Fin m → R) (v : Fin n → R),
      rightMulLinear (blockDiagFin A B) (FgProjMod.freeProdEquiv R m n (u, v)) =
        FgProjMod.freeProdEquiv R m n (rightMulLinear A u, rightMulLinear B v) := by
    intro u v
    ext k
    simp only [rightMulLinear_apply, blockDiagFin, Matrix.reindex_apply, Matrix.submatrix_apply,
      FgProjMod.freeProdEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    cases hk : finSumFinEquiv.symm k with
    | inl j => simp
    | inr j => simp
  exact
    { toFun := fun pq ↦
        ⟨FgProjMod.freeProdEquiv R m n (pq.1.1, pq.2.1), by
          obtain ⟨u, hu⟩ := pq.1.2
          obtain ⟨v, hv⟩ := pq.2.2
          exact ⟨FgProjMod.freeProdEquiv R m n (u, v), by rw [hmul, hu, hv]⟩⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext
        change FgProjMod.freeProdEquiv R m n (a.1.1 + b.1.1, a.2.1 + b.2.1) =
          FgProjMod.freeProdEquiv R m n (a.1.1, a.2.1) + FgProjMod.freeProdEquiv R m n (b.1.1, b.2.1)
        exact map_add (FgProjMod.freeProdEquiv R m n) (a.1.1, a.2.1) (b.1.1, b.2.1)
      map_smul' := fun r a ↦ by
        apply Subtype.ext
        change FgProjMod.freeProdEquiv R m n (r • a.1.1, r • a.2.1) =
          r • FgProjMod.freeProdEquiv R m n (a.1.1, a.2.1)
        exact map_smul (FgProjMod.freeProdEquiv R m n) r (a.1.1, a.2.1)
      invFun := fun w ↦
        let xy := (FgProjMod.freeProdEquiv R m n).symm w.1
        (⟨xy.1, by
            obtain ⟨z, hz⟩ := w.2
            let uv := (FgProjMod.freeProdEquiv R m n).symm z
            have hEq : (rightMulLinear A uv.1, rightMulLinear B uv.2) = xy := by
              apply (FgProjMod.freeProdEquiv R m n).injective
              rw [← hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hz]
            exact ⟨uv.1, congrArg Prod.fst hEq⟩⟩,
         ⟨xy.2, by
            obtain ⟨z, hz⟩ := w.2
            let uv := (FgProjMod.freeProdEquiv R m n).symm z
            have hEq : (rightMulLinear A uv.1, rightMulLinear B uv.2) = xy := by
              apply (FgProjMod.freeProdEquiv R m n).injective
              rw [← hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hz]
            exact ⟨uv.2, congrArg Prod.snd hEq⟩⟩)
      left_inv := fun pq ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> simp
      right_inv := fun w ↦ by
        apply Subtype.ext
        simp }

private def ofIdempotent_one_equiv (n : ℕ) :
    (FgProjMod.ofIdempotent (1 : Matrix (Fin n) (Fin n) R) (mul_one 1)).carrier ≃ₗ[R]
      (Fin n → R) where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, v, by rw [rightMulLinear_one]; rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two idempotent matrices with isomorphic ranges remain isomorphic after applying any ring
homomorphism `φ : R →+* S` entrywise. -/
private theorem ofIdempotent_map_equiv (φ : R →+* S) {m n : ℕ}
    (E : Matrix (Fin m) (Fin m) R) (hE : E * E = E)
    (F : Matrix (Fin n) (Fin n) R) (hF : F * F = F)
    (e : (FgProjMod.ofIdempotent E hE).carrier ≃ₗ[R] (FgProjMod.ofIdempotent F hF).carrier) :
    Nonempty ((FgProjMod.ofIdempotent (E.map φ) (by rw [← matrix_map_mul, hE])).carrier ≃ₗ[S]
      (FgProjMod.ofIdempotent (F.map φ) (by rw [← matrix_map_mul, hF])).carrier) := by
  let fE := rightMulLinear E
  let fF := rightMulLinear F
  have hidE : ∀ v, fE (fE v) = fE v := fun v ↦ by
    have h := LinearMap.congr_fun (rightMulLinear_comp E E) v; rwa [hE] at h
  have hidF : ∀ v, fF (fF v) = fF v := fun v ↦ by
    have h := LinearMap.congr_fun (rightMulLinear_comp F F) v; rwa [hF] at h
  let α : (Fin m → R) →ₗ[R] (Fin n → R) :=
    (LinearMap.range fF).subtype ∘ₗ e.toLinearMap ∘ₗ fE.rangeRestrict
  let β : (Fin n → R) →ₗ[R] (Fin m → R) :=
    (LinearMap.range fE).subtype ∘ₗ e.symm.toLinearMap ∘ₗ fF.rangeRestrict
  let A := rightMatrixOfLinear α
  let B := rightMatrixOfLinear β
  have hA : rightMulLinear A = α := rightMulLinear_rightMatrixOfLinear α
  have hB : rightMulLinear B = β := rightMulLinear_rightMatrixOfLinear β
  have hEAF : A * F = A := by
    rw [← rightMatrixOfLinear_rightMulLinear (A * F), ← rightMulLinear_comp, hA]
    have : fF.comp α = α := by
      apply LinearMap.ext; intro v; ext j
      change fF (e (fE.rangeRestrict v)).1 j = (e (fE.rangeRestrict v)).1 j
      obtain ⟨w, hw⟩ := (e (fE.rangeRestrict v)).2
      rw [← hw, hidF]
    rw [this, ← hA, rightMatrixOfLinear_rightMulLinear]
  have hFBE : B * E = B := by
    rw [← rightMatrixOfLinear_rightMulLinear (B * E), ← rightMulLinear_comp, hB]
    have : fE.comp β = β := by
      apply LinearMap.ext; intro v; ext j
      change fE (e.symm (fF.rangeRestrict v)).1 j = (e.symm (fF.rangeRestrict v)).1 j
      obtain ⟨w, hw⟩ := (e.symm (fF.rangeRestrict v)).2
      rw [← hw, hidE]
    rw [this, ← hB, rightMatrixOfLinear_rightMulLinear]
  have hAB : A * B = E := by
    rw [← rightMatrixOfLinear_rightMulLinear (A * B), ← rightMulLinear_comp, hA, hB]
    have : β.comp α = fE := by
      apply LinearMap.ext; intro v; ext j
      have h1 : (fF.rangeRestrict (e (fE.rangeRestrict v)).1 :
          (FgProjMod.ofIdempotent F hF).carrier) = e (fE.rangeRestrict v) := by
        apply Subtype.ext
        obtain ⟨w, hw⟩ := (e (fE.rangeRestrict v)).2
        change fF _ = _
        rw [← hw, hidF]
      change (e.symm (fF.rangeRestrict (e (fE.rangeRestrict v)).1)).1 j = fE v j
      rw [h1]
      have h2 := e.symm_apply_apply (fE.rangeRestrict v : (FgProjMod.ofIdempotent E hE).carrier)
      exact congrFun (congrArg Subtype.val h2) j
    rw [this, rightMatrixOfLinear_rightMulLinear]
  have hBA : B * A = F := by
    rw [← rightMatrixOfLinear_rightMulLinear (B * A), ← rightMulLinear_comp, hB, hA]
    have : α.comp β = fF := by
      apply LinearMap.ext; intro v; ext j
      have h1 : (fE.rangeRestrict (e.symm (fF.rangeRestrict v)).1 :
          (FgProjMod.ofIdempotent E hE).carrier) = e.symm (fF.rangeRestrict v) := by
        apply Subtype.ext
        obtain ⟨w, hw⟩ := (e.symm (fF.rangeRestrict v)).2
        change fE _ = _
        rw [← hw, hidE]
      change (e (fE.rangeRestrict (e.symm (fF.rangeRestrict v)).1)).1 j = fF v j
      rw [h1]
      have h2 := e.apply_symm_apply (fF.rangeRestrict v : (FgProjMod.ofIdempotent F hF).carrier)
      exact congrFun (congrArg Subtype.val h2) j
    rw [this, rightMatrixOfLinear_rightMulLinear]
  have hAF' : A.map φ * F.map φ = A.map φ := by rw [← matrix_map_mul, hEAF]
  have hBE' : B.map φ * E.map φ = B.map φ := by rw [← matrix_map_mul, hFBE]
  have hAB' : A.map φ * B.map φ = E.map φ := by rw [← matrix_map_mul, hAB]
  have hBA' : B.map φ * A.map φ = F.map φ := by rw [← matrix_map_mul, hBA]
  let fE' := rightMulLinear (E.map φ)
  let fF' := rightMulLinear (F.map φ)
  let fA' := rightMulLinear (A.map φ)
  let fB' := rightMulLinear (B.map φ)
  refine ⟨{
    toFun := fun x ↦ ⟨fA' x.1, fA' x.1, by
      have h := LinearMap.congr_fun (rightMulLinear_comp (A.map φ) (F.map φ)) x.1
      rw [hAF'] at h
      exact h⟩
    map_add' := fun a b ↦ by
      apply Subtype.ext
      change fA' (a.1 + b.1) = fA' a.1 + fA' b.1
      exact map_add fA' a.1 b.1
    map_smul' := fun r a ↦ by
      apply Subtype.ext
      change fA' (r • a.1) = r • fA' a.1
      exact map_smul fA' r a.1
    invFun := fun y ↦ ⟨fB' y.1, fB' y.1, by
      have h := LinearMap.congr_fun (rightMulLinear_comp (B.map φ) (E.map φ)) y.1
      rw [hBE'] at h
      exact h⟩
    left_inv := fun x ↦ by
      apply Subtype.ext
      obtain ⟨u, hu⟩ := x.2
      change fB' (fA' x.1) = x.1
      have h := LinearMap.congr_fun (rightMulLinear_comp (A.map φ) (B.map φ)) (fE' u)
      rw [hAB'] at h
      have hid := LinearMap.congr_fun (rightMulLinear_comp (E.map φ) (E.map φ)) u
      rw [← matrix_map_mul, hE] at hid
      rw [← hu]
      exact h.trans hid
    right_inv := fun y ↦ by
      apply Subtype.ext
      obtain ⟨v, hv⟩ := y.2
      change fA' (fB' y.1) = y.1
      have h := LinearMap.congr_fun (rightMulLinear_comp (B.map φ) (A.map φ)) (fF' v)
      rw [hBA'] at h
      have hid := LinearMap.congr_fun (rightMulLinear_comp (F.map φ) (F.map φ)) v
      rw [← matrix_map_mul, hF] at hid
      rw [← hv]
      exact h.trans hid }⟩

private theorem ofIdempotent_map_stableEquiv (φ : R →+* S) {m n : ℕ}
    (E : Matrix (Fin m) (Fin m) R) (hE : E * E = E)
    (F : Matrix (Fin n) (Fin n) R) (hF : F * F = F)
    (h : FgProjMod.StableEquiv (FgProjMod.ofIdempotent E hE) (FgProjMod.ofIdempotent F hF)) :
    ofIdempotent (E.map φ) (by rw [← matrix_map_mul, hE]) =
      ofIdempotent (F.map φ) (by rw [← matrix_map_mul, hF]) := by
  obtain ⟨a, b, ⟨e⟩⟩ := h
  let E' := blockDiagFin E (1 : Matrix (Fin a) (Fin a) R)
  let F' := blockDiagFin F (1 : Matrix (Fin b) (Fin b) R)
  have hE' : E' * E' = E' := by rw [blockDiagFin_mul, hE, mul_one]
  have hF' : F' * F' = F' := by rw [blockDiagFin_mul, hF, mul_one]
  have e' : (FgProjMod.ofIdempotent E' hE').carrier ≃ₗ[R] (FgProjMod.ofIdempotent F' hF').carrier :=
    (ofIdempotent_blockDiagFin_equiv E hE 1 (mul_one 1)).symm.trans
      (((LinearEquiv.refl R _).prodCongr (ofIdempotent_one_equiv a)).trans
        (e.trans (((LinearEquiv.refl R _).prodCongr (ofIdempotent_one_equiv b).symm).trans
          (ofIdempotent_blockDiagFin_equiv F hF 1 (mul_one 1)))))
  obtain ⟨eφ⟩ := ofIdempotent_map_equiv φ E' hE' F' hF' e'
  have hE'φ : E'.map φ = blockDiagFin (E.map φ) (1 : Matrix (Fin a) (Fin a) S) := by
    rw [blockDiagFin_map]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite φ]
  have hF'φ : F'.map φ = blockDiagFin (F.map φ) (1 : Matrix (Fin b) (Fin b) S) := by
    rw [blockDiagFin_map]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite φ]
  have h1 : ((FgProjMod.ofIdempotent (E.map φ) (by rw [← matrix_map_mul, hE])).carrier × (Fin a → S)) ≃ₗ[S]
      (FgProjMod.ofIdempotent (E'.map φ) (by rw [← matrix_map_mul, hE'])).carrier :=
    ((LinearEquiv.refl S _).prodCongr (ofIdempotent_one_equiv a).symm).trans
      ((ofIdempotent_blockDiagFin_equiv (E.map φ) (by rw [← matrix_map_mul, hE]) 1 (mul_one 1)).trans
        (LinearEquiv.ofEq (rightMulLinear (blockDiagFin (E.map φ) 1)).range
          (rightMulLinear (E'.map φ)).range (by rw [hE'φ])))
  have h2 : (FgProjMod.ofIdempotent (F'.map φ) (by rw [← matrix_map_mul, hF'])).carrier ≃ₗ[S]
      ((FgProjMod.ofIdempotent (F.map φ) (by rw [← matrix_map_mul, hF])).carrier × (Fin b → S)) :=
    (LinearEquiv.ofEq (rightMulLinear (F'.map φ)).range
      (rightMulLinear (blockDiagFin (F.map φ) 1)).range (by rw [hF'φ])).trans
      ((ofIdempotent_blockDiagFin_equiv (F.map φ) (by rw [← matrix_map_mul, hF]) 1 (mul_one 1)).symm.trans
        ((LinearEquiv.refl S _).prodCongr (ofIdempotent_one_equiv b)))
  exact mk_eq_mk_iff.2 ⟨a, b, ⟨h1.trans (eφ.trans h2)⟩⟩

/-- Functorial group homomorphism `K̃₀(R) →+ K̃₀(S)` induced by any ring homomorphism `φ : R →+* S`,
sending the class of an idempotent matrix `E` to the class of `E.map φ`. -/
noncomputable def map (φ : R →+* S) : ReducedK0 R →+ ReducedK0 S where
  toFun := Quotient.lift (fun P : FgProjMod R ↦
    let h := P.exists_idempotent_matrix
    ofIdempotent (h.choose_spec.choose.map φ)
      (by rw [← matrix_map_mul, h.choose_spec.choose_spec.choose])) fun P Q hPQ ↦ by
    let hP := P.exists_idempotent_matrix
    let hQ := Q.exists_idempotent_matrix
    have eP := hP.choose_spec.choose_spec.choose_spec.some
    have eQ := hQ.choose_spec.choose_spec.choose_spec.some
    have hPQ' : mk P = mk Q := mk_eq_mk_iff.2 hPQ
    have hIdem : FgProjMod.StableEquiv
        (FgProjMod.ofIdempotent hP.choose_spec.choose hP.choose_spec.choose_spec.choose)
        (FgProjMod.ofIdempotent hQ.choose_spec.choose hQ.choose_spec.choose_spec.choose) := by
      rw [← mk_eq_mk_iff]
      exact (mk_congr eP).symm.trans (hPQ'.trans (mk_congr eQ))
    exact ofIdempotent_map_stableEquiv φ _ _ _ _ hIdem
  map_zero' := by
    change (let h := (FgProjMod.free R 0).exists_idempotent_matrix
      ofIdempotent (h.choose_spec.choose.map φ) _) = 0
    let h := (FgProjMod.free R 0).exists_idempotent_matrix
    have h0 : FgProjMod.StableEquiv
        (FgProjMod.ofIdempotent h.choose_spec.choose h.choose_spec.choose_spec.choose)
        (FgProjMod.ofIdempotent (1 : Matrix (Fin 0) (Fin 0) R) (mul_one 1)) := by
      rw [← mk_eq_mk_iff]
      exact (mk_congr h.choose_spec.choose_spec.choose_spec.some).symm.trans
        (mk_congr (ofIdempotent_one_equiv 0).symm)
    rw [ofIdempotent_map_stableEquiv φ _ _ _ _ h0]
    exact mk_congr ((LinearEquiv.ofEq (rightMulLinear ((1 : Matrix (Fin 0) (Fin 0) R).map φ)).range
      (rightMulLinear (1 : Matrix (Fin 0) (Fin 0) S)).range (by
        congr 2; ext i; exact Fin.elim0 i)).trans (ofIdempotent_one_equiv 0))
  map_add' x y := by
    induction x using Quotient.ind with | _ P =>
    induction y using Quotient.ind with | _ Q =>
    let hP := P.exists_idempotent_matrix
    let EP := hP.choose_spec.choose
    let hEP := hP.choose_spec.choose_spec.choose
    let eP := hP.choose_spec.choose_spec.choose_spec.some
    let hQ := Q.exists_idempotent_matrix
    let EQ := hQ.choose_spec.choose
    let hEQ := hQ.choose_spec.choose_spec.choose
    let eQ := hQ.choose_spec.choose_spec.choose_spec.some
    let hPQ := (P.prod Q).exists_idempotent_matrix
    let EPQ := hPQ.choose_spec.choose
    let hEPQ := hPQ.choose_spec.choose_spec.choose
    let ePQ := hPQ.choose_spec.choose_spec.choose_spec.some
    have hBlock : FgProjMod.StableEquiv
        (FgProjMod.ofIdempotent EPQ hEPQ)
        (FgProjMod.ofIdempotent (blockDiagFin EP EQ) (by rw [blockDiagFin_mul, hEP, hEQ])) := by
      rw [← mk_eq_mk_iff]
      exact (mk_congr ePQ).symm.trans
        ((mk_congr (P := P.prod Q)
          (Q := (FgProjMod.ofIdempotent EP hEP).prod (FgProjMod.ofIdempotent EQ hEQ))
          (eP.prodCongr eQ)).trans
          (mk_congr (P := (FgProjMod.ofIdempotent EP hEP).prod (FgProjMod.ofIdempotent EQ hEQ))
            (ofIdempotent_blockDiagFin_equiv EP hEP EQ hEQ)))
    change ofIdempotent (EPQ.map φ) _ = ofIdempotent (EP.map φ) _ + ofIdempotent (EQ.map φ) _
    rw [ofIdempotent_map_stableEquiv φ _ _ _ _ hBlock]
    change mk _ = mk ((FgProjMod.ofIdempotent (EP.map φ) _).prod (FgProjMod.ofIdempotent (EQ.map φ) _))
    refine (mk_congr
      (P := FgProjMod.ofIdempotent ((blockDiagFin EP EQ).map φ) _)
      (Q := FgProjMod.ofIdempotent (blockDiagFin (EP.map φ) (EQ.map φ))
        (by rw [blockDiagFin_mul, ← matrix_map_mul, hEP, ← matrix_map_mul, hEQ]))
      (LinearEquiv.ofEq (rightMulLinear ((blockDiagFin EP EQ).map φ)).range
        (rightMulLinear (blockDiagFin (EP.map φ) (EQ.map φ))).range (by rw [blockDiagFin_map]))).trans ?_
    exact mk_congr (Q := (FgProjMod.ofIdempotent (EP.map φ) _).prod (FgProjMod.ofIdempotent (EQ.map φ) _))
      (ofIdempotent_blockDiagFin_equiv (EP.map φ) _ (EQ.map φ) _).symm

/-- `ReducedK0.map φ` sends the class of an idempotent matrix `E` to the class of `E.map φ`. -/
theorem map_ofIdempotent (φ : R →+* S) {n : ℕ} (E : Matrix (Fin n) (Fin n) R) (hE : E * E = E) :
    map φ (ofIdempotent E hE) = ofIdempotent (E.map φ) (by rw [← matrix_map_mul, hE]) := by
  let P := FgProjMod.ofIdempotent E hE
  let hP := P.exists_idempotent_matrix
  have hEq : FgProjMod.StableEquiv
      (FgProjMod.ofIdempotent hP.choose_spec.choose hP.choose_spec.choose_spec.choose) P := by
    rw [← mk_eq_mk_iff]
    exact (mk_congr hP.choose_spec.choose_spec.choose_spec.some).symm
  exact ofIdempotent_map_stableEquiv φ _ _ E hE hEq

end Map

end ReducedK0

/-! ### Part 3: Wall's Euler characteristic on bounded projective chain complexes -/

section WallEulerChar

variable {R : Type u} [Ring R]

/-- The algebraic Wall finiteness obstruction (reduced Euler characteristic) of a bounded chain
complex `C : ChainComplex (ModuleCat.{u} R) ℕ` of finitely generated projective `R`-modules,
summed over degrees `< N`. -/
noncomputable def wallEulerChar (C : ChainComplex (ModuleCat.{u} R) ℕ) (N : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)] : ReducedK0 R :=
  ∑ i : Fin N, (-1 : ℤ) ^ (i : ℕ) • ReducedK0.ofModule R (C.X i)

/-- Extending the sum by one degree adds that term's signed projective class. -/
theorem wallEulerChar_succ (C : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Projective R (C.X i)] :
    wallEulerChar C (n + 1) =
      wallEulerChar C n + (-1 : ℤ) ^ n • ReducedK0.ofModule R (C.X n) := by
  unfold wallEulerChar
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℤ) ^ i • ReducedK0.ofModule R (C.X i)),
    Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℤ) ^ i • ReducedK0.ofModule R (C.X i)),
    Finset.sum_range_succ]

/-- `wallEulerChar` is independent of the bound `N` once `C.X n` is trivial for all `n ≥ N`. -/
theorem wallEulerChar_eq_of_ge (C : ChainComplex (ModuleCat.{u} R) ℕ) {N M : ℕ}
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    (hNM : N ≤ M) (hN : ∀ n ≥ N, Subsingleton (C.X n)) :
    wallEulerChar C N = wallEulerChar C M := by
  unfold wallEulerChar
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℤ) ^ k • ReducedK0.ofModule R (C.X k)),
    Fin.sum_univ_eq_sum_range (fun k ↦ (-1 : ℤ) ^ k • ReducedK0.ofModule R (C.X k))]
  refine Finset.sum_subset (Finset.range_mono hNM) fun k _ hk ↦ ?_
  have hge : N ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
  have : Subsingleton (C.X k) := hN k hge
  rw [ReducedK0.ofModule_eq_zero_of_subsingleton, smul_zero]

/-- A sequence of classes with target term in degree zero and a shifted source summand
in positive degrees has alternating sum equal to the target Euler class minus the source
Euler class. -/
theorem alternatingSum_eq_wallEulerChar_sub
    (C P : ChainComplex (ModuleCat.{u} R) ℕ) (N : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    (termClass : ℕ → ReducedK0 R)
    (hzero : termClass 0 = ReducedK0.ofModule R (P.X 0))
    (hsucc : ∀ n, termClass (n + 1) = ReducedK0.ofModule R (C.X n) +
      ReducedK0.ofModule R (P.X (n + 1))) :
    (∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) • termClass i) =
      wallEulerChar P (N + 1) - wallEulerChar C N := by
  unfold wallEulerChar
  rw [Fin.sum_univ_succ (n := N), Fin.sum_univ_succ (n := N)]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, hzero, hsucc,
    smul_add, Finset.sum_add_distrib]
  have hCterm :
      (∑ x : Fin N, (-1 : ℤ) ^ ((x : ℕ) + 1) • ReducedK0.ofModule R (C.X x)) =
        -(∑ x : Fin N, (-1 : ℤ) ^ (x : ℕ) • ReducedK0.ofModule R (C.X x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ, mul_neg_one, neg_zsmul]
  rw [hCterm]
  abel

/-- The Wall Euler characteristic vanishes when the terms below the summation bound are free. -/
theorem wallEulerChar_eq_zero_of_free_below (C : ChainComplex (ModuleCat.{u} R) ℕ) (N : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    (hfree : ∀ n < N, Module.Free R (C.X n)) : wallEulerChar C N = 0 := by
  unfold wallEulerChar
  exact Finset.sum_eq_zero fun i _ => by
    let := hfree i i.isLt
    rw [ReducedK0.ofModule_eq_zero_of_free, smul_zero]

/-- The Wall Euler characteristic of a bounded chain complex of finitely generated free
`R`-modules vanishes. -/
theorem wallEulerChar_eq_zero_of_free (C : ChainComplex (ModuleCat.{u} R) ℕ) (N : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Free R (C.X n)] :
    wallEulerChar C N = 0 :=
  wallEulerChar_eq_zero_of_free_below C N fun _ _ => inferInstance

/-- Elementary exactness of a sequence of `R`-modules: a bounded exact sequence of finitely
generated projective `R`-modules has vanishing alternating sum in `K̃₀(R)`. -/
private theorem alternating_sum_eq_zero_of_exact :
    ∀ (N : ℕ) (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
      [∀ n, Module.Finite R (M n)] [∀ n, Module.Projective R (M n)]
      (d : ∀ n, M (n + 1) →ₗ[R] M n)
      (_ : ∀ n ≥ N, Subsingleton (M n))
      (_ : ∀ n (x : M (n + 2)), d n (d (n + 1) x) = 0)
      (_ : Function.Surjective (d 0))
      (_ : ∀ n, ∀ x : M (n + 1), d n x = 0 → ∃ y : M (n + 2), d (n + 1) y = x),
      (∑ i : Fin N, (-1 : ℤ) ^ (i : ℕ) • ReducedK0.ofModule R (M i)) = 0
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp
  | 1, M, _, _, _, _, d, hbound, _, hsurj0, _ => by
    have : Subsingleton (M 1) := hbound 1 le_rfl
    have : Subsingleton (M 0) :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := hsurj0 a
        obtain ⟨y, rfl⟩ := hsurj0 b
        rw [Subsingleton.elim x y]⟩
    have h0 : ReducedK0.ofModule R (M 0) = 0 :=
      ReducedK0.ofModule_eq_zero_of_subsingleton (R := R) (M 0)
    simp [h0]
  | N + 2, M, hA, hMod, hFin, hProj, d, hbound, hcomp, hsurj0, hexact => by
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (d 0) LinearMap.id hsurj0
    have hd0σ : ∀ x, d 0 (σ x) = x := fun x ↦ LinearMap.congr_fun hσ x
    let K := LinearMap.ker (d 0)
    let e : (K × M 0) ≃ₗ[R] M 1 :=
      { toFun := fun km ↦ km.1.1 + σ km.2
        map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
        map_smul' := fun r a ↦ by
          change (r • a.1).1 + σ (r • a.2) = r • (a.1.1 + σ a.2)
          simp [map_smul, smul_add]
        invFun := fun y ↦ (⟨y - σ (d 0 y), by rw [LinearMap.mem_ker, map_sub, hd0σ, sub_self]⟩, d 0 y)
        left_inv := fun ⟨⟨k, hk⟩, m⟩ ↦ by
          rw [LinearMap.mem_ker] at hk
          apply Prod.ext
          · apply Subtype.ext
            change (k + σ m) - σ (d 0 (k + σ m)) = k
            rw [map_add, hk, zero_add (d 0 (σ m)), hd0σ, add_sub_cancel_right]
          · change d 0 (k + σ m) = m
            rw [map_add, hk, zero_add (d 0 (σ m)), hd0σ]
        right_inv := fun y ↦ sub_add_cancel _ _ }
    have : Module.Finite R K :=
      Module.Finite.of_surjective (LinearMap.fst R K (M 0) ∘ₗ e.symm.toLinearMap)
        ((LinearMap.fst_surjective (R := R)).comp e.symm.surjective)
    have : Module.Projective R K :=
      Module.Projective.of_split (e.toLinearMap ∘ₗ LinearMap.inl R K (M 0))
        (LinearMap.fst R K (M 0) ∘ₗ e.symm.toLinearMap) (LinearMap.ext fun k ↦ by simp)
    let M' : ℕ → Type u := fun k ↦ match k with
      | 0 => K
      | k + 1 => M (k + 2)
    let : ∀ k, AddCommGroup (M' k) := fun k ↦ match k with
      | 0 => inferInstanceAs (AddCommGroup K)
      | k + 1 => hA (k + 2)
    let : ∀ k, Module R (M' k) := fun k ↦ match k with
      | 0 => inferInstanceAs (Module R K)
      | k + 1 => hMod (k + 2)
    let : ∀ k, Module.Finite R (M' k) := fun k ↦ match k with
      | 0 => inferInstanceAs (Module.Finite R K)
      | k + 1 => hFin (k + 2)
    let : ∀ k, Module.Projective R (M' k) := fun k ↦ match k with
      | 0 => inferInstanceAs (Module.Projective R K)
      | k + 1 => hProj (k + 2)
    let d' : ∀ k, M' (k + 1) →ₗ[R] M' k := fun k ↦ match k with
      | 0 => (d 1).codRestrict K (fun y ↦ LinearMap.mem_ker.2 (hcomp 0 y))
      | k + 1 => d (k + 2)
    have hbound' : ∀ k ≥ N + 1, Subsingleton (M' k) := by
      intro k hk
      cases k with
      | zero => omega
      | succ k => exact hbound (k + 2) (by omega)
    have hcomp' : ∀ k (x : M' (k + 2)), d' k (d' (k + 1) x) = 0 := by
      intro k x
      cases k with
      | zero =>
        apply Subtype.ext
        exact hcomp 1 x
      | succ k => exact hcomp (k + 2) x
    have hsurj0' : Function.Surjective (d' 0) := by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hexact 0 x (LinearMap.mem_ker.1 hx)
      exact ⟨y, Subtype.ext hy⟩
    have hexact' : ∀ k, ∀ x : M' (k + 1), d' k x = 0 → ∃ y : M' (k + 2), d' (k + 1) y = x := by
      intro k x hx
      cases k with
      | zero =>
        exact hexact 1 x (congrArg Subtype.val hx)
      | succ k =>
        exact hexact (k + 2) x hx
    have ih := alternating_sum_eq_zero_of_exact (N + 1) M' d' hbound' hcomp' hsurj0' hexact'
    have hK : ReducedK0.ofModule R (M 1) = ReducedK0.ofModule R K + ReducedK0.ofModule R (M 0) :=
      (ReducedK0.ofModule_congr e.symm).trans (ReducedK0.ofModule_prod K (M 0))
    have hsum :
        (∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • ReducedK0.ofModule R (M i)) =
          -(∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) • ReducedK0.ofModule R (M' i)) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := N), Fin.sum_univ_succ (n := N)]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, one_mul,
        neg_zsmul, M', hK]
      have htail2 :
          (∑ x : Fin N, (-((-1 : ℤ) ^ (x : ℕ))) • ReducedK0.ofModule R (M (x + 2))) =
            -(∑ x : Fin N, (-1 : ℤ) ^ (x : ℕ) • ReducedK0.ofModule R (M (x + 2))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ neg_zsmul _ _
      simp only [mul_neg_one, neg_neg]
      rw [htail2]
      abel
    rw [hsum, ih, neg_zero]

/-- A bounded acyclic (exact at every degree) chain complex of finitely generated projective
`R`-modules has vanishing Wall Euler characteristic in `K̃₀(R)`. -/
theorem wallEulerChar_eq_zero_of_exact (C : ChainComplex (ModuleCat.{u} R) ℕ) (N : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    (hN : ∀ n ≥ N, Subsingleton (C.X n)) (hex : ∀ n, C.ExactAt n) :
    wallEulerChar C N = 0 := by
  refine alternating_sum_eq_zero_of_exact N (fun n ↦ C.X n) (fun n ↦ (C.d (n + 1) n).hom)
    hN ?_ ?_ ?_
  · intro n x
    have h := C.d_comp_d (n + 2) (n + 1) n
    exact congrArg (fun f : C.X (n + 2) ⟶ C.X n ↦ f x) h
  · intro y
    have h0 := (C.exactAt_iff' 1 0 0 (by simp) (by simp)).1 (hex 0)
    rw [ShortComplex.moduleCat_exact_iff] at h0
    have hy : C.d 0 0 y = 0 := by
      rw [C.shape 0 0 (by simp)]
      rfl
    exact h0 y hy
  · intro n x hx
    have hn := (C.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).1 (hex (n + 1))
    rw [ShortComplex.moduleCat_exact_iff] at hn
    exact hn x hx

/-- Extract elementwise surjectivity on homology from `QuasiIso f` for a morphism
`f : C ⟶ D` of chain complexes in `ModuleCat.{u} R`. -/
private theorem quasiIso_moduleCat_surj {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ D) [QuasiIso f] (n : ℕ) (y : D.X n)
    (hy : ∀ m, m + 1 = n → D.d n m y = 0) :
    ∃ (x : C.X n) (z : D.X (n + 1)),
      (∀ m, m + 1 = n → C.d n m x = 0) ∧ f.f n x + D.d (n + 1) n z = y := by
  let F := HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (n + 1) n (n - 1)
  let SC := C.sc' (n + 1) n (n - 1)
  let SD := D.sc' (n + 1) n (n - 1)
  let φ : SC ⟶ SD := F.map f
  have hqi : QuasiIsoAt f n := inferInstance
  have hqφ : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' f (n + 1) n (n - 1) (by simp) (by cases n <;> simp)).1 hqi
  have : IsIso (ShortComplex.homologyMap φ) := hqφ.1
  have hy_ker : y ∈ LinearMap.ker SD.g.hom := by
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
      change D.d 0 0 y = 0
      rw [D.shape 0 0 (by simp)]
      rfl
    | succ k =>
      exact hy k rfl
  let yH : SD.moduleCatLeftHomologyData.H :=
    SD.moduleCatLeftHomologyData.π ⟨y, hy_ker⟩
  let eC := SC.moduleCatHomologyIso
  let eD := SD.moduleCatHomologyIso
  let hMap : SC.moduleCatLeftHomologyData.H ⟶ SD.moduleCatLeftHomologyData.H :=
    eC.inv ≫ ShortComplex.homologyMap φ ≫ eD.hom
  have : IsIso hMap := inferInstance
  have hsurj : Function.Surjective hMap := (ModuleCat.epi_iff_surjective hMap).1 inferInstance
  obtain ⟨xH, hxH⟩ := hsurj yH
  obtain ⟨⟨x, hx_ker⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ xH
  have hfx_ker : f.f n x ∈ LinearMap.ker SD.g.hom := by
    rw [LinearMap.mem_ker]
    change (D.d n (n - 1)) (f.f n x) = 0
    have hnat : (D.d n (n - 1)) (f.f n x) = (f.f (n - 1)) ((C.d n (n - 1)) x) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g : C.X n ⟶ D.X (n - 1) ↦ g x) (f.comm n (n - 1))
    have hx0 : (C.d n (n - 1)) x = 0 := LinearMap.mem_ker.1 hx_ker
    rw [hnat, hx0, map_zero]
  have hcomm : hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
      SD.moduleCatLeftHomologyData.π ⟨f.f n x, hfx_ker⟩ := by
    have h1 : eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
        SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩) :=
      (ShortComplex.moduleCatCyclesIso_inv_π_apply SC ⟨x, hx_ker⟩).symm
    change eD.hom (ShortComplex.homologyMap φ (eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩))) = _
    rw [h1]
    have h3 : ShortComplex.homologyMap φ (SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) =
        SD.homologyπ (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (ShortComplex.homologyπ_naturality φ)
    rw [h3]
    have h4 := ShortComplex.π_moduleCatCyclesIso_hom_apply SD
      (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
    rw [h4]
    congr 1
    apply Subtype.ext
    have ha : SD.moduleCatLeftHomologyData.i
        (SD.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))) =
        φ.τ₂ (SC.iCycles (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (by simp [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i] :
            ShortComplex.cyclesMap φ ≫ SD.moduleCatCyclesIso.hom ≫ SD.moduleCatLeftHomologyData.i =
              SC.iCycles ≫ φ.τ₂)
    exact ha.trans (congrArg (f.f n) (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply SC ⟨x, hx_ker⟩))
  change hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) = yH at hxH
  rw [hcomm] at hxH
  have hdiff : (⟨y, hy_ker⟩ : LinearMap.ker SD.g.hom) - ⟨f.f n x, hfx_ker⟩ ∈
      LinearMap.range SD.moduleCatToCycles := by
    have heq : Submodule.Quotient.mk (p := LinearMap.range SD.moduleCatToCycles)
        ⟨f.f n x, hfx_ker⟩ = Submodule.Quotient.mk ⟨y, hy_ker⟩ := hxH
    exact (Submodule.Quotient.eq _).1 heq.symm
  obtain ⟨z, hz⟩ := hdiff
  refine ⟨x, z, ?_, ?_⟩
  · intro m hm
    have hmeq : m = n - 1 := by omega
    subst hmeq
    exact LinearMap.mem_ker.1 hx_ker
  · have hz' := congrArg Subtype.val hz
    change D.d (n + 1) n z = y - f.f n x at hz'
    rw [hz', add_sub_cancel]

private theorem quasiIso_moduleCat_inj {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ D) [QuasiIso f] (n : ℕ) (x : C.X n)
    (hx : ∀ m, m + 1 = n → C.d n m x = 0)
    (z : D.X (n + 1)) (hxz : f.f n x = D.d (n + 1) n z) :
    ∃ w : C.X (n + 1), C.d (n + 1) n w = x := by
  let F := HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
    (n + 1) n (n - 1)
  let SC := C.sc' (n + 1) n (n - 1)
  let SD := D.sc' (n + 1) n (n - 1)
  let φ : SC ⟶ SD := F.map f
  have hqi : QuasiIsoAt f n := inferInstance
  have hqφ : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' f (n + 1) n (n - 1) (by simp) (by cases n <;> simp)).1 hqi
  have : IsIso (ShortComplex.homologyMap φ) := hqφ.1
  have hx_ker : x ∈ LinearMap.ker SC.g.hom := by
    rw [LinearMap.mem_ker]
    cases n with
    | zero =>
      change C.d 0 0 x = 0
      rw [C.shape 0 0 (by simp)]
      rfl
    | succ k => exact hx k rfl
  let eC := SC.moduleCatHomologyIso
  let eD := SD.moduleCatHomologyIso
  let hMap : SC.moduleCatLeftHomologyData.H ⟶ SD.moduleCatLeftHomologyData.H :=
    eC.inv ≫ ShortComplex.homologyMap φ ≫ eD.hom
  have : IsIso hMap := inferInstance
  have hinj : Function.Injective hMap := (ModuleCat.mono_iff_injective hMap).1 inferInstance
  have hfx_ker : f.f n x ∈ LinearMap.ker SD.g.hom := by
    rw [LinearMap.mem_ker]
    change (D.d n (n - 1)) (f.f n x) = 0
    have hnat : (D.d n (n - 1)) (f.f n x) = (f.f (n - 1)) ((C.d n (n - 1)) x) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g : C.X n ⟶ D.X (n - 1) ↦ g x) (f.comm n (n - 1))
    have hx0 : (C.d n (n - 1)) x = 0 := LinearMap.mem_ker.1 hx_ker
    rw [hnat, hx0, map_zero]
  have hcomm : hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
      SD.moduleCatLeftHomologyData.π ⟨f.f n x, hfx_ker⟩ := by
    have h1 : eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) =
        SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩) :=
      (ShortComplex.moduleCatCyclesIso_inv_π_apply SC ⟨x, hx_ker⟩).symm
    change eD.hom (ShortComplex.homologyMap φ (eC.inv (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩))) = _
    rw [h1]
    have h3 : ShortComplex.homologyMap φ (SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) =
        SD.homologyπ (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (ShortComplex.homologyπ_naturality φ)
    rw [h3]
    have h4 := ShortComplex.π_moduleCatCyclesIso_hom_apply SD
      (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
    rw [h4]
    congr 1
    apply Subtype.ext
    have ha : SD.moduleCatLeftHomologyData.i
        (SD.moduleCatCyclesIso.hom (ShortComplex.cyclesMap φ (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))) =
        φ.τ₂ (SC.iCycles (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩)) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun g ↦ g (SC.moduleCatCyclesIso.inv ⟨x, hx_ker⟩))
          (by simp [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i] :
            ShortComplex.cyclesMap φ ≫ SD.moduleCatCyclesIso.hom ≫ SD.moduleCatLeftHomologyData.i =
              SC.iCycles ≫ φ.τ₂)
    exact ha.trans (congrArg (f.f n) (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply SC ⟨x, hx_ker⟩))
  have hzero : hMap (SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩) = 0 := by
    rw [hcomm]
    change Submodule.Quotient.mk (p := LinearMap.range SD.moduleCatToCycles) ⟨f.f n x, hfx_ker⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨z, Subtype.ext hxz.symm⟩
  have hx0 : SC.moduleCatLeftHomologyData.π ⟨x, hx_ker⟩ = 0 :=
    hinj (hzero.trans (map_zero hMap.hom).symm)
  change Submodule.Quotient.mk (p := LinearMap.range SC.moduleCatToCycles) ⟨x, hx_ker⟩ = 0 at hx0
  rw [Submodule.Quotient.mk_eq_zero] at hx0
  obtain ⟨w, hw⟩ := hx0
  exact ⟨w, congrArg Subtype.val hw⟩

/-- **Quasi-isomorphism invariance of Wall's Euler characteristic**: if `f : C ⟶ D` is a
quasi-isomorphism between two bounded chain complexes of finitely generated projective
`R`-modules, then `wallEulerChar C N = wallEulerChar D N` in `K̃₀(R)`. -/
theorem wallEulerChar_eq_of_quasiIso {C D : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ D) [QuasiIso f] (N : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]
    (hC : ∀ n ≥ N, Subsingleton (C.X n)) (hD : ∀ n ≥ N, Subsingleton (D.X n)) :
    wallEulerChar C N = wallEulerChar D N := by
  let M : ℕ → Type u := fun n ↦ match n with
    | 0 => D.X 0
    | n + 1 => C.X n × D.X (n + 1)
  let : ∀ n, AddCommGroup (M n) := fun n ↦ match n with
    | 0 => inferInstanceAs (AddCommGroup (D.X 0))
    | n + 1 => inferInstanceAs (AddCommGroup (C.X n × D.X (n + 1)))
  let : ∀ n, Module R (M n) := fun n ↦ match n with
    | 0 => inferInstanceAs (Module R (D.X 0))
    | n + 1 => inferInstanceAs (Module R (C.X n × D.X (n + 1)))
  let : ∀ n, Module.Finite R (M n) := fun n ↦ match n with
    | 0 => inferInstanceAs (Module.Finite R (D.X 0))
    | n + 1 => inferInstanceAs (Module.Finite R (C.X n × D.X (n + 1)))
  let : ∀ n, Module.Projective R (M n) := fun n ↦ match n with
    | 0 => inferInstanceAs (Module.Projective R (D.X 0))
    | n + 1 => inferInstanceAs (Module.Projective R (C.X n × D.X (n + 1)))
  let d : ∀ n, M (n + 1) →ₗ[R] M n := fun n ↦ match n with
    | 0 =>
      { toFun := fun cd ↦ f.f 0 cd.1 + D.d 1 0 cd.2
        map_add' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
          change f.f 0 (a₁ + b₁) + D.d 1 0 (a₂ + b₂) = _
          simp only [map_add]; abel
        map_smul' := fun r ⟨a₁, a₂⟩ ↦ by
          change f.f 0 (r • a₁) + D.d 1 0 (r • a₂) = r • (f.f 0 a₁ + D.d 1 0 a₂)
          simp only [map_smul, smul_add] }
    | n + 1 =>
      { toFun := fun cd ↦ (-C.d (n + 1) n cd.1, f.f (n + 1) cd.1 + D.d (n + 2) (n + 1) cd.2)
        map_add' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
          apply Prod.ext
          · change -C.d (n + 1) n (a₁ + b₁) = -C.d (n + 1) n a₁ + -C.d (n + 1) n b₁
            rw [map_add, neg_add]
          · change f.f (n + 1) (a₁ + b₁) + D.d (n + 2) (n + 1) (a₂ + b₂) =
              (f.f (n + 1) a₁ + D.d (n + 2) (n + 1) a₂) +
              (f.f (n + 1) b₁ + D.d (n + 2) (n + 1) b₂)
            simp only [map_add]; abel
        map_smul' := fun r ⟨a₁, a₂⟩ ↦ by
          apply Prod.ext
          · change -C.d (n + 1) n (r • a₁) = r • (-C.d (n + 1) n a₁)
            rw [map_smul, smul_neg]
          · change f.f (n + 1) (r • a₁) + D.d (n + 2) (n + 1) (r • a₂) =
              r • (f.f (n + 1) a₁ + D.d (n + 2) (n + 1) a₂)
            simp only [map_smul, smul_add] }
  have hbound : ∀ n ≥ N + 1, Subsingleton (M n) := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      have := hC k (by omega)
      have := hD (k + 1) (by omega)
      infer_instance
  have hcomp : ∀ n (x : M (n + 2)), d n (d (n + 1) x) = 0 := by
    intro n ⟨c, b⟩
    cases n with
    | zero =>
      change f.f 0 (-C.d 1 0 c) + D.d 1 0 (f.f 1 c + D.d 2 1 b) = 0
      have hcomm : D.d 1 0 (f.f 1 c) = f.f 0 (C.d 1 0 c) := by
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
          congrArg (fun g : C.X 1 ⟶ D.X 0 ↦ g c) (f.comm 1 0)
      have hdd : D.d 1 0 (D.d 2 1 b) = 0 := by
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] using
          congrArg (fun g : D.X 2 ⟶ D.X 0 ↦ g b) (D.d_comp_d 2 1 0)
      rw [map_neg, map_add, hdd, add_zero, hcomm, neg_add_cancel]
    | succ n =>
      apply Prod.ext
      · change -C.d (n + 1) n (-C.d (n + 2) (n + 1) c) = 0
        have hdd : C.d (n + 1) n (C.d (n + 2) (n + 1) c) = 0 := by
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] using
            congrArg (fun g : C.X (n + 2) ⟶ C.X n ↦ g c) (C.d_comp_d (n + 2) (n + 1) n)
        rw [map_neg, neg_neg, hdd]
      · change f.f (n + 1) (-C.d (n + 2) (n + 1) c) +
            D.d (n + 2) (n + 1) (f.f (n + 2) c + D.d (n + 3) (n + 2) b) = 0
        have hcomm : D.d (n + 2) (n + 1) (f.f (n + 2) c) = f.f (n + 1) (C.d (n + 2) (n + 1) c) := by
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
            congrArg (fun g : C.X (n + 2) ⟶ D.X (n + 1) ↦ g c) (f.comm (n + 2) (n + 1))
        have hdd : D.d (n + 2) (n + 1) (D.d (n + 3) (n + 2) b) = 0 := by
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
            LinearMap.zero_apply] using
            congrArg (fun g : D.X (n + 3) ⟶ D.X (n + 1) ↦ g b)
              (D.d_comp_d (n + 3) (n + 2) (n + 1))
        rw [map_neg, map_add, hdd, add_zero, hcomm, neg_add_cancel]
  have hsurj0 : Function.Surjective (d 0) := by
    intro y
    obtain ⟨x, z, _, hxz⟩ := quasiIso_moduleCat_surj f 0 y (fun _ hm ↦ by omega)
    exact ⟨(x, z), hxz⟩
  have hexact : ∀ n, ∀ x : M (n + 1), d n x = 0 → ∃ y : M (n + 2), d (n + 1) y = x := by
    intro n ⟨c, b⟩ hcb
    cases n with
    | zero =>
      change f.f 0 c + D.d 1 0 b = 0 at hcb
      have hfb : f.f 0 c = D.d 1 0 (-b) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left hcb
      obtain ⟨w, hw⟩ := quasiIso_moduleCat_inj f 0 c (fun _ hm ↦ by omega) (-b) hfb
      have hcycle : ∀ m, m + 1 = 1 → D.d 1 m (b - f.f 1 (-w)) = 0 := by
        intro m hm
        obtain rfl : m = 0 := by omega
        have hcomm : D.d 1 0 (f.f 1 w) = f.f 0 (C.d 1 0 w) := by
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
            congrArg (fun g : C.X 1 ⟶ D.X 0 ↦ g w) (f.comm 1 0)
        rw [map_sub, map_neg, map_neg, sub_neg_eq_add, hcomm, hw, add_comm]
        exact hcb
      obtain ⟨c₁, d₂, hc₁, hcd⟩ := quasiIso_moduleCat_surj f 1 (b - f.f 1 (-w)) hcycle
      refine ⟨(-w + c₁, d₂), Prod.ext ?_ ?_⟩
      · change -C.d 1 0 (-w + c₁) = c
        rw [map_add, map_neg, hc₁ 0 rfl, add_zero, neg_neg, hw]
      · change f.f 1 (-w + c₁) + D.d 2 1 d₂ = b
        rw [map_add, add_assoc, hcd, add_sub_cancel]
    | succ n =>
      have hc0 : -C.d (n + 1) n c = 0 := congrArg Prod.fst hcb
      have hc : C.d (n + 1) n c = 0 := neg_eq_zero.1 hc0
      have hb0 : f.f (n + 1) c + D.d (n + 2) (n + 1) b = 0 := congrArg Prod.snd hcb
      have hfb : f.f (n + 1) c = D.d (n + 2) (n + 1) (-b) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_left hb0
      obtain ⟨w, hw⟩ := quasiIso_moduleCat_inj f (n + 1) c
        (fun m hm ↦ by cases Nat.add_right_cancel hm; exact hc) (-b) hfb
      have hcycle : ∀ m, m + 1 = n + 2 → D.d (n + 2) m (b - f.f (n + 2) (-w)) = 0 := by
        intro m hm
        cases Nat.add_right_cancel hm
        have hcomm : D.d (n + 2) (n + 1) (f.f (n + 2) w) = f.f (n + 1) (C.d (n + 2) (n + 1) w) := by
          simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
            congrArg (fun g : C.X (n + 2) ⟶ D.X (n + 1) ↦ g w) (f.comm (n + 2) (n + 1))
        rw [map_sub, map_neg, map_neg, sub_neg_eq_add, hcomm, hw, add_comm (D.d (n + 2) (n + 1) b)]
        exact hb0
      obtain ⟨c₁, d₂, hc₁, hcd⟩ := quasiIso_moduleCat_surj f (n + 2) (b - f.f (n + 2) (-w)) hcycle
      refine ⟨(-w + c₁, d₂), Prod.ext ?_ ?_⟩
      · change -C.d (n + 2) (n + 1) (-w + c₁) = c
        rw [map_add, map_neg, hc₁ (n + 1) rfl, add_zero, neg_neg, hw]
      · change f.f (n + 2) (-w + c₁) + D.d (n + 3) (n + 2) d₂ = b
        rw [map_add, add_assoc, hcd, add_sub_cancel]
  have hcone := alternating_sum_eq_zero_of_exact (N + 1) M d hbound hcomp hsurj0 hexact
  have hsplit :
      (∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) • ReducedK0.ofModule R (M i)) =
        wallEulerChar D (N + 1) - wallEulerChar C N := by
    apply alternatingSum_eq_wallEulerChar_sub C D N (fun n ↦ ReducedK0.ofModule R (M n)) rfl
    intro n
    exact ReducedK0.ofModule_prod (C.X n) (D.X (n + 1))
  rw [hsplit, ← wallEulerChar_eq_of_ge D (Nat.le_succ N) hD, sub_eq_zero] at hcone
  exact hcone.symm

end WallEulerChar

end HigherToposTheory
