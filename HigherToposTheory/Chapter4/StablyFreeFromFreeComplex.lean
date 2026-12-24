module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Stable freeness from a bounded finite free complex equivalent to a degree-zero module

Algebraic converse input for HTT Example 4.4.5.1 (April 9, 2017, printed p. 303,
[PDF p. 321](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321)).

Given an arbitrary ring `R` and a bounded `ℤ`-graded chain complex `C` of finitely generated
free `R`-modules that is chain-homotopy equivalent to an `R`-module `P` concentrated in degree `0`,
this module constructs an actual `R`-linear equivalence `E ≃ₗ[R] P × O` between the folded even
and odd degree products, explicit finite ranks `a, b : ℕ` with `(P × (Fin a → R)) ≃ₗ[R] (Fin b → R)`,
and `Module.IsStablyFree R P`.

The parity contraction replaces a raw contracting homotopy `h` by `d + h ∘ d ∘ h`, avoiding any
square-zero assumption on the homotopy, and modifies the retraction cone homotopy on the odd
summand to `T - i ∘ p ∘ T`, avoiding any assumption that `p ∘ T = 0`. Both the raw `ℤ`-graded
linear-map interface (including coordinate finite free complexes `Fin (r k) → R`) and the bundled
Mathlib `ChainComplex (ModuleCat R) ℤ` / `HomotopyEquiv` interface are provided.

This module isolates the algebraic converse of HTT Example 4.4.5.1; forward disk stabilization,
quasi-isomorphisms, simplicial enrichment, and Book ledger promotion remain separate.
-/

@[expose] public section

open CategoryTheory Limits

namespace HigherToposTheory

namespace ParityContraction

universe u v w z

section TwoPeriodic

variable {R : Type u} [Ring R]
variable {E : Type v} {O : Type w} [AddCommGroup E] [Module R E] [AddCommGroup O] [Module R O]
variable (D : E →ₗ[R] O) (J : O →ₗ[R] E) (S : E →ₗ[R] O) (T : O →ₗ[R] E)

/-- The non-normalized parity flip `D + S ∘ J ∘ S : E →ₗ[R] O`. -/
def flip : E →ₗ[R] O :=
  D + S.comp (J.comp S)

/-- `flip J D T` is a left inverse to `flip D J S` for any two-periodic contracting homotopy,
without assuming `S ∘ T = 0` or `T ∘ S = 0`. -/
theorem unflip (jd : ∀ x, J (D x) = 0) (dj : ∀ y, D (J y) = 0)
    (a : ∀ x, J (S x) + T (D x) = x) (b : ∀ y, D (T y) + S (J y) = y)
    (x : E) : flip J D T (flip D J S x) = x := by
  have jj (y : O) : J (S (J y)) = J y := by
    simpa only [dj, map_zero, add_zero] using a (J y)
  have dd (v : E) : D (T (D v)) = D v := by
    simpa only [jd, map_zero, add_zero] using b (D v)
  have cross (y : O) : D (T (S (J y))) = 0 := by
    have h := b (S (J y))
    rw [jj] at h
    exact add_right_cancel (b := S (J y)) (c := 0) (by simpa using h)
  simpa only [flip, LinearMap.add_apply, LinearMap.comp_apply, map_add, jd, jj, dd, cross,
    map_zero, zero_add, add_zero, add_comm] using a x

/-- A two-periodic contractible complex yields an explicit `R`-linear equivalence `E ≃ₗ[R] O`
without assuming the contracting homotopy is square-zero. -/
def contractibleEquiv (jd : ∀ x, J (D x) = 0) (dj : ∀ y, D (J y) = 0)
    (a : ∀ x, J (S x) + T (D x) = x) (b : ∀ y, D (T y) + S (J y) = y) : E ≃ₗ[R] O :=
  LinearEquiv.ofLinearMap (flip D J S) (flip J D T)
    (LinearMap.ext (unflip J D T S dj jd b a))
    (LinearMap.ext (unflip D J S T jd dj a b))

variable {P : Type z} [AddCommGroup P] [Module R P]
variable (i : P →ₗ[R] E) (p : E →ₗ[R] P)

/-- Even-to-odd differential of the retraction cone `E ⇄ O × P`. -/
def coneD : E →ₗ[R] O × P :=
  D.prod p

/-- Odd-to-even differential of the retraction cone `E ⇄ O × P`. -/
def coneJ : (O × P) →ₗ[R] E :=
  J.comp (LinearMap.fst R O P)

/-- Even-to-odd homotopy of the retraction cone `E ⇄ O × P`. -/
def coneS : E →ₗ[R] O × P :=
  S.prod 0

/-- Odd-to-even homotopy of the retraction cone `E ⇄ O × P`, corrected by `- i ∘ p ∘ T` on the
`O`-summand so that `p ∘ T = 0` need not be assumed. -/
def coneT : (O × P) →ₗ[R] E :=
  (T - i.comp (p.comp T)).coprod i

/-- A two-periodic retraction onto `P` yields an explicit `R`-linear equivalence `E ≃ₗ[R] P × O`
without assuming `p ∘ T = 0` or a square-zero homotopy. -/
def retractEquiv (jd : ∀ x, J (D x) = 0) (dj : ∀ y, D (J y) = 0)
    (di : ∀ z, D (i z) = 0) (pj : ∀ y, p (J y) = 0) (pi : ∀ z, p (i z) = z)
    (a : ∀ x, J (S x) + T (D x) + i (p x) = x)
    (b : ∀ y, D (T y) + S (J y) = y) : E ≃ₗ[R] (P × O) := by
  refine (show E ≃ₗ[R] (O × P) from ?_).trans (LinearEquiv.prodComm R O P)
  apply contractibleEquiv (coneD D p) (coneJ (P := P) J) (coneS (P := P) S) (coneT T i p)
  · exact jd
  · rintro ⟨y, z⟩
    exact Prod.ext (dj y) (pj y)
  · intro x
    have td : p (T (D x)) = 0 := by
      have h := congrArg p (a x)
      simp only [map_add, pj, zero_add, pi] at h
      exact add_right_cancel (b := p x) (c := 0) (by simpa using h)
    change J (S x) + (T (D x) - i (p (T (D x))) + i (p x)) = x
    simpa only [td, map_zero, sub_zero, ← add_assoc] using a x
  · rintro ⟨y, z⟩
    apply Prod.ext
    · change D (T y - i (p (T y)) + i z) + S (J y) = y
      simpa only [map_add, map_sub, di, add_zero, sub_zero] using b y
    · change p (T y - i (p (T y)) + i z) + 0 = z
      simp only [map_add, map_sub, pi, sub_self, zero_add, add_zero]

end TwoPeriodic

section Fold

variable {R : Type u} [Ring R]
variable {P : Type z} [AddCommGroup P] [Module R P]
variable (A : ℤ → Type v) (B : ℤ → Type w)
  [∀ k, AddCommGroup (A k)] [∀ k, Module R (A k)]
  [∀ k, AddCommGroup (B k)] [∀ k, Module R (B k)]

/-- Assemble a `ℤ`-indexed family of `R`-linear maps into a single linear map into the product. -/
def blockMap {F : Type*} [AddCommGroup F] [Module R F] (f : ∀ k, F →ₗ[R] A k) :
    F →ₗ[R] (∀ k, A k) where
  toFun x k := f k x
  map_add' _ _ := funext fun k ↦ map_add (f k) _ _
  map_smul' _ _ := funext fun k ↦ map_smul (f k) _ _

/-- Coordinate projection from a `ℤ`-indexed product of `R`-modules. -/
def atDeg (k : ℤ) : (∀ j, A j) →ₗ[R] A k where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Fold a `ℤ`-indexed even/odd pair of families with degree-zero retraction and contracting
homotopy into a single `R`-linear equivalence `(∀ k, A k) ≃ₗ[R] P × (∀ k, B k)`. -/
def gradedFoldEquiv
    (d : ∀ k j, A k →ₗ[R] B j) (j : ∀ k, B k →ₗ[R] A k)
    (s : ∀ k, A k →ₗ[R] B k) (t : ∀ m k, B m →ₗ[R] A k)
    (inc : ∀ k, P →ₗ[R] A k) (pr : ∀ k, A k →ₗ[R] P)
    (jd : ∀ k x, j k (d (k + 1) k x) = 0)
    (dj : ∀ k x, d (k + 1) k (j (k + 1) x) = 0)
    (di : ∀ k z, d (k + 1) k (inc (k + 1) z) = 0)
    (pj : ∀ y, pr 0 (j 0 y) = 0)
    (pi : ∀ z, pr 0 (inc 0 z) = z)
    (off : ∀ k, k ≠ 0 → ∀ z, inc k z = 0)
    (a : ∀ k x, j k (s k x) + t (k - 1) k (d k (k - 1) x) + inc k (pr k x) = x)
    (b : ∀ k y, d (k + 1) k (t k (k + 1) y) + s k (j k y) = y) :
    (∀ k, A k) ≃ₗ[R] (P × (∀ k, B k)) := by
  let D := blockMap B (fun k ↦ (d (k + 1) k).comp (atDeg A (k + 1)))
  let J := blockMap A (fun k ↦ (j k).comp (atDeg B k))
  let S := blockMap B (fun k ↦ (s k).comp (atDeg A k))
  let T := blockMap A (fun k ↦ (t (k - 1) k).comp (atDeg B (k - 1)))
  let I := blockMap A inc
  let Q := (pr 0).comp (atDeg A 0)
  apply retractEquiv D J S T I Q
  · exact fun x ↦ funext fun k ↦ jd k _
  · exact fun x ↦ funext fun k ↦ dj k _
  · exact fun z ↦ funext fun k ↦ di k z
  · exact fun x ↦ pj _
  · exact pi
  · intro x
    funext k
    change j k (s k (x k)) + t (k - 1) k (d (k - 1 + 1) (k - 1) (x (k - 1 + 1))) +
      inc k (pr 0 (x 0)) = x k
    suffices allj : ∀ l, l = k →
        j k (s k (x k)) + t (k - 1) k (d l (k - 1) (x l)) + inc k (pr 0 (x 0)) = x k from
      allj _ (by omega)
    rintro l rfl
    by_cases h : l = 0
    · subst l
      exact a 0 (x 0)
    · simpa only [off l h] using a l (x l)
  · intro y
    funext k
    change d (k + 1) k (t (k + 1 - 1) (k + 1) (y (k + 1 - 1))) + s k (j k (y k)) = y k
    suffices allj : ∀ l, l = k →
        d (k + 1) k (t l (k + 1) (y l)) + s k (j k (y k)) = y k from
      allj _ (by omega)
    rintro l rfl
    exact b l (y l)

end Fold

section GradedModules

variable {R : Type u} [Ring R]
variable {P : Type z} [AddCommGroup P] [Module R P]
variable (M : ℤ → Type v) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]

/-- Fold any `ℤ`-graded family of `R`-modules equipped with chain differentials, a degree-zero
retraction onto `P`, and a contracting homotopy (not assumed square-zero) into an explicit
`R`-linear equivalence between the even-degree product and `P ×` the odd-degree product. -/
def evenOddFoldEquiv
    (d h : ∀ i j, M i →ₗ[R] M j)
    (inc : ∀ k, P →ₗ[R] M k) (pr : ∀ k, M k →ₗ[R] P)
    (dd : ∀ i j k x, d j k (d i j x) = 0)
    (di : ∀ j k, j = k + 1 → ∀ z, d j k (inc j z) = 0)
    (pj : ∀ y, pr 0 (d 1 0 y) = 0)
    (pi : ∀ z, pr 0 (inc 0 z) = z)
    (off : ∀ k, k ≠ 0 → ∀ z, inc k z = 0)
    (idem : ∀ k l m, l = k + 1 → k = m + 1 → ∀ x,
      d l k (h k l x) + h m k (d k m x) + inc k (pr k x) = x) :
    (∀ k, M (2 * k)) ≃ₗ[R] (P × (∀ k, M (2 * k + 1))) := by
  apply gradedFoldEquiv (fun k ↦ M (2 * k)) (fun k ↦ M (2 * k + 1))
    (fun k j ↦ d (2 * k) (2 * j + 1)) (fun k ↦ d (2 * k + 1) (2 * k))
    (fun k ↦ h (2 * k) (2 * k + 1)) (fun m k ↦ h (2 * m + 1) (2 * k))
    (fun k ↦ inc (2 * k)) (fun k ↦ pr (2 * k))
  · exact fun k x ↦ dd _ _ _ x
  · exact fun k x ↦ dd _ _ _ x
  · exact fun k z ↦ di _ _ (by omega) z
  · exact pj
  · exact pi
  · exact fun k hk z ↦ off _ (by omega) z
  · exact fun k ↦ idem _ _ _ (by omega) (by omega)
  · intro k y
    simpa only [off (2 * k + 1) (by omega), add_zero] using
      idem (2 * k + 1) (2 * (k + 1)) (2 * k) (by omega) (by omega) y

end GradedModules

section CoordinateFiniteFree

variable {R : Type u} [Ring R]
variable {P : Type z} [AddCommGroup P] [Module R P]

/-- Reindex a `ℤ`-indexed product of coordinate free modules `Fin (n i) → R` as functions on the
dependent sum of all basis coordinates. -/
def sigmaCoordEquiv (n : ℤ → ℕ) :
    (∀ i, Fin (n i) → R) ≃ₗ[R] ((Σ i, Fin (n i)) → R) where
  toFun f s := f s.1 s.2
  invFun f i r := f ⟨i, r⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If the rank function `n : ℤ → ℕ` vanishes outside a finite set `K : Finset ℤ`, then the
tagged set of all basis coordinates `Σ i, Fin (n i)` is finite. -/
theorem finiteCoords (n : ℤ → ℕ) (K : Finset ℤ) (h : ∀ i, i ∉ K → n i = 0) :
    Finite (Σ i, Fin (n i)) := by
  have mem (s : Σ i, Fin (n i)) : s.1 ∈ K := by
    by_contra hs
    have hlt := s.2.isLt
    have hn := h s.1 hs
    omega
  let f (s : Σ i, Fin (n i)) : (Σ k : ↥K, Fin (n (k : ℤ))) := ⟨⟨s.1, mem s⟩, s.2⟩
  let g (s : Σ k : ↥K, Fin (n (k : ℤ))) : (Σ i, Fin (n i)) := ⟨s.1.1, s.2⟩
  have inv : Function.LeftInverse g f := fun _ ↦ rfl
  exact Finite.of_injective f inv.injective

/-- Restricting a finitely supported coordinate family along any injective index map preserves
finiteness of the tagged coordinate set. -/
theorem finiteRestriction (r : ℤ → ℕ) (f : ℤ → ℤ) (hf : Function.Injective f)
    [Finite (Σ i, Fin (r i))] : Finite (Σ i, Fin (r (f i))) :=
  Finite.of_injective (Sigma.map (β₂ := fun i ↦ Fin (r i)) f fun _ a ↦ a)
    (hf.sigma_map fun _ ↦ Function.injective_id)

/-- Enumerate a finite tagged coordinate product `∀ i, Fin (n i) → R` as `Fin a → R`. -/
noncomputable def numberedFreeEquiv (n : ℤ → ℕ) [Finite (Σ i, Fin (n i))] :
    Σ a : ℕ, (∀ i, Fin (n i) → R) ≃ₗ[R] (Fin a → R) := by
  classical
  let I := Σ i, Fin (n i)
  letI : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let tr : (I → R) ≃ₗ[R] (Fin (Fintype.card I) → R) :=
    { toFun := fun f i ↦ f (e.symm i)
      invFun := fun f i ↦ f (e i)
      left_inv := fun f ↦ funext fun i ↦ congrArg f (e.symm_apply_apply i)
      right_inv := fun f ↦ funext fun i ↦ congrArg f (e.apply_symm_apply i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨_, (sigmaCoordEquiv n).trans tr⟩

/-- Convert an even/odd equivalence between finite coordinate products into an explicit finite
stable free presentation `(P × (Fin a → R)) ≃ₗ[R] (Fin b → R)`. -/
noncomputable def freePresentationOfEvenOddEquiv (m n : ℤ → ℕ)
    [Finite (Σ i, Fin (m i))] [Finite (Σ i, Fin (n i))]
    (e : (∀ i, Fin (m i) → R) ≃ₗ[R] (P × (∀ i, Fin (n i) → R))) :
    Σ a b : ℕ, (P × (Fin a → R)) ≃ₗ[R] (Fin b → R) :=
  ⟨(numberedFreeEquiv (R := R) n).1, (numberedFreeEquiv (R := R) m).1,
    ((LinearEquiv.refl R P).prodCongr (numberedFreeEquiv (R := R) n).2.symm).trans
      (e.symm.trans (numberedFreeEquiv (R := R) m).2)⟩

/-- Coordinate-level converse for HTT Example 4.4.5.1: given a bounded `ℤ`-graded complex of
coordinate finite free `R`-modules `Fin (r k) → R` with a degree-zero retraction onto `P` and a
contracting homotopy (not assumed square-zero), construct explicit `a, b : ℕ` and an actual
`R`-linear equivalence `(P × (Fin a → R)) ≃ₗ[R] (Fin b → R)`. -/
noncomputable def boundedCoordinatePresentation
    (r : ℤ → ℕ) (K : Finset ℤ) (hK : ∀ i, i ∉ K → r i = 0)
    (d h : ∀ i j, (Fin (r i) → R) →ₗ[R] (Fin (r j) → R))
    (inc : ∀ k, P →ₗ[R] (Fin (r k) → R)) (pr : ∀ k, (Fin (r k) → R) →ₗ[R] P)
    (dd : ∀ i j k x, d j k (d i j x) = 0)
    (di : ∀ j k, j = k + 1 → ∀ z, d j k (inc j z) = 0)
    (pj : ∀ y, pr 0 (d 1 0 y) = 0)
    (pi : ∀ z, pr 0 (inc 0 z) = z)
    (off : ∀ k, k ≠ 0 → ∀ z, inc k z = 0)
    (idem : ∀ k l m, l = k + 1 → k = m + 1 → ∀ x,
      d l k (h k l x) + h m k (d k m x) + inc k (pr k x) = x) :
    Σ a b : ℕ, (P × (Fin a → R)) ≃ₗ[R] (Fin b → R) := by
  haveI := finiteCoords r K hK
  haveI := finiteRestriction r (fun i ↦ 2 * i) (fun {i j} hij ↦ by dsimp at hij; omega)
  haveI := finiteRestriction r (fun i ↦ 2 * i + 1) (fun {i j} hij ↦ by dsimp at hij; omega)
  exact freePresentationOfEvenOddEquiv _ _
    (evenOddFoldEquiv (fun k ↦ Fin (r k) → R) d h inc pr dd di pj pi off idem)

/-- Any explicit finite stable free presentation `(P × (Fin a → R)) ≃ₗ[R] (Fin b → R)` implies
Mathlib's `Module.IsStablyFree R P`. -/
theorem isStablyFree_of_finPresentation {a b : ℕ}
    (e : (P × (Fin a → R)) ≃ₗ[R] (Fin b → R)) : Module.IsStablyFree R P := by
  have : Module.Free R (P × (Fin a → R)) := Module.Free.of_equiv e.symm
  exact Module.IsStablyFree.of_free_prod R P (Fin a → R)

/-- Coordinate-level converse yielding `Module.IsStablyFree R P`. -/
theorem isStablyFree_of_boundedCoordinate
    (r : ℤ → ℕ) (K : Finset ℤ) (hK : ∀ i, i ∉ K → r i = 0)
    (d h : ∀ i j, (Fin (r i) → R) →ₗ[R] (Fin (r j) → R))
    (inc : ∀ k, P →ₗ[R] (Fin (r k) → R)) (pr : ∀ k, (Fin (r k) → R) →ₗ[R] P)
    (dd : ∀ i j k x, d j k (d i j x) = 0)
    (di : ∀ j k, j = k + 1 → ∀ z, d j k (inc j z) = 0)
    (pj : ∀ y, pr 0 (d 1 0 y) = 0)
    (pi : ∀ z, pr 0 (inc 0 z) = z)
    (off : ∀ k, k ≠ 0 → ∀ z, inc k z = 0)
    (idem : ∀ k l m, l = k + 1 → k = m + 1 → ∀ x,
      d l k (h k l x) + h m k (d k m x) + inc k (pr k x) = x) :
    Module.IsStablyFree R P := by
  obtain ⟨_, _, e⟩ :=
    boundedCoordinatePresentation r K hK d h inc pr dd di pj pi off idem
  exact isStablyFree_of_finPresentation e

end CoordinateFiniteFree

end ParityContraction

section BundledChainComplex

universe u v

variable {R : Type u} [Ring R]

/-- Restrict a `ℤ`-indexed product of `R`-modules supported on `K : Finset ℤ` to the finite
product over `K`. -/
def boundedPiRestrictEquiv (M : ℤ → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (K : Finset ℤ) (hK : ∀ i, i ∉ K → Subsingleton (M i)) :
    (∀ i : ℤ, M i) ≃ₗ[R] (∀ i : ↥K, M i.1) where
  toFun f i := f i.1
  invFun g i := if hi : i ∈ K then g ⟨i, hi⟩ else 0
  left_inv f := funext fun i ↦ by
    by_cases hi : i ∈ K
    · simp [hi]
    · have := hK i hi
      simp [hi, Subsingleton.elim 0 (f i)]
  right_inv g := funext fun ⟨i, hi⟩ ↦ by simp [hi]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A finitely supported `ℤ`-indexed product of free `R`-modules is free. -/
theorem moduleFree_boundedPi (M : ℤ → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (K : Finset ℤ) (hK : ∀ i, i ∉ K → Subsingleton (M i))
    [∀ i, Module.Free R (M i)] :
    Module.Free R (∀ i : ℤ, M i) :=
  Module.Free.of_equiv (boundedPiRestrictEquiv M K hK).symm

/-- A finitely supported `ℤ`-indexed product of finitely generated `R`-modules is finitely
generated. -/
theorem moduleFinite_boundedPi (M : ℤ → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (K : Finset ℤ) (hK : ∀ i, i ∉ K → Subsingleton (M i))
    [∀ i, Module.Finite R (M i)] :
    Module.Finite R (∀ i : ℤ, M i) :=
  Module.Finite.equiv (boundedPiRestrictEquiv M K hK).symm

/-- Any finitely generated free `R`-module admits an explicit coordinate isomorphism `Fin n → R`,
for an arbitrary ring `R` (without assuming `Nontrivial R` or `CommRing R`). -/
noncomputable def finiteFreeEquivFin (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    Σ n : ℕ, M ≃ₗ[R] (Fin n → R) := by
  let b := Module.Free.chooseBasis R M
  let ι := Module.Free.ChooseBasisIndex R M
  letI : Fintype ι := Module.Free.ChooseBasisIndex.fintype R M
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let tr : (ι → R) ≃ₗ[R] (Fin (Fintype.card ι) → R) :=
    { toFun := fun f i ↦ f (e.symm i)
      invFun := fun f i ↦ f (e i)
      left_inv := fun f ↦ funext fun i ↦ congrArg f (e.symm_apply_apply i)
      right_inv := fun f ↦ funext fun i ↦ congrArg f (e.apply_symm_apply i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨Fintype.card ι, b.equivFun.trans tr⟩

/-- For any `ℤ`-indexed chain complex `C` of `R`-modules and any chain homotopy equivalence
`e : HomotopyEquiv C ((single (ModuleCat R) (down ℤ) 0).obj P)`, the even-degree product is
explicitly `R`-linearly equivalent to `P ×` the odd-degree product.

No boundedness, freeness, or square-zero homotopy hypothesis is needed for this parity folding;
the strict retraction `pr₀ ∘ inc₀ = id_P` is derived automatically from `e.homotopyInvHomId`
because the single-degree complex has zero differentials. -/
noncomputable def chainComplexEvenOddEquiv
    {P : Type v} [AddCommGroup P] [Module R P]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (e : HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R P))) :
    (∀ k : ℤ, C.X (2 * k)) ≃ₗ[R] (P × (∀ k : ℤ, C.X (2 * k + 1))) := by
  let P₀ := (HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj
    (ModuleCat.of R P)
  let iso0 : P₀.X 0 ≅ ModuleCat.of R P :=
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (ModuleCat.of R P)
  let h : Homotopy (𝟙 C) (e.hom ≫ e.inv) := e.homotopyHomInvId.symm
  let inc : ∀ k : ℤ, P →ₗ[R] C.X k := fun k ↦
    if hk : k = 0 then
      (iso0.inv ≫ e.inv.f 0 ≫ (C.XIsoOfEq hk).inv).hom
    else 0
  let pr : ∀ k : ℤ, C.X k →ₗ[R] P := fun k ↦
    if hk : k = 0 then
      ((C.XIsoOfEq hk).hom ≫ e.hom.f 0 ≫ iso0.hom).hom
    else 0
  refine ParityContraction.evenOddFoldEquiv (fun k ↦ (C.X k : Type v))
    (fun i j ↦ (C.d i j).hom) (fun i j ↦ (h.hom i j).hom) inc pr ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j k x
    change (C.d i j ≫ C.d j k).hom x = 0
    rw [C.d_comp_d]
    rfl
  · intro j k hjk z
    by_cases hj : j = 0
    · subst hj
      have hk : k = -1 := by omega
      subst hk
      have hcomm : e.inv.f 0 ≫ C.d 0 (-1) = 0 := by
        rw [e.inv.comm 0 (-1)]
        simp
      simp only [inc, dite_true, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, Category.comp_id]
      change ((iso0.inv ≫ e.inv.f 0) ≫ C.d 0 (-1)).hom z = 0
      rw [Category.assoc, hcomm, comp_zero]
      rfl
    · simp [inc, hj]
  · intro y
    have hcomm : C.d 1 0 ≫ e.hom.f 0 = 0 := by
      have hc := e.hom.comm 1 0
      simpa [P₀] using hc.symm
    simp only [pr, dite_true, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
    change (C.d 1 0 ≫ (e.hom.f 0 ≫ iso0.hom)).hom y = 0
    rw [reassoc_of% hcomm, zero_comp]
    rfl
  · intro z
    have h0 : (e.inv ≫ e.hom).f 0 = 𝟙 (P₀.X 0) := by
      have hc := e.homotopyInvHomId.comm 0
      have hdN : dNext 0 e.homotopyInvHomId.hom = 0 := by
        change P₀.d 0 ((ComplexShape.down ℤ).next 0) ≫ _ = 0
        simp [P₀]
      have hpD : prevD 0 e.homotopyInvHomId.hom = 0 := by
        change _ ≫ P₀.d ((ComplexShape.down ℤ).prev 0) 0 = 0
        simp [P₀]
      simpa [hdN, hpD] using hc
    have hret : (iso0.inv ≫ e.inv.f 0 ≫ (C.XIsoOfEq rfl).inv) ≫
        ((C.XIsoOfEq rfl).hom ≫ e.hom.f 0 ≫ iso0.hom) = 𝟙 (ModuleCat.of R P) := by
      calc
        iso0.inv ≫ e.inv.f 0 ≫ (C.XIsoOfEq rfl).inv ≫ (C.XIsoOfEq rfl).hom ≫
            e.hom.f 0 ≫ iso0.hom
            = iso0.inv ≫ (e.inv.f 0 ≫ e.hom.f 0) ≫ iso0.hom := by simp
        _ = iso0.inv ≫ (e.inv ≫ e.hom).f 0 ≫ iso0.hom := rfl
        _ = iso0.inv ≫ 𝟙 (P₀.X 0) ≫ iso0.hom := by rw [h0]
        _ = 𝟙 (ModuleCat.of R P) := by simp
    have hz := congrArg (fun f : ModuleCat.of R P ⟶ ModuleCat.of R P ↦ f.hom z) hret
    simpa [inc, pr] using hz
  · intro k hk z
    simp [inc, hk]
  · intro k l m hlk hkm x
    have hcomm := h.comm k
    have hdN : dNext k h.hom = C.d k m ≫ h.hom m k :=
      dNext_eq h.hom (show (ComplexShape.down ℤ).Rel k m from hkm.symm)
    have hpD : prevD k h.hom = h.hom k l ≫ C.d l k :=
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel l k from hlk.symm)
    rw [hdN, hpD] at hcomm
    have hx := congrArg (fun f : C.X k ⟶ C.X k ↦ f.hom x) hcomm
    have hx' : (C.d l k).hom ((h.hom k l).hom x) + (h.hom m k).hom ((C.d k m).hom x) +
        (e.inv.f k).hom ((e.hom.f k).hom x) = x := by
      have hsum : x = (h.hom m k).hom ((C.d k m).hom x) + (C.d l k).hom ((h.hom k l).hom x) +
          (e.inv.f k).hom ((e.hom.f k).hom x) := by
        simpa using hx
      rw [add_comm ((h.hom m k).hom ((C.d k m).hom x))] at hsum
      exact hsum.symm
    by_cases hk : k = 0
    · subst hk
      have hcomp : ((C.XIsoOfEq rfl).hom ≫ e.hom.f 0 ≫ iso0.hom) ≫
          (iso0.inv ≫ e.inv.f 0 ≫ (C.XIsoOfEq rfl).inv) = e.hom.f 0 ≫ e.inv.f 0 := by
        simp
      have hval := congrArg (fun f : C.X 0 ⟶ C.X 0 ↦ f.hom x) hcomp
      simpa [inc, pr, hval] using hx'
    · have hzero : IsZero (P₀.X k) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of R P) k hk
      have hek : e.hom.f k = 0 := hzero.eq_of_tgt _ _
      simpa [inc, pr, hk, hek] using hx'

/-- Bundled converse for HTT Example 4.4.5.1 (Finset / `Subsingleton` support): if a bounded
`ℤ`-indexed chain complex `C` of finitely generated free `R`-modules is chain-homotopy equivalent
to `P` concentrated in degree `0`, then `P` admits an explicit finite stable free presentation
`(P × (Fin a → R)) ≃ₗ[R] (Fin b → R)`. -/
noncomputable def stableFreePresentation_of_homotopyEquiv_single
    {P : Type v} [AddCommGroup P] [Module R P]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Module.Free R (C.X i)] [∀ i, Module.Finite R (C.X i)]
    (K : Finset ℤ) (hK : ∀ i, i ∉ K → Subsingleton (C.X i))
    (e : HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R P))) :
    Σ a b : ℕ, (P × (Fin a → R)) ≃ₗ[R] (Fin b → R) := by
  classical
  let Ke : Finset ℤ := K.preimage (fun k ↦ 2 * k) (fun _ _ _ _ h ↦ by dsimp at h; omega)
  let Ko : Finset ℤ := K.preimage (fun k ↦ 2 * k + 1) (fun _ _ _ _ h ↦ by dsimp at h; omega)
  have hKe : ∀ k, k ∉ Ke → Subsingleton (C.X (2 * k)) := fun k hk ↦
    hK (2 * k) fun hmem ↦ hk (Finset.mem_preimage.mpr hmem)
  have hKo : ∀ k, k ∉ Ko → Subsingleton (C.X (2 * k + 1)) := fun k hk ↦
    hK (2 * k + 1) fun hmem ↦ hk (Finset.mem_preimage.mpr hmem)
  haveI : Module.Free R (∀ k : ℤ, C.X (2 * k)) :=
    moduleFree_boundedPi (fun k ↦ (C.X (2 * k) : Type v)) Ke hKe
  haveI : Module.Finite R (∀ k : ℤ, C.X (2 * k)) :=
    moduleFinite_boundedPi (fun k ↦ (C.X (2 * k) : Type v)) Ke hKe
  haveI : Module.Free R (∀ k : ℤ, C.X (2 * k + 1)) :=
    moduleFree_boundedPi (fun k ↦ (C.X (2 * k + 1) : Type v)) Ko hKo
  haveI : Module.Finite R (∀ k : ℤ, C.X (2 * k + 1)) :=
    moduleFinite_boundedPi (fun k ↦ (C.X (2 * k + 1) : Type v)) Ko hKo
  obtain ⟨b, eb⟩ := finiteFreeEquivFin (R := R) (∀ k : ℤ, C.X (2 * k))
  obtain ⟨a, ea⟩ := finiteFreeEquivFin (R := R) (∀ k : ℤ, C.X (2 * k + 1))
  let fold := chainComplexEvenOddEquiv C e
  exact ⟨a, b, ((LinearEquiv.refl R P).prodCongr ea.symm).trans (fold.symm.trans eb)⟩

/-- Convert `Limits.IsZero` in `ModuleCat R` to `Subsingleton`. -/
theorem subsingleton_of_isZero_moduleCat {M : ModuleCat.{v} R} (h : IsZero M) :
    Subsingleton M := by
  refine ⟨fun x y ↦ ?_⟩
  have hid : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
  have hx : x = 0 := by
    have := congrArg (fun f : M ⟶ M ↦ f.hom x) hid
    simpa using this
  have hy : y = 0 := by
    have := congrArg (fun f : M ⟶ M ↦ f.hom y) hid
    simpa using this
  exact hx.trans hy.symm

/-- Bundled converse for HTT Example 4.4.5.1 (interval `[lo, hi]` / `IsZero` bounds): if a bounded
`ℤ`-indexed chain complex `C` of finitely generated free `R`-modules vanishes outside `[lo, hi]`
and is chain-homotopy equivalent to `P` concentrated in degree `0`, then `P` admits an explicit
finite stable free presentation `(P × (Fin a → R)) ≃ₗ[R] (Fin b → R)`. -/
noncomputable def stableFreePresentation_of_homotopyEquiv_single_of_bounds
    {P : Type v} [AddCommGroup P] [Module R P]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Module.Free R (C.X i)] [∀ i, Module.Finite R (C.X i)]
    (lo hi : ℤ) (hbound : ∀ i, i < lo ∨ hi < i → IsZero (C.X i))
    (e : HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R P))) :
    Σ a b : ℕ, (P × (Fin a → R)) ≃ₗ[R] (Fin b → R) :=
  stableFreePresentation_of_homotopyEquiv_single C (Finset.Icc lo hi)
    (fun i hiMem ↦ subsingleton_of_isZero_moduleCat <| hbound i <| by
      rw [Finset.mem_Icc] at hiMem
      omega)
    e

/-- Bundled converse for HTT Example 4.4.5.1 yielding Mathlib's `Module.IsStablyFree R P` from a
finitely supported chain complex of finite free `R`-modules homotopy equivalent to `P` in degree
zero. -/
theorem isStablyFree_of_homotopyEquiv_single
    {P : Type v} [AddCommGroup P] [Module R P]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Module.Free R (C.X i)] [∀ i, Module.Finite R (C.X i)]
    (hK : ∃ K : Finset ℤ, ∀ i, i ∉ K → Subsingleton (C.X i))
    (e : HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R P))) :
    Module.IsStablyFree R P := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨_, _, eqv⟩ := stableFreePresentation_of_homotopyEquiv_single C K hK e
  exact ParityContraction.isStablyFree_of_finPresentation eqv

/-- Interval-bounded variant yielding `Module.IsStablyFree R P`. -/
theorem isStablyFree_of_homotopyEquiv_single_of_bounds
    {P : Type v} [AddCommGroup P] [Module R P]
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Module.Free R (C.X i)] [∀ i, Module.Finite R (C.X i)]
    (hbound : ∃ lo hi : ℤ, ∀ i, i < lo ∨ hi < i → IsZero (C.X i))
    (e : HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R P))) :
    Module.IsStablyFree R P := by
  obtain ⟨lo, hi, hbound⟩ := hbound
  obtain ⟨_, _, eqv⟩ :=
    stableFreePresentation_of_homotopyEquiv_single_of_bounds C lo hi hbound e
  exact ParityContraction.isStablyFree_of_finPresentation eqv

/-- Obstruction corollary for HTT Example 4.4.5.1: if `P` is not stably free over `R`, then no
bounded chain complex of finitely generated free `R`-modules can be chain-homotopy equivalent to
`P` concentrated in degree `0`. -/
theorem isEmpty_homotopyEquiv_single_of_not_isStablyFree
    {P : Type v} [AddCommGroup P] [Module R P]
    (hP : ¬ Module.IsStablyFree R P)
    (C : ChainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, Module.Free R (C.X i)] [∀ i, Module.Finite R (C.X i)]
    (hK : ∃ K : Finset ℤ, ∀ i, i ∉ K → Subsingleton (C.X i)) :
    IsEmpty (HomotopyEquiv C
      ((HomologicalComplex.single (ModuleCat.{v} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R P))) :=
  ⟨fun e ↦ hP (isStablyFree_of_homotopyEquiv_single C hK e)⟩

end BundledChainComplex

end HigherToposTheory
