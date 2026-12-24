module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Splitting homotopy idempotents on complexes with split differentials

This module develops a positive-case algebraic prerequisite for
[HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321)
(April 9, 2017, printed p. 303), together with a sharp converse obstruction for
zero-differential models.

## Main results

1. **Split-differential core over an arbitrary ring `R`**: given a `ℤ`-indexed
   family of `R`-modules `C`, differentials `d i : C (i + 1) →ₗ[R] C i` with
   `d i ∘ d (i + 1) = 0`, and degreewise linear inner inverses
   `s i : C i →ₗ[R] C (i + 1)` with `d i ∘ s i ∘ d i = d i` (no mutual
   compatibility or `s² = 0` assumed):
   * `harmonic d s i` is a strict projection with `d ∘ harmonic = 0`,
     `harmonic ∘ d = 0`, and `1 - harmonic = d h + h d` via `contraction d s`.
   * For any chain endomorphism `f` whose square is chain-homotopic to `f` via
     `k`, `strictify d s f i = harmonic ∘ f ∘ harmonic` is an actual strict
     chain idempotent (`strictify_idem`, `d_strictify`, `strictify_d`) that is
     chain-homotopic to `f` (`strictify_homotopic`).
   * The zero-differential image complex `image d s f i := (strictify d s f i).range`
     admits chain maps `inc` and `ret` (`d_inc`, `ret_d`) satisfying
     `ret ∘ inc = id` strictly (`ret_inc`) and `inc ∘ ret = strictify ~ f`
     (`inc_ret`), while preserving vanishing (`image_subsingleton`), finite
     coordinate presentations (`image_finite_coords`), and finite generation
     (`image_moduleFinite`).
2. **Inner-inverse construction and division-ring / field specialization**:
   `innerInverse_from_range` constructs `s` from a projection onto the range and
   a linear section of the range restriction. Over any division ring (in
   particular any field), `exists_innerInverse_of_divisionRing` constructs such
   inner inverses automatically via subspace complements and projectivity.
3. **Bundled `ChainComplex` and `HomotopyCategory` interface**: for
   `C : ChainComplex (ModuleCat.{v} R) ℤ` with split differentials `s`, and
   automatically for any `C : ChainComplex (ModuleCat.{v} K) ℤ` over a division
   ring (or field) `K`, any homotopy idempotent `f : C ⟶ C` admits a strict
   chain idempotent `strictifyHom`, a zero-differential `imageComplex` with
   strict `imageInc ≫ imageRet = 𝟙` and `Homotopy f (imageRet ≫ imageInc)`,
   hence a splitting in `HomotopyCategory (ModuleCat.{v} K) (ComplexShape.down ℤ)`
   preserving boundedness (`Subsingleton`, `Limits.IsZero`), finite
   dimensionality (`Module.Finite`), and freeness (`Module.Free`).
4. **Sharp zero-differential obstruction**: `zeroDifferential_homotopy_necessary`
   and `zeroDifferential_id_obstruction` prove that if a chain map `f` factors
   up to additive chain homotopy through any zero-differential complex, then
   `d₀ ∘ f = d₀ ∘ h₀ ∘ d₀`; in particular `f = id` forces an inner inverse for
   every differential. Combined with `no_addMonoidHom_innerInverse_twice`, the
   two-term complex `ℤ —2→ ℤ` admits no zero-differential homotopy retract
   (`no_zeroDifferential_homotopyRetract_twice`).

## Scope

This module does not claim general-ring nonsplit differentials, simplicial
enrichment `N(C•(R))`, or full coverage of HTT Example 4.4.5.1.
-/

@[expose] public section

namespace HigherToposTheory.SplitHomotopyIdempotents

/-! ### Part 1: Split-differential core over arbitrary rings -/

section Core

universe u v

variable {R : Type u} [Ring R] {C : ℤ → Type v}
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
variable (d : ∀ i, C (i + 1) →ₗ[R] C i) (s : ∀ i, C i →ₗ[R] C (i + 1))
variable (dd : ∀ i x, d i (d (i + 1) x) = 0)
  (dsd : ∀ i x, d i (s i (d i x)) = d i x)

/-- First projection step removing the component mapped into `im(d i)`. -/
def cut (i : ℤ) : C (i + 1) →ₗ[R] C (i + 1) :=
  LinearMap.id - (s i).comp (d i)

/-- Degreewise harmonic projection `P = (1 - d s)(1 - s d)` on `C (i + 1)`. -/
def harmonic (i : ℤ) : C (i + 1) →ₗ[R] C (i + 1) :=
  (LinearMap.id - (d (i + 1)).comp (s (i + 1))).comp (cut d s i)

/-- Chain homotopy `h = s (1 - s d)` between `id` and `harmonic`. -/
def contraction (i : ℤ) : C (i + 1) →ₗ[R] C (i + 1 + 1) :=
  (s (i + 1)).comp (cut d s i)

theorem cut_apply (i : ℤ) (x : C (i + 1)) : cut d s i x = x - s i (d i x) := rfl

theorem harmonic_apply (i : ℤ) (x : C (i + 1)) :
    harmonic d s i x = cut d s i x - d (i + 1) (s (i + 1) (cut d s i x)) := rfl

theorem contraction_apply (i : ℤ) (x : C (i + 1)) :
    contraction d s i x = s (i + 1) (cut d s i x) := rfl

include dd dsd in
theorem d_harmonic (i : ℤ) (x : C (i + 1)) : d i (harmonic d s i x) = 0 := by
  simp only [harmonic_apply, map_sub, dd, cut_apply, dsd, sub_self]

include dd dsd in
theorem harmonic_d (i : ℤ) (x : C (i + 1 + 1)) : harmonic d s i (d (i + 1) x) = 0 := by
  simp only [harmonic_apply, cut_apply, dd, map_zero, sub_zero, dsd, sub_self]

include dd dsd in
theorem harmonic_harmonic (i : ℤ) (x : C (i + 1)) :
    harmonic d s i (harmonic d s i x) = harmonic d s i x := by
  rw [harmonic_apply, cut_apply, d_harmonic d s dd dsd, map_zero, sub_zero]
  nth_rw 2 [harmonic_apply]
  rw [map_sub, map_sub, dsd, sub_self, sub_zero]

include dd in
theorem id_homotopy (i : ℤ) (x : C (i + 1 + 1)) :
    x - harmonic d s (i + 1) x =
      d (i + 1 + 1) (contraction d s (i + 1) x) + contraction d s i (d (i + 1) x) := by
  simp only [harmonic_apply, contraction, LinearMap.comp_apply, cut_apply, dd, map_zero, sub_zero]
  abel

variable (f : ∀ i, C i →ₗ[R] C i)
variable (fc : ∀ i x, f i (d i x) = d i (f (i + 1) x))

/-- Strictified endomorphism `E = P ∘ f ∘ P` on `C (i + 1)`. -/
def strictify (i : ℤ) : C (i + 1) →ₗ[R] C (i + 1) :=
  (harmonic d s i).comp ((f (i + 1)).comp (harmonic d s i))

include dd dsd in
theorem d_strictify (i : ℤ) (x : C (i + 1)) : d i (strictify d s f i x) = 0 :=
  d_harmonic d s dd dsd i _

include dd dsd in
theorem strictify_d (i : ℤ) (x : C (i + 1 + 1)) : strictify d s f i (d (i + 1) x) = 0 := by
  simp only [strictify, LinearMap.comp_apply, harmonic_d d s dd dsd, map_zero]

include dd dsd in
/-- `strictify d s f` commutes with the differential on `i ↦ C (i + 1)`. -/
theorem strictify_comm_d (i : ℤ) (x : C (i + 1 + 1)) :
    strictify d s f i (d (i + 1) x) = d (i + 1) (strictify d s f (i + 1) x) := by
  rw [strictify_d d s dd dsd f, d_strictify d s dd dsd f]

include dd dsd fc in
theorem project_chain_project_of_cycle (i : ℤ) (z : C (i + 1)) (hz : d i z = 0) :
    harmonic d s i (f (i + 1) (harmonic d s i z)) = harmonic d s i (f (i + 1) z) := by
  conv_lhs => arg 2; arg 2; rw [harmonic_apply, cut_apply, hz, map_zero, sub_zero]
  rw [map_sub, map_sub, fc, harmonic_d d s dd dsd, sub_zero]

include dd dsd fc in
/-- If `f² - f = d k + k d`, then `strictify d s f` is strictly idempotent. -/
theorem strictify_idem (k : ∀ i, C i →ₗ[R] C (i + 1))
    (hk : ∀ i x, f (i + 1) (f (i + 1) x) - f (i + 1) x = d (i + 1) (k (i + 1) x) + k i (d i x))
    (i : ℤ) (x : C (i + 1)) :
    strictify d s f i (strictify d s f i x) = strictify d s f i x := by
  change harmonic d s i (f (i + 1) (harmonic d s i (harmonic d s i
    (f (i + 1) (harmonic d s i x))))) = harmonic d s i (f (i + 1) (harmonic d s i x))
  rw [harmonic_harmonic d s dd dsd]
  have hz : d i (f (i + 1) (harmonic d s i x)) = 0 := by
    rw [← fc, d_harmonic d s dd dsd, map_zero]
  rw [project_chain_project_of_cycle d s dd dsd f fc _ _ hz]
  have h := congrArg (fun t ↦ harmonic d s i t) (hk i (harmonic d s i x))
  simpa only [map_sub, map_add, harmonic_d d s dd dsd, d_harmonic d s dd dsd,
    map_zero, add_zero, sub_eq_zero] using h

/-- Explicit chain homotopy `H = h f + P f h` between `f` and `strictify d s f`. -/
def changeHomotopy (i : ℤ) : C (i + 1) →ₗ[R] C (i + 1 + 1) :=
  (contraction d s i).comp (f (i + 1)) +
    (harmonic d s (i + 1)).comp ((f (i + 1 + 1)).comp (contraction d s i))

include dd dsd fc in
theorem strictify_homotopic (i : ℤ) (x : C (i + 1 + 1)) :
    f (i + 1 + 1) x - strictify d s f (i + 1) x =
      d (i + 1 + 1) (changeHomotopy d s f (i + 1) x) + changeHomotopy d s f i (d (i + 1) x) := by
  have ha := id_homotopy d s dd i (f (i + 1 + 1) x)
  rw [← fc] at ha
  have hb := congrArg (fun t ↦ harmonic d s (i + 1) (f (i + 1 + 1) t)) (id_homotopy d s dd i x)
  simp only [map_sub, map_add, fc, harmonic_d d s dd dsd, zero_add] at hb
  simp only [strictify, changeHomotopy, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, d_harmonic d s dd dsd, add_zero]
  rw [← sub_add_sub_cancel (f (i + 1 + 1) x) (harmonic d s (i + 1) (f (i + 1 + 1) x))
    (harmonic d s (i + 1) (f (i + 1 + 1) (harmonic d s (i + 1) x))), ha, hb]
  abel

/-- Zero-differential image model in shifted degree `i` (sitting inside `C (i + 1)`). -/
abbrev image (i : ℤ) := LinearMap.range (strictify d s f i)

/-- Canonical inclusion of the zero-differential image model into `C (i + 1)`. -/
def inc (i : ℤ) : image d s f i →ₗ[R] C (i + 1) := (image d s f i).subtype

/-- Canonical retraction from `C (i + 1)` onto the zero-differential image model. -/
def ret (i : ℤ) : C (i + 1) →ₗ[R] image d s f i := (strictify d s f i).rangeRestrict

include dd dsd in
theorem d_inc (i : ℤ) (x : image d s f i) : d i (inc d s f i x) = 0 := by
  obtain ⟨a, ha⟩ := LinearMap.mem_range.1 x.property
  change d i x.val = 0
  rw [← ha]
  exact d_harmonic d s dd dsd _ _

include dd dsd in
theorem ret_d (i : ℤ) (x : C (i + 1 + 1)) : ret d s f i (d (i + 1) x) = 0 := by
  apply Subtype.ext
  change harmonic d s i (f (i + 1) (harmonic d s i (d (i + 1) x))) = 0
  rw [harmonic_d d s dd dsd, map_zero, map_zero]

theorem inc_ret (i : ℤ) (x : C (i + 1)) : inc d s f i (ret d s f i x) = strictify d s f i x := rfl

include dd dsd fc in
theorem ret_inc (k : ∀ i, C i →ₗ[R] C (i + 1))
    (hk : ∀ i x, f (i + 1) (f (i + 1) x) - f (i + 1) x = d (i + 1) (k (i + 1) x) + k i (d i x))
    (i : ℤ) (x : image d s f i) : ret d s f i (inc d s f i x) = x := by
  apply Subtype.ext
  obtain ⟨a, ha⟩ := LinearMap.mem_range.1 x.property
  change strictify d s f i x.val = x.val
  rw [← ha, strictify_idem d s dd dsd f fc k hk]

theorem image_subsingleton (i : ℤ) [Subsingleton (C (i + 1))] :
    Subsingleton (image d s f i) := Subtype.coe_injective.subsingleton

/-- The same finite list of generators, projected to the image, suffices. -/
theorem image_finite_coords (i : ℤ) {n : ℕ} (q : (Fin n → R) →ₗ[R] C (i + 1))
    (hq : Function.Surjective q) :
    Function.Surjective ((ret d s f i).comp q) := by
  intro y
  obtain ⟨a, ha⟩ := LinearMap.mem_range.1 y.property
  obtain ⟨w, rfl⟩ := hq a
  exact ⟨w, Subtype.ext ha⟩

/-- Finite generation passes from `C (i + 1)` to `image d s f i`. -/
theorem image_moduleFinite (i : ℤ) [Module.Finite R (C (i + 1))] :
    Module.Finite R (image d s f i) :=
  Module.Finite.of_surjective (ret d s f i) (strictify d s f i).surjective_rangeRestrict

end Core

/-! ### Part 2: Inner-inverse constructors and division-ring / field specialization -/

section InnerInverse

/-- Construct an inner inverse `u (s (u x)) = u x` by splitting the range restriction
and the range inclusion separately. -/
theorem innerInverse_from_range {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    (u : M →ₗ[R] N) (p : N →ₗ[R] LinearMap.range u) (t : LinearMap.range u →ₗ[R] M)
    (hp : ∀ y : LinearMap.range u, p y.val = y)
    (ht : ∀ y : LinearMap.range u, u (t y) = y.val) :
    ∀ x, u ((t.comp p) (u x)) = u x := by
  intro x
  change u (t (p (u.rangeRestrict x).val)) = u x
  rw [hp, ht]
  rfl

/-- Over any division ring (in particular any field), every linear map admits a linear
inner inverse `u ∘ s ∘ u = u`, constructed via subspace complements and projectivity. -/
theorem exists_innerInverse_of_divisionRing {K M N : Type*} [DivisionRing K]
    [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    (u : M →ₗ[K] N) : ∃ s : N →ₗ[K] M, ∀ x, u (s (u x)) = u x := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range u)
  let p : N →ₗ[K] LinearMap.range u := Submodule.projectionOnto (LinearMap.range u) W hW
  have hp : ∀ y : LinearMap.range u, p y.val = y := fun y =>
    Submodule.projectionOnto_apply_left hW y
  have : Module.Free K (LinearMap.range u) := Module.Free.of_divisionRing K (LinearMap.range u)
  have : Module.Projective K (LinearMap.range u) := Module.Projective.of_free
  obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective u.rangeRestrict
    (LinearMap.range_eq_top.2 u.surjective_rangeRestrict)
  have ht' : ∀ y : LinearMap.range u, u (t y) = y.val := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun ht y)
  exact ⟨t.comp p, innerInverse_from_range u p t hp ht'⟩

/-- A chosen linear inner inverse for any linear map over a division ring (or field). -/
noncomputable def divisionRingInnerInverse {K M N : Type*} [DivisionRing K]
    [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    (u : M →ₗ[K] N) : N →ₗ[K] M :=
  (exists_innerInverse_of_divisionRing u).choose

theorem divisionRingInnerInverse_spec {K M N : Type*} [DivisionRing K]
    [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    (u : M →ₗ[K] N) (x : M) : u (divisionRingInnerInverse u (u x)) = u x :=
  (exists_innerInverse_of_divisionRing u).choose_spec x

end InnerInverse

/-! ### Part 3: Bundled `ChainComplex` and `HomotopyCategory` splitting -/

section Bundled

open CategoryTheory Limits HomologicalComplex

universe u v

variable {R : Type u} [Ring R]

/-- Underlying degreewise differentials `C.X (i + 1) →ₗ[R] C.X i` of a bundled `ℤ`-chain complex. -/
def rawD (C : ChainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) : C.X (i + 1) →ₗ[R] C.X i :=
  (C.d (i + 1) i).hom

/-- Underlying degreewise inner inverses `C.X i →ₗ[R] C.X (i + 1)`. -/
def rawS {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (i : ℤ) : C.X i →ₗ[R] C.X (i + 1) :=
  (s i).hom

/-- Underlying degreewise linear endomorphisms of a chain map `f : C ⟶ C`. -/
def rawF {C : ChainComplex (ModuleCat.{v} R) ℤ} (f : C ⟶ C) (i : ℤ) : C.X i →ₗ[R] C.X i :=
  (f.f i).hom

theorem rawD_comp_rawD (C : ChainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (x : C.X (i + 1 + 1)) :
    rawD C i (rawD C (i + 1) x) = 0 := by
  have h := congrArg (fun g : C.X (i + 1 + 1) ⟶ C.X i => g.hom x)
    (C.d_comp_d (i + 1 + 1) (i + 1) i)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
    LinearMap.zero_apply] at h
  exact h

theorem rawDSD {C : ChainComplex (ModuleCat.{v} R) ℤ}
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1))
    (dsd : ∀ i : ℤ, C.d (i + 1) i ≫ s i ≫ C.d (i + 1) i = C.d (i + 1) i)
    (i : ℤ) (x : C.X (i + 1)) :
    rawD C i (rawS s i (rawD C i x)) = rawD C i x := by
  have h := congrArg (fun g : C.X (i + 1) ⟶ C.X i => g.hom x) (dsd i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

theorem rawFC {C : ChainComplex (ModuleCat.{v} R) ℤ} (f : C ⟶ C)
    (i : ℤ) (x : C.X (i + 1)) :
    rawF f i (rawD C i x) = rawD C i (rawF f (i + 1) x) := by
  have h := congrArg (fun g : C.X (i + 1) ⟶ C.X i => g.hom x) (f.comm (i + 1) i)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

theorem rawHK {C : ChainComplex (ModuleCat.{v} R) ℤ} {f : C ⟶ C}
    (k : Homotopy (f ≫ f) f) (i : ℤ) (x : C.X (i + 1)) :
    rawF f (i + 1) (rawF f (i + 1) x) - rawF f (i + 1) x =
      rawD C (i + 1) ((k.hom (i + 1) (i + 1 + 1)).hom x) +
        (k.hom i (i + 1)).hom (rawD C i x) := by
  have hcomm := k.comm (i + 1)
  have hdnext : dNext (i + 1) k.hom = C.d (i + 1) i ≫ k.hom i (i + 1) :=
    dNext_eq k.hom (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl)
  have hprev : prevD (i + 1) k.hom = k.hom (i + 1) (i + 1 + 1) ≫ C.d (i + 1 + 1) (i + 1) :=
    prevD_eq k.hom (show (ComplexShape.down ℤ).Rel (i + 1 + 1) (i + 1) from rfl)
  rw [hdnext, hprev] at hcomm
  have hx := congrArg (fun g : C.X (i + 1) ⟶ C.X (i + 1) => g.hom x) hcomm
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, ModuleCat.hom_add,
    LinearMap.comp_apply, LinearMap.add_apply] at hx
  change (f.f (i + 1)).hom ((f.f (i + 1)).hom x) - (f.f (i + 1)).hom x =
    (C.d (i + 1 + 1) (i + 1)).hom ((k.hom (i + 1) (i + 1 + 1)).hom x) +
      (k.hom i (i + 1)).hom ((C.d (i + 1) i).hom x)
  rw [hx]
  abel

/-- Degree-transport isomorphism `C.X (i - 1 + 1) ≅ C.X i`. -/
def shiftIso (C : ChainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    C.X (i - 1 + 1) ≅ C.X i :=
  eqToIso (congrArg C.X (sub_add_cancel i 1))

/-- Degree-`i` component of the strictified endomorphism on `C`. -/
def strictifyAt (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (f : C ⟶ C) (i : ℤ) : C.X i ⟶ C.X i :=
  (shiftIso C i).inv ≫
    ModuleCat.ofHom (strictify (rawD C) (rawS s) (rawF f) (i - 1)) ≫
    (shiftIso C i).hom

private theorem strictifyAt_aux (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (f : C ⟶ C)
    {m j : ℤ} (hm : m = j) (h1 : m + 1 = j + 1) :
    (eqToIso (congrArg C.X h1)).inv ≫
      ModuleCat.ofHom (strictify (rawD C) (rawS s) (rawF f) m) ≫
      (eqToIso (congrArg C.X h1)).hom =
    ModuleCat.ofHom (strictify (rawD C) (rawS s) (rawF f) j) := by
  subst hm
  simp

private theorem strictifyAt_add_one (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (f : C ⟶ C) (j : ℤ) :
    strictifyAt C s f (j + 1) =
      ModuleCat.ofHom (strictify (rawD C) (rawS s) (rawF f) j) :=
  strictifyAt_aux C s f (add_sub_cancel_right j 1) (sub_add_cancel (j + 1) 1)

/-- Degree-`i` component of the homotopy between `f` and `strictifyHom`. -/
def changeHomotopyAt (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (f : C ⟶ C) (i : ℤ) : C.X i ⟶ C.X (i + 1) :=
  (shiftIso C i).inv ≫
    ModuleCat.ofHom (changeHomotopy (rawD C) (rawS s) (rawF f) (i - 1)) ≫
    eqToHom (congrArg C.X (by omega : i - 1 + 1 + 1 = i + 1))

private theorem changeHomotopyAt_aux (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (f : C ⟶ C)
    {m j : ℤ} (hm : m = j) (h1 : m + 1 = j + 1) (h2 : m + 1 + 1 = j + 1 + 1) :
    (eqToIso (congrArg C.X h1)).inv ≫
      ModuleCat.ofHom (changeHomotopy (rawD C) (rawS s) (rawF f) m) ≫
      eqToHom (congrArg C.X h2) =
    ModuleCat.ofHom (changeHomotopy (rawD C) (rawS s) (rawF f) j) := by
  subst hm
  simp

private theorem changeHomotopyAt_add_one (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (f : C ⟶ C) (j : ℤ) :
    changeHomotopyAt C s f (j + 1) =
      ModuleCat.ofHom (changeHomotopy (rawD C) (rawS s) (rawF f) j) :=
  changeHomotopyAt_aux C s f (add_sub_cancel_right j 1) (sub_add_cancel (j + 1) 1)
    (by omega)

private theorem d_changeHomotopyAt_aux (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1)) (f : C ⟶ C)
    {m j : ℤ} (hm : m = j + 1) (h1 : m + 1 = j + 1 + 1) :
    C.d (j + 1 + 1) m ≫ changeHomotopyAt C s f m ≫ eqToHom (congrArg C.X h1) =
      C.d (j + 1 + 1) (j + 1) ≫ changeHomotopyAt C s f (j + 1) := by
  subst hm
  simp

variable (C : ChainComplex (ModuleCat.{v} R) ℤ)
variable (s : ∀ i : ℤ, C.X i ⟶ C.X (i + 1))
variable (dsd : ∀ i : ℤ, C.d (i + 1) i ≫ s i ≫ C.d (i + 1) i = C.d (i + 1) i)
variable (f : C ⟶ C)

/-- The strictified chain endomorphism `E : C ⟶ C` constructed from split differentials `s`. -/
def strictifyHom : C ⟶ C where
  f i := strictifyAt C s f i
  comm' i j h := by
    change j + 1 = i at h
    subst h
    rw [strictifyAt_add_one, ← sub_add_cancel j 1, strictifyAt_add_one]
    ext x
    change rawD C (j - 1 + 1) (strictify (rawD C) (rawS s) (rawF f) (j - 1 + 1) x) =
      strictify (rawD C) (rawS s) (rawF f) (j - 1) (rawD C (j - 1 + 1) x)
    rw [d_strictify (rawD C) (rawS s) (rawD_comp_rawD C) (rawDSD s dsd) (rawF f),
      strictify_d (rawD C) (rawS s) (rawD_comp_rawD C) (rawDSD s dsd) (rawF f)]

theorem strictifyHom_comp_d (i j : ℤ) :
    (strictifyHom C s dsd f).f i ≫ C.d i j = 0 := by
  by_cases h : (ComplexShape.down ℤ).Rel i j
  · change j + 1 = i at h
    subst h
    change strictifyAt C s f (j + 1) ≫ C.d (j + 1) j = 0
    rw [strictifyAt_add_one]
    ext x
    exact d_strictify (rawD C) (rawS s) (rawD_comp_rawD C) (rawDSD s dsd) (rawF f) j x
  · rw [C.shape i j h, comp_zero]

theorem d_comp_strictifyHom (i j : ℤ) :
    C.d i j ≫ (strictifyHom C s dsd f).f j = 0 := by
  rw [← (strictifyHom C s dsd f).comm i j, strictifyHom_comp_d C s dsd f i j]

/-- If `f ≫ f` is chain-homotopic to `f`, then `strictifyHom` is strictly idempotent. -/
theorem strictifyHom_idem (k : Homotopy (f ≫ f) f) :
    strictifyHom C s dsd f ≫ strictifyHom C s dsd f = strictifyHom C s dsd f := by
  ext i x
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  change (strictifyAt C s f (j + 1) ≫ strictifyAt C s f (j + 1)).hom x =
    (strictifyAt C s f (j + 1)).hom x
  rw [strictifyAt_add_one]
  exact strictify_idem (rawD C) (rawS s) (rawD_comp_rawD C) (rawDSD s dsd)
    (rawF f) (rawFC f) (fun n => (k.hom n (n + 1)).hom) (rawHK k) j x

/-- Explicit chain homotopy from `f` to `strictifyHom C s dsd f`. -/
noncomputable def strictifyHomotopy : Homotopy f (strictifyHom C s dsd f) where
  hom i j :=
    if h : (ComplexShape.down ℤ).Rel j i then
      changeHomotopyAt C s f i ≫ eqToHom (congrArg C.X h)
    else 0
  zero i j h := dite_eq_right h
  comm i := by
    have hdnext : dNext i (fun a b =>
        if h : (ComplexShape.down ℤ).Rel b a then
          changeHomotopyAt C s f a ≫ eqToHom (congrArg C.X h)
        else 0) =
        C.d i (i - 1) ≫ changeHomotopyAt C s f (i - 1) ≫
          eqToHom (congrArg C.X (show i - 1 + 1 = i from sub_add_cancel i 1)) := by
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i - 1) from sub_add_cancel i 1)]
      simp [ComplexShape.down_Rel]
    have hprev : prevD i (fun a b =>
        if h : (ComplexShape.down ℤ).Rel b a then
          changeHomotopyAt C s f a ≫ eqToHom (congrArg C.X h)
        else 0) =
        changeHomotopyAt C s f i ≫ C.d (i + 1) i := by
      rw [prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl)]
      simp [ComplexShape.down_Rel]
    rw [hdnext, hprev]
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 + 1 := ⟨i - 2, by omega⟩
    rw [d_changeHomotopyAt_aux C s f (by omega) (sub_add_cancel (j + 1 + 1) 1)]
    change f.f (j + 1 + 1) =
      C.d (j + 1 + 1) (j + 1) ≫ changeHomotopyAt C s f (j + 1) +
      changeHomotopyAt C s f (j + 1 + 1) ≫ C.d (j + 1 + 1 + 1) (j + 1 + 1) +
      strictifyAt C s f (j + 1 + 1)
    rw [changeHomotopyAt_add_one, changeHomotopyAt_add_one, strictifyAt_add_one]
    ext x
    have hs := strictify_homotopic (rawD C) (rawS s) (rawD_comp_rawD C) (rawDSD s dsd)
      (rawF f) (rawFC f) j x
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.add_apply, LinearMap.comp_apply]
    change rawF f (j + 1 + 1) x =
      changeHomotopy (rawD C) (rawS s) (rawF f) j (rawD C (j + 1) x) +
      rawD C (j + 1 + 1) (changeHomotopy (rawD C) (rawS s) (rawF f) (j + 1) x) +
      strictify (rawD C) (rawS s) (rawF f) (j + 1) x
    rw [sub_eq_iff_eq_add] at hs
    rw [hs]
    abel

/-- The zero-differential image complex of `strictifyHom C s dsd f`, sitting degreewise
inside `C.X i` with no degree shift. -/
def imageComplex : ChainComplex (ModuleCat.{v} R) ℤ where
  X i := ModuleCat.of R (LinearMap.range ((strictifyHom C s dsd f).f i).hom)
  d _ _ := 0
  d_comp_d' _ _ _ _ _ := by simp
  shape _ _ _ := rfl

theorem imageComplex_d (i j : ℤ) : (imageComplex C s dsd f).d i j = 0 := rfl

/-- Inclusion chain map `imageComplex ⟶ C`. -/
def imageInc : imageComplex C s dsd f ⟶ C where
  f i := ConcreteCategory.ofHom (C := ModuleCat.{v} R)
    (X := (imageComplex C s dsd f).X i) (Y := C.X i)
    (LinearMap.range ((strictifyHom C s dsd f).f i).hom).subtype
  comm' i j _ := by
    rw [imageComplex_d, zero_comp]
    ext x
    obtain ⟨a, ha⟩ := LinearMap.mem_range.1 x.property
    have h0 := congrArg (fun g : C.X i ⟶ C.X j => g.hom a) (strictifyHom_comp_d C s dsd f i j)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] at h0 ⊢
    change (C.d i j).hom x.val = 0
    rw [← ha]
    exact h0

/-- Retraction chain map `C ⟶ imageComplex`. -/
def imageRet : C ⟶ imageComplex C s dsd f where
  f i := ConcreteCategory.ofHom (C := ModuleCat.{v} R)
    (X := C.X i) (Y := (imageComplex C s dsd f).X i)
    ((strictifyHom C s dsd f).f i).hom.rangeRestrict
  comm' i j _ := by
    rw [imageComplex_d, comp_zero]
    ext x
    apply Subtype.ext
    have h0 := congrArg (fun g : C.X i ⟶ C.X j => g.hom x) (d_comp_strictifyHom C s dsd f i j)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply] at h0 ⊢
    change (0 : C.X j) = ((strictifyHom C s dsd f).f j).hom ((C.d i j).hom x)
    exact h0.symm

theorem imageRet_comp_imageInc :
    imageRet C s dsd f ≫ imageInc C s dsd f = strictifyHom C s dsd f := by
  ext i x
  rfl

/-- Strict retraction `imageInc ≫ imageRet = 𝟙 imageComplex` in `ChainComplex`. -/
theorem imageInc_comp_imageRet (k : Homotopy (f ≫ f) f) :
    imageInc C s dsd f ≫ imageRet C s dsd f = 𝟙 (imageComplex C s dsd f) := by
  ext i x
  apply Subtype.ext
  obtain ⟨a, ha⟩ := LinearMap.mem_range.1 x.property
  have hid := congrArg (fun g : C ⟶ C => (g.f i).hom a) (strictifyHom_idem C s dsd f k)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hid
  change ((strictifyHom C s dsd f).f i).hom x.val = x.val
  rw [← ha]
  exact hid

/-- Chain homotopy `f ~ imageRet ≫ imageInc`. -/
noncomputable def imageHomotopy : Homotopy f (imageRet C s dsd f ≫ imageInc C s dsd f) :=
  (strictifyHomotopy C s dsd f).trans (Homotopy.ofEq (imageRet_comp_imageInc C s dsd f).symm)

/-- In `HomotopyCategory (ModuleCat.{v} R) (ComplexShape.down ℤ)`, `imageComplex` splits `f`. -/
theorem homotopyCategory_splitting (k : Homotopy (f ≫ f) f) :
    let Q := HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.down ℤ)
    Q.map (imageInc C s dsd f) ≫ Q.map (imageRet C s dsd f) = 𝟙 (Q.obj (imageComplex C s dsd f)) ∧
    Q.map (imageRet C s dsd f) ≫ Q.map (imageInc C s dsd f) = Q.map f := by
  intro Q
  constructor
  · rw [← Q.map_comp, imageInc_comp_imageRet C s dsd f k, Q.map_id]
  · rw [← Q.map_comp]
    exact (HomotopyCategory.eq_of_homotopy _ _ (imageHomotopy C s dsd f)).symm

theorem imageComplex_subsingleton (i : ℤ) [Subsingleton (C.X i)] :
    Subsingleton ((imageComplex C s dsd f).X i) :=
  Subtype.coe_injective.subsingleton

theorem imageComplex_isZero (i : ℤ) (h : Limits.IsZero (C.X i)) :
    Limits.IsZero ((imageComplex C s dsd f).X i) := by
  have : Subsingleton (C.X i) := by
    refine ⟨fun x y => ?_⟩
    have hid : 𝟙 (C.X i) = 0 := h.eq_of_src _ _
    have hx := congrArg (fun g : C.X i ⟶ C.X i => g.hom x) hid
    have hy := congrArg (fun g : C.X i ⟶ C.X i => g.hom y) hid
    simpa using hx.trans hy.symm
  have : Subsingleton ((imageComplex C s dsd f).X i) :=
    imageComplex_subsingleton C s dsd f i
  exact ⟨fun Y => ⟨⟨⟨0⟩, fun g => by ext x; simp [Subsingleton.elim x 0]⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun g => by ext x; exact Subsingleton.elim _ _⟩⟩⟩

theorem imageComplex_moduleFinite (i : ℤ) [Module.Finite R (C.X i)] :
    Module.Finite R ((imageComplex C s dsd f).X i) :=
  Module.Finite.of_surjective ((strictifyHom C s dsd f).f i).hom.rangeRestrict
    ((strictifyHom C s dsd f).f i).hom.surjective_rangeRestrict

/-- Automatic division-ring / field splitting theorem in `HomotopyCategory`:
every homotopy idempotent on a `ℤ`-chain complex of vector spaces over a division ring
(in particular any field) splits in `HomotopyCategory` through a zero-differential complex
whose terms preserve vanishing (`Subsingleton` and `Limits.IsZero`), finite dimensionality
(`Module.Finite`), and freeness (`Module.Free`). -/
theorem exists_zeroDifferential_splitting_of_divisionRing {K : Type u} [DivisionRing K]
    (C : ChainComplex (ModuleCat.{v} K) ℤ) (f : C ⟶ C)
    (hf : Nonempty (Homotopy (f ≫ f) f)) :
    ∃ (L : ChainComplex (ModuleCat.{v} K) ℤ) (i : L ⟶ C) (r : C ⟶ L),
      (∀ a b, L.d a b = 0) ∧
      i ≫ r = 𝟙 L ∧
      Nonempty (Homotopy f (r ≫ i)) ∧
      (∀ n, Subsingleton (C.X n) → Subsingleton (L.X n)) ∧
      (∀ n, Limits.IsZero (C.X n) → Limits.IsZero (L.X n)) ∧
      (∀ n, Module.Finite K (C.X n) → Module.Finite K (L.X n)) ∧
      (∀ n, Module.Free K (L.X n)) := by
  obtain ⟨k⟩ := hf
  let s : ∀ n : ℤ, C.X n ⟶ C.X (n + 1) := fun n =>
    ModuleCat.ofHom (divisionRingInnerInverse (C.d (n + 1) n).hom)
  have dsd : ∀ n : ℤ, C.d (n + 1) n ≫ s n ≫ C.d (n + 1) n = C.d (n + 1) n := by
    intro n
    ext x
    exact divisionRingInnerInverse_spec (C.d (n + 1) n).hom x
  refine ⟨imageComplex C s dsd f, imageInc C s dsd f, imageRet C s dsd f,
    imageComplex_d C s dsd f, imageInc_comp_imageRet C s dsd f k,
    ⟨imageHomotopy C s dsd f⟩,
    fun n _ => imageComplex_subsingleton C s dsd f n,
    fun n h0 => imageComplex_isZero C s dsd f n h0,
    fun n _ => imageComplex_moduleFinite C s dsd f n,
    fun n => Module.Free.of_divisionRing K ((imageComplex C s dsd f).X n)⟩

end Bundled

/-! ### Part 4: Sharp zero-differential obstruction converse -/

section Obstruction

/-- Adjacent-degree necessary equation: if `f : B →+ B` factors up to additive chain
homotopy through a zero-differential complex `L`, then `d₀ ∘ f = d₀ ∘ h₀ ∘ d₀`. -/
theorem zeroDifferential_homotopy_necessary {A B C L : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup L]
    (d₀ : B →+ A) (d₁ : C →+ B)
    (j : L →+ B) (p : B →+ L) (h₀ : A →+ B) (h₁ : B →+ C) (f : B →+ B)
    (sq : ∀ z, d₀ (d₁ z) = 0) (dj : ∀ t, d₀ (j t) = 0)
    (H : ∀ x, f x - j (p x) = d₁ (h₁ x) + h₀ (d₀ x)) (x : B) :
    d₀ (f x) = d₀ (h₀ (d₀ x)) := by
  have h := congrArg d₀ (H x)
  simpa only [map_sub, map_add, dj, sq, sub_zero, zero_add] using h

/-- Specializing `f = id`: any additive homotopy retract onto a zero-differential complex
forces `h₀` to be an inner inverse of `d₀`. -/
theorem zeroDifferential_id_obstruction {A B C L : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup L]
    (d₀ : B →+ A) (d₁ : C →+ B)
    (j : L →+ B) (p : B →+ L) (h₀ : A →+ B) (h₁ : B →+ C)
    (sq : ∀ z, d₀ (d₁ z) = 0) (dj : ∀ t, d₀ (j t) = 0)
    (H : ∀ x, x - j (p x) = d₁ (h₁ x) + h₀ (d₀ x)) (x : B) :
    d₀ (h₀ (d₀ x)) = d₀ x :=
  (zeroDifferential_homotopy_necessary d₀ d₁ j p h₀ h₁ (AddMonoidHom.id B) sq dj H x).symm

/-- Multiplication by `2` on `ℤ` admits no additive inner inverse. -/
theorem no_addMonoidHom_innerInverse_twice :
    ¬ ∃ s : ℤ →+ ℤ, ∀ x : ℤ, 2 * s (2 * x) = 2 * x := by
  rintro ⟨s, hs⟩
  have he := hs 1
  have h := s.map_add 1 1
  have h2 : s 2 = s 1 + s 1 := by simpa using h
  have h1 : 2 * s 2 = 2 := by simpa using he
  omega

/-- Multiplication by `2` on `ℤ` admits no `ℤ`-linear inner inverse: the split-differential
hypothesis is not automatic over an arbitrary ring. -/
theorem no_innerInverse_twice :
    ¬ ∃ s : ℤ →ₗ[ℤ] ℤ, ∀ x : ℤ, 2 * s (2 * x) = 2 * x := by
  rintro ⟨s, hs⟩
  exact no_addMonoidHom_innerInverse_twice ⟨s.toAddMonoidHom, hs⟩

/-- Consequence for the two-term complex `ℤ —2→ ℤ`: no zero-differential abelian group `L`
admits additive maps `j : L →+ ℤ`, `p : ℤ →+ L` and a homotopy `id - j ∘ p = d₁ h₁ + h₀ d₀`
with `2 ∘ j = 0` and `2 ∘ d₁ = 0`. In particular, `ℤ —2→ ℤ` is not chain-homotopy equivalent
to any zero-differential complex. -/
theorem no_zeroDifferential_homotopyRetract_twice {C L : Type*}
    [AddCommGroup C] [AddCommGroup L]
    (d₁ : C →+ ℤ) (j : L →+ ℤ) (p : ℤ →+ L) (h₀ : ℤ →+ ℤ) (h₁ : ℤ →+ C)
    (sq : ∀ z, 2 * d₁ z = 0) (dj : ∀ t, 2 * j t = 0)
    (H : ∀ x : ℤ, x - j (p x) = d₁ (h₁ x) + h₀ (2 * x)) : False := by
  let d₀ : ℤ →+ ℤ := AddMonoidHom.mulLeft (2 : ℤ)
  have hinv : ∀ x : ℤ, 2 * h₀ (2 * x) = 2 * x :=
    zeroDifferential_id_obstruction d₀ d₁ j p h₀ h₁ sq dj H
  exact no_addMonoidHom_innerInverse_twice ⟨h₀, hinv⟩

end Obstruction

end HigherToposTheory.SplitHomotopyIdempotents
