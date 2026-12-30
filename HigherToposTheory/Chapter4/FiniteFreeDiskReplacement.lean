module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# A bounded finite free replacement by contractible disks

For the algebraic step in [HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321)
(April 2017, printed p. 303), stabilize each term of the original chain complex by a finite
free summand. Add the identity disk on that summand in degrees `i` and `i-1`. Projection
back to the original complex is a strict retraction; the disk contraction supplies the
other chain homotopy. The lower support bound decreases by one, not the upper bound.

The coordinate construction is adapted from [Yonoha's released proof](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3772#issuecomment-7977101134).
This is not a splitting theorem for homotopy idempotents or the converse stable-freeness criterion.

The adapted portions are copyright (c) 2026 Keima Akasaka and Ryoji Hirayama, licensed under
the MIT license reproduced in `LICENSES/HCF-Hub-MIT.txt`.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.FreeDiskReplacement

universe u v
variable (R : Type u) [CommRing R]

/-- The coordinate module on `n` generators. -/
abbrev V (n : ℕ) := Fin n → R

/-- A finite free summand and coordinates for the stabilized module. -/
structure Stab (M : Type v) [AddCommGroup M] [Module R M] where
  a : ℕ
  b : ℕ
  e : (M × V R a) ≃ₗ[R] V R b

def zeroStab (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] : Stab R M :=
  ⟨0, 0, LinearEquiv.ofSubsingleton _ _⟩

def pair (m n : ℕ) : (V R m × V R n) ≃ₗ[R] (Fin m ⊕ Fin n → R) where
  toFun z := Sum.elim z.1 z.2
  invFun f := (fun i => f (.inl i), fun j => f (.inr j))
  left_inv _ := rfl
  right_inv f := by ext j; cases j <;> rfl
  map_add' x y := by ext j; cases j <;> rfl
  map_smul' c x := by ext j; cases j <;> rfl

variable (P : ℤ → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- All terms outside the closed interval are zero modules. -/
abbrev Bdd (lo hi : ℤ) := ∀ i, i < lo ∨ hi < i → Subsingleton (P i)

/-- Choose the rank-zero stabilization off the support, regardless of the input witnesses. -/
noncomputable def chosen (lo hi : ℤ) (h : Bdd P lo hi) (s : ∀ i, Nonempty (Stab R (P i))) (i : ℤ) :
    Stab R (P i) :=
  if bad : i < lo ∨ hi < i then
    haveI := h i bad
    zeroStab R (P i)
  else (s i).some

variable (t : ∀ i, Stab R (P i))

/-- In degree `i`, the two disk terms come from the summands in degrees `i` and `i+1`. -/
abbrev Q (i : ℤ) := (P i × V R (t i).a) × V R (t (i + 1)).a

def coordinates (i : ℤ) :
    Q R P t i ≃ₗ[R] (Fin (t i).b ⊕ Fin (t (i + 1)).a → R) :=
  ((t i).e.prodCongr (.refl R _)).trans (pair R _ _)

def incl (i : ℤ) : P i →ₗ[R] Q R P t i :=
  (LinearMap.id.prod 0).prod 0

def proj (i : ℤ) : Q R P t i →ₗ[R] P i :=
  (LinearMap.fst R _ _).comp (LinearMap.fst R _ _)

def hom (i : ℤ) : Q R P t i →ₗ[R] Q R P t (i + 1) :=
  ((0 : _ →ₗ[R] P (i + 1)).prod (LinearMap.snd R _ _)).prod 0

variable (d : ∀ i, P (i + 1) →ₗ[R] P i)

def delta (i : ℤ) : Q R P t (i + 1) →ₗ[R] Q R P t i :=
  (((d i).comp (proj R P t (i + 1))).prod 0).prod
    ((LinearMap.snd R _ _).comp (LinearMap.fst R _ _))

theorem square (sq : ∀ i x, d i (d (i + 1) x) = 0) (i : ℤ) (x : Q R P t (i + 1 + 1)) :
    delta R P t d i (delta R P t d (i + 1) x) = 0 := by
  change ((d i (d (i + 1) x.1.1), 0), 0) = ((0, 0), 0)
  rw [sq]

theorem incl_chain (i : ℤ) (p : P (i + 1)) :
    delta R P t d i (incl R P t (i + 1) p) = incl R P t i (d i p) := rfl
theorem proj_chain (i : ℤ) (x : Q R P t (i + 1)) :
    proj R P t i (delta R P t d i x) = d i (proj R P t (i + 1) x) := rfl
theorem retract (i : ℤ) (p : P i) :
    proj R P t i (incl R P t i p) = p := rfl
theorem contraction (i : ℤ) (x : Q R P t (i + 1)) :
    delta R P t d (i + 1) (hom R P t (i + 1) x) +
      hom R P t i (delta R P t d i x) + incl R P t (i + 1) (proj R P t (i + 1) x) = x := by
  rcases x with ⟨⟨p, a⟩, b⟩
  ext <;> simp [delta, proj, incl, hom]

theorem bounded (lo hi : ℤ) (h : Bdd P lo hi) (s : ∀ i, Nonempty (Stab R (P i))) :
    Bdd (Q R P (chosen R P lo hi h s)) (lo - 1) hi := by
  intro i hi'
  have bad : i < lo ∨ hi < i := by omega
  have bad' : i + 1 < lo ∨ hi < i + 1 := by omega
  have := h i bad
  dsimp [Q]
  rw [show (chosen R P lo hi h s i).a = 0 by simp [chosen, bad, zeroStab],
      show (chosen R P lo hi h s (i + 1)).a = 0 by simp [chosen, bad', zeroStab]]
  infer_instance

/-- Coordinates on the stabilized term, including the disk from the degree above. -/
abbrev W (i : ℤ) := Fin (t i).b ⊕ Fin (t (i + 1)).a → R

def freeDiff (i : ℤ) : W R P t (i + 1) →ₗ[R] W R P t i :=
  (coordinates R P t i).toLinearMap.comp
    ((delta R P t d i).comp (coordinates R P t (i + 1)).symm.toLinearMap)

theorem freeSquare (sq : ∀ i x, d i (d (i + 1) x) = 0) (i : ℤ) (z : W R P t (i + 1 + 1)) :
    freeDiff R P t d i (freeDiff R P t d (i + 1) z) = 0 := by
  simp [freeDiff, square R P t d sq]

def freeIncl (i : ℤ) := (coordinates R P t i).toLinearMap.comp (incl R P t i)
def freeProj (i : ℤ) := (proj R P t i).comp (coordinates R P t i).symm.toLinearMap
def freeH (i : ℤ) := (coordinates R P t (i + 1)).toLinearMap.comp
  ((hom R P t i).comp (coordinates R P t i).symm.toLinearMap)

theorem freeIncl_chain (i : ℤ) (p : P (i + 1)) :
    freeDiff R P t d i (freeIncl R P t (i + 1) p) = freeIncl R P t i (d i p) := by
  simp [freeDiff, freeIncl, incl_chain]

theorem freeProj_chain (i : ℤ) (z : W R P t (i + 1)) :
    freeProj R P t i (freeDiff R P t d i z) = d i (freeProj R P t (i + 1) z) := by
  simp [freeDiff, freeProj, proj_chain]

theorem freeRetract (i : ℤ) (p : P i) :
    freeProj R P t i (freeIncl R P t i p) = p := by simp [freeIncl, freeProj, retract]

theorem freeContraction (i : ℤ) (z : W R P t (i + 1)) :
    freeDiff R P t d (i + 1) (freeH R P t (i + 1) z) +
      freeH R P t i (freeDiff R P t d i z) + freeIncl R P t (i + 1) (freeProj R P t (i + 1) z) = z := by
  simpa [freeDiff, freeIncl, freeProj, freeH] using
    congrArg (coordinates R P t (i + 1))
      (contraction R P t d i ((coordinates R P t (i + 1)).symm z))

theorem freeBounded (lo hi : ℤ) (h : Bdd P lo hi) (s : ∀ i, Nonempty (Stab R (P i))) :
    Bdd (W R P (chosen R P lo hi h s)) (lo - 1) hi := by
  intro i bad
  have : Subsingleton (Q R P (chosen R P lo hi h s) i) := bounded R P lo hi h s i bad
  exact (coordinates R P _ i).toEquiv.symm.injective.subsingleton

/-- Finite generation makes both free modules in a stable trivialization finite free.
The zero ring needs no nontriviality assumption: all its modules are subsingletons. -/
theorem nonempty_stab_of_isStablyFree (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsStablyFree R M] : Nonempty (Stab R M) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let := Module.subsingleton R M
    exact ⟨zeroStab R M⟩
  | inr h =>
    obtain ⟨N, hAdd, hMod, hFin, hFree, hProd⟩ := Module.IsStablyFree.exist_free_prod R M
    let e := (Module.finBasis R N).equivFun
    let f := (Module.finBasis R (M × N)).equivFun
    exact ⟨⟨_, _, ((LinearEquiv.refl R M).prodCongr e.symm).trans f⟩⟩

section Bundled

noncomputable section

variable {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℤ)

abbrev terms (i : ℤ) : Type u := C.X i
abbrev diff (i : ℤ) : terms C (i + 1) →ₗ[R] terms C i := (C.d (i + 1) i).hom

variable (s : ∀ i, Stab R (C.X i))

/-- The complex with literal finite free coordinate terms; its differential is conjugate
to `(p,u,v) ↦ (d p,0,u)`, where `d` is the original differential of `C`. -/
def freeComplex : ChainComplex (ModuleCat.{u} R) ℤ :=
  ChainComplex.of (fun i => ModuleCat.of R (W R (terms C) s i))
    (fun i => ModuleCat.ofHom (freeDiff R (terms C) s (diff C) i)) (by
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact freeSquare R (terms C) s (diff C) (fun j x =>
        ConcreteCategory.congr_hom (C.d_comp_d (j + 1 + 1) (j + 1) j) x) i z)

theorem freeComplex_d (i : ℤ) :
    (freeComplex C s).d (i + 1) i = ModuleCat.ofHom (freeDiff R (terms C) s (diff C) i) :=
  ChainComplex.of_d (fun j => ModuleCat.of R (W R (terms C) s j))
    (fun j => ModuleCat.ofHom (freeDiff R (terms C) s (diff C) j)) i

/-- The inclusion of the original summand after passing to finite free coordinates. -/
def inclusion : C ⟶ freeComplex C s :=
  ChainComplex.ofHom (fun i => ModuleCat.ofHom (freeIncl R (terms C) s i)) (by
    intro i
    rw [freeComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact freeIncl_chain R (terms C) s (diff C) i)

/-- The projection onto the original summand after passing to finite free coordinates. -/
def projection : freeComplex C s ⟶ C :=
  ChainComplex.ofHom (fun i => ModuleCat.ofHom (freeProj R (terms C) s i)) (by
    intro i
    rw [freeComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun z => (freeProj_chain R (terms C) s (diff C) i z).symm)

/-- The retraction is strict as an equality of chain maps. -/
@[reassoc (attr := simp)]
theorem inclusion_projection : inclusion C s ≫ projection C s = 𝟙 C := by
  ext i x
  exact freeRetract R (terms C) s i x

/-- The contracting operator extends by zero outside degree `+1`. -/
def contractionComponent (i j : ℤ) : (freeComplex C s).X i ⟶ (freeComplex C s).X j :=
  if h : i + 1 = j then
    ModuleCat.ofHom (freeH R (terms C) s i) ≫ eqToHom (congrArg (freeComplex C s).X h)
  else 0

theorem contractionComponent_succ (i : ℤ) : contractionComponent C s i (i + 1) =
    ModuleCat.ofHom (freeH R (terms C) s i) := by
  rw [contractionComponent, dite_eq_left rfl]
  exact Category.comp_id _

/-- The contraction witnesses `id = d h + h d + inclusion ∘ projection` on the
replacement itself, rather than only on a degreewise isomorphic graded module. -/
def diskHomotopy : Homotopy (𝟙 (freeComplex C s)) (projection C s ≫ inclusion C s) where
  hom := contractionComponent C s
  zero i j hij := by
    have h : i + 1 ≠ j := fun e => hij (e ▸ (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl))
    simp [contractionComponent, h]
  comm j := by
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j - 1, by omega⟩
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i + 1 + 1) (i + 1) from rfl),
      contractionComponent_succ, contractionComponent_succ, freeComplex_d, freeComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have h := freeContraction R (terms C) s (diff C) i z
    rw [add_comm (freeDiff R (terms C) s (diff C) (i + 1) _) _] at h
    exact h.symm

/-- The original complex and the simultaneous disk stabilization are chain-homotopy equivalent. -/
def homotopyEquiv : HomotopyEquiv C (freeComplex C s) where
  hom := inclusion C s
  inv := projection C s
  homotopyHomInvId := Homotopy.ofEq (inclusion_projection C s)
  homotopyInvHomId := (diskHomotopy C s).symm

/-- Simultaneous finite free replacement of a bounded complex of finite, stably free
modules, with strict retraction, the contracting homotopy, and the one-degree support shift. -/
theorem exists_bounded_free_replacement (lo hi : ℤ) (hC : Bdd (terms C) lo hi)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.IsStablyFree R (C.X i)] :
    ∃ (L : ChainComplex (ModuleCat.{u} R) ℤ) (e : HomotopyEquiv C L),
      (∀ i, Module.Finite R (L.X i) ∧ Module.Free R (L.X i)) ∧
      Bdd (terms L) (lo - 1) hi ∧ e.hom ≫ e.inv = 𝟙 C := by
  let stable (i : ℤ) := nonempty_stab_of_isStablyFree R (C.X i)
  let t := chosen R (terms C) lo hi hC stable
  refine ⟨freeComplex C t, homotopyEquiv C t, ?_, freeBounded R (terms C) lo hi hC stable,
    inclusion_projection C t⟩
  intro i
  change Module.Finite R (W R (terms C) t i) ∧ Module.Free R (W R (terms C) t i)
  exact ⟨inferInstance, inferInstance⟩

end
end Bundled

end HigherToposTheory.FreeDiskReplacement
