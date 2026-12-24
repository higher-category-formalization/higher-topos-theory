module

import HigherToposTheory.Chapter4.SplitHomotopyIdempotents
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Examples for splitting homotopy idempotents on complexes with split differentials

1. A genuinely non-strict homotopy idempotent on the bounded `ℤ`-complex
   `W = ℤ[0] ⊕ (ℤ —id→ ℤ)` with nonzero zero-differential image and strict retraction.
2. The bundled `ChainComplex (ModuleCat.{0} ℚ) ℤ` counterpart over the field `ℚ`,
   split automatically via `exists_zeroDifferential_splitting_of_divisionRing` without
   supplying manual inner inverses, with proved non-strictness, nonzero degree-0 image,
   boundedness, and finite dimensionality.
3. A boundary control over `ℤ`: the two-term complex `ℤ —2→ ℤ` admits no linear inner
   inverse and no zero-differential homotopy retract.
-/

namespace HigherToposTheory.Examples.SplitHomotopyIdempotents

open CategoryTheory HomologicalComplex
open HigherToposTheory.SplitHomotopyIdempotents

/-! ### Positive witness over `ℤ` -/

section IntegerWitness

/-- A copy of `ℤ` in degree `0` together with the identity disk between degrees `1` and `0`. -/
private abbrev W (i : ℤ) :=
  (PLift (i = 0) → ℤ) × (PLift (i = 0) → ℤ) × (PLift (i = 1) → ℤ)

private def d (i : ℤ) : W (i + 1) →ₗ[ℤ] W i where
  toFun x := (0, fun hi ↦ x.2.2 ⟨by have := hi.down; omega⟩, 0)
  map_add' _ _ := rfl
  map_smul' a x := by ext h <;> simp

private def s (i : ℤ) : W i →ₗ[ℤ] W (i + 1) where
  toFun x := (0, 0, fun hi ↦ x.2.1 ⟨by have := hi.down; omega⟩)
  map_add' _ _ := rfl
  map_smul' a x := by ext h <;> simp

private def f (i : ℤ) : W i →ₗ[ℤ] W i where
  toFun x := (x.1, x.2.1 + x.2.1, x.2.2 + x.2.2)
  map_add' x y := by ext h <;> simp <;> abel
  map_smul' a x := by ext h <;> simp [smul_add]

private def k (i : ℤ) : W i →ₗ[ℤ] W (i + 1) := s i + s i

private theorem dd (i : ℤ) (x : W (i + 1 + 1)) : d i (d (i + 1) x) = 0 := rfl

private theorem dsd (i : ℤ) (x : W (i + 1)) : d i (s i (d i x)) = d i x := rfl

private theorem fc (i : ℤ) (x : W (i + 1)) : f i (d i x) = d i (f (i + 1) x) := rfl

private theorem hk (i : ℤ) (x : W (i + 1)) :
    f (i + 1) (f (i + 1) x) - f (i + 1) x = d (i + 1) (k (i + 1) x) + k i (d i x) := by
  ext h <;> simp [f, d, s, k]

private theorem bounded (i : ℤ) (hi : i < 0 ∨ 1 < i) : Subsingleton (W i) := by
  constructor
  intro x y
  ext h <;> have := h.down <;> omega

/-- Positive non-strict witness: `f² ≠ f` on a concrete vector, the zero-differential image
is nonzero in degree `0` (shifted index `-1`), `ret ∘ inc = id` strictly in all degrees,
and the image vanishes outside `[0, 1]`. -/
example :
    (∃ x : W 0, f 0 (f 0 x) ≠ f 0 x) ∧
    (∃ y : image d s f (-1), y ≠ 0) ∧
    (∀ i (y : image d s f i), ret d s f i (inc d s f i y) = y) ∧
    (∀ i, i + 1 < 0 ∨ 1 < i + 1 → Subsingleton (image d s f i)) := by
  refine ⟨?_, ?_, ret_inc d s dd dsd f fc k hk, fun i hi => ?_⟩
  · refine ⟨(0, fun _ ↦ 1, 0), ?_⟩
    intro he
    have := congrArg (fun t : W 0 ↦ t.2.1 ⟨rfl⟩) he
    norm_num [f] at this
  · let x : W 0 := (fun _ ↦ 1, 0, 0)
    refine ⟨ret d s f (-1) x, ?_⟩
    intro he
    have := congrArg (fun t : image d s f (-1) ↦ t.val.1 ⟨rfl⟩) he
    norm_num [x, ret, strictify, harmonic, cut, f, d, s] at this
  · have : Subsingleton (W (i + 1)) := bounded (i + 1) hi
    exact image_subsingleton d s f i

end IntegerWitness

/-! ### Bundled field witness over `ℚ` (automatic splitting, no manual inner inverse) -/

section RationalFieldWitness

private abbrev WQ (i : ℤ) :=
  (PLift (i = 0) → ℚ) × (PLift (i = 0) → ℚ) × (PLift (i = 1) → ℚ)

private def dQStep (i j : ℤ) (hij : j + 1 = i) : WQ i →ₗ[ℚ] WQ j where
  toFun x := (0, fun hj => x.2.2 ⟨by have := hj.down; omega⟩, 0)
  map_add' _ _ := by ext h <;> simp
  map_smul' a x := by ext h <;> simp

private def dQ (i j : ℤ) : ModuleCat.of ℚ (WQ i) ⟶ ModuleCat.of ℚ (WQ j) :=
  if hij : (ComplexShape.down ℤ).Rel i j then ModuleCat.ofHom (dQStep i j hij) else 0

private def rationalComplex : ChainComplex (ModuleCat.{0} ℚ) ℤ where
  X i := ModuleCat.of ℚ (WQ i)
  d := dQ
  d_comp_d' i j k hij hjk := by
    change j + 1 = i at hij
    change k + 1 = j at hjk
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [dQ, ComplexShape.down_Rel, hij, hjk, ↓reduceDIte, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply]
    ext h <;> simp [dQStep]
  shape i j hij := dite_eq_right hij

private def fQ (i : ℤ) : WQ i →ₗ[ℚ] WQ i where
  toFun x := (x.1, x.2.1 + x.2.1, x.2.2 + x.2.2)
  map_add' x y := by
    ext h
    · simp
    · simp; abel
    · simp; abel
  map_smul' a x := by ext h <;> simp

private def rationalEndo : rationalComplex ⟶ rationalComplex where
  f i := ModuleCat.ofHom (fQ i)
  comm' i j hij := by
    change j + 1 = i at hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (dQ i j).hom (fQ i x) = fQ j ((dQ i j).hom x)
    simp only [dQ, ComplexShape.down_Rel, hij, ↓reduceDIte, ModuleCat.hom_ofHom]
    ext h <;> simp [dQStep, fQ]

private def kQStep (i j : ℤ) (hji : i + 1 = j) : WQ i →ₗ[ℚ] WQ j where
  toFun x := (0, 0, fun hj => x.2.1 ⟨by have := hj.down; omega⟩ + x.2.1 ⟨by have := hj.down; omega⟩)
  map_add' x y := by
    ext h
    · simp
    · simp
    · simp; abel
  map_smul' a x := by
    ext h
    · simp
    · simp
    · simp [mul_add]

private def rationalHomotopy : Homotopy (rationalEndo ≫ rationalEndo) rationalEndo where
  hom i j := if hji : (ComplexShape.down ℤ).Rel j i then ModuleCat.ofHom (kQStep i j hji) else 0
  zero i j h := dite_eq_right h
  comm i := by
    let homFn : ∀ a b : ℤ, rationalComplex.X a ⟶ rationalComplex.X b := fun a b =>
      if h : (ComplexShape.down ℤ).Rel b a then ModuleCat.ofHom (kQStep a b h) else 0
    have hdnext : dNext i homFn =
        rationalComplex.d i (i - 1) ≫
          ModuleCat.ofHom (kQStep (i - 1) i (sub_add_cancel i 1)) := by
      rw [dNext_eq homFn (show (ComplexShape.down ℤ).Rel i (i - 1) from sub_add_cancel i 1)]
      simp only [homFn, ComplexShape.down_Rel, sub_add_cancel, ↓reduceDIte]
      rfl
    have hprev : prevD i homFn =
        ModuleCat.ofHom (kQStep i (i + 1) rfl) ≫ rationalComplex.d (i + 1) i := by
      rw [prevD_eq homFn (show (ComplexShape.down ℤ).Rel (i + 1) i from rfl)]
      simp only [homFn, ComplexShape.down_Rel, ↓reduceDIte]
      rfl
    change (rationalEndo ≫ rationalEndo).f i = dNext i homFn + prevD i homFn + rationalEndo.f i
    rw [hdnext, hprev]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change fQ i (fQ i x) =
      kQStep (i - 1) i (sub_add_cancel i 1) ((dQ i (i - 1)).hom x) +
      (dQ (i + 1) i).hom (kQStep i (i + 1) rfl x) +
      fQ i x
    simp only [dQ, ComplexShape.down_Rel, sub_add_cancel, ↓reduceDIte, ModuleCat.hom_ofHom]
    ext h <;> simp [fQ, dQStep, kQStep]

private theorem rationalEndo_not_strict :
    rationalEndo ≫ rationalEndo ≠ rationalEndo := by
  intro he
  have h0 := congrArg (fun g : rationalComplex ⟶ rationalComplex =>
    ((g.f 0).hom ((0, fun _ => (1 : ℚ), 0) : WQ 0)).2.1 ⟨rfl⟩) he
  change (fQ 0 (fQ 0 (0, fun _ => (1 : ℚ), 0))).2.1 ⟨rfl⟩ =
    (fQ 0 (0, fun _ => (1 : ℚ), 0)).2.1 ⟨rfl⟩ at h0
  norm_num [fQ] at h0

private theorem rationalComplex_bounded (i : ℤ) (hi : i < 0 ∨ 1 < i) :
    Subsingleton (rationalComplex.X i) := by
  change Subsingleton (WQ i)
  constructor
  intro x y
  ext h <;> have := h.down <;> omega

private theorem rationalComplex_finite (i : ℤ) : Module.Finite ℚ (rationalComplex.X i) := by
  change Module.Finite ℚ (WQ i)
  let e₁ : WQ i := (fun _ => (1 : ℚ), 0, 0)
  let e₂ : WQ i := (0, fun _ => (1 : ℚ), 0)
  let e₃ : WQ i := (0, 0, fun _ => (1 : ℚ))
  let S : Finset (WQ i) := {e₁, e₂, e₃}
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  let a : ℚ := if h : i = 0 then x.1 ⟨h⟩ else 0
  let b : ℚ := if h : i = 0 then x.2.1 ⟨h⟩ else 0
  let c : ℚ := if h : i = 1 then x.2.2 ⟨h⟩ else 0
  have hx : x = a • e₁ + b • e₂ + c • e₃ := by
    ext h
    · simp [a, b, c, e₁, e₂, e₃, h.down]
    · simp [a, b, c, e₁, e₂, e₃, h.down]
    · simp [a, b, c, e₁, e₂, e₃, h.down]
  rw [hx]
  have h1 : e₁ ∈ Submodule.span ℚ (S : Set (WQ i)) :=
    Submodule.subset_span (by simp [S])
  have h2 : e₂ ∈ Submodule.span ℚ (S : Set (WQ i)) :=
    Submodule.subset_span (by simp [S])
  have h3 : e₃ ∈ Submodule.span ℚ (S : Set (WQ i)) :=
    Submodule.subset_span (by simp [S])
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a h1)
    (Submodule.smul_mem _ b h2)) (Submodule.smul_mem _ c h3)

/-- Automatic field splitting of a genuinely non-strict homotopy idempotent on a bounded
finite-dimensional `ℚ`-complex: no manual inner inverse is supplied, yet the resulting
zero-differential complex `L` splits `rationalEndo` in `HomotopyCategory`, has nonzero
degree-`0` term, vanishes outside `[0, 1]`, and is finite-dimensional in every degree. -/
example :
    (rationalEndo ≫ rationalEndo ≠ rationalEndo) ∧
    ∃ (L : ChainComplex (ModuleCat.{0} ℚ) ℤ) (i : L ⟶ rationalComplex) (r : rationalComplex ⟶ L),
      (∀ a b, L.d a b = 0) ∧
      i ≫ r = 𝟙 L ∧
      (let Q := HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.down ℤ);
        Q.map i ≫ Q.map r = 𝟙 (Q.obj L) ∧ Q.map r ≫ Q.map i = Q.map rationalEndo) ∧
      (∃ y : L.X 0, y ≠ 0) ∧
      (∀ n, n < 0 ∨ 1 < n → Subsingleton (L.X n)) ∧
      (∀ n, Module.Finite ℚ (L.X n)) := by
  obtain ⟨L, i, r, hLd, hir, ⟨hHom⟩, hSub, _, hFin, _⟩ :=
    exists_zeroDifferential_splitting_of_divisionRing rationalComplex rationalEndo ⟨rationalHomotopy⟩
  refine ⟨rationalEndo_not_strict, L, i, r, hLd, hir, ?_, ?_, ?_, ?_⟩
  · dsimp only
    set Q := HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.down ℤ)
    exact ⟨by rw [← Q.map_comp, hir, Q.map_id],
      by rw [← Q.map_comp]; exact (HomotopyCategory.eq_of_homotopy _ _ hHom).symm⟩
  · let x₀ : rationalComplex.X 0 := (fun _ => (1 : ℚ), 0, 0)
    refine ⟨(r.f 0).hom x₀, ?_⟩
    intro hr0
    have hcomm := hHom.comm 0
    have hdnext : dNext 0 hHom.hom = rationalComplex.d 0 (-1) ≫ hHom.hom (-1) 0 :=
      dNext_eq hHom.hom (show (ComplexShape.down ℤ).Rel 0 (-1) by change (-1 : ℤ) + 1 = 0; omega)
    have hprev : prevD 0 hHom.hom = hHom.hom 0 1 ≫ rationalComplex.d 1 0 :=
      prevD_eq hHom.hom (show (ComplexShape.down ℤ).Rel 1 0 from rfl)
    rw [hdnext, hprev] at hcomm
    have hval := congrArg (fun g : rationalComplex.X 0 ⟶ rationalComplex.X 0 =>
      (g.hom x₀).1 ⟨rfl⟩) hcomm
    have hdx0 : (rationalComplex.d 0 (-1)).hom x₀ = 0 := by
      change (dQ 0 (-1)).hom x₀ = 0
      simp only [dQ, ComplexShape.down_Rel, show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte,
        ModuleCat.hom_ofHom]
      ext h <;> simp [dQStep, x₀]
    have hd1 : ∀ y : rationalComplex.X 1, ((rationalComplex.d 1 0).hom y).1 ⟨rfl⟩ = 0 := by
      intro y
      change ((dQ 1 0).hom y).1 ⟨rfl⟩ = 0
      simp [dQ, dQStep]
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_add, ModuleCat.hom_comp,
      LinearMap.add_apply, LinearMap.comp_apply, hdx0, map_zero, hr0] at hval
    have hprev0 : (((rationalComplex.d 1 0).hom ((hHom.hom 0 1).hom x₀)).1 ⟨rfl⟩) = 0 :=
      hd1 ((hHom.hom 0 1).hom x₀)
    have hlhs : ((rationalEndo.f 0).hom x₀).1 ⟨rfl⟩ = 1 := rfl
    rw [zero_add, add_zero, hlhs, hprev0] at hval
    norm_num at hval
  · intro n hn
    exact hSub n (rationalComplex_bounded n hn)
  · intro n
    exact hFin n (rationalComplex_finite n)

end RationalFieldWitness

/-! ### Boundary / negative control over `ℤ` -/

section BoundaryControl

/-- Over `ℤ`, multiplication by `2` has no linear inner inverse and the complex `ℤ —2→ ℤ`
admits no additive homotopy retract onto any zero-differential complex. -/
example :
    (¬ ∃ s : ℤ →ₗ[ℤ] ℤ, ∀ x : ℤ, 2 * s (2 * x) = 2 * x) ∧
    (∀ {C L : Type} [AddCommGroup C] [AddCommGroup L]
      (d₁ : C →+ ℤ) (j : L →+ ℤ) (p : ℤ →+ L) (h₀ : ℤ →+ ℤ) (h₁ : ℤ →+ C),
      (∀ z, 2 * d₁ z = 0) → (∀ t, 2 * j t = 0) →
      (∀ x : ℤ, x - j (p x) = d₁ (h₁ x) + h₀ (2 * x)) → False) :=
  ⟨no_innerInverse_twice, fun d₁ j p h₀ h₁ sq dj H =>
    no_zeroDifferential_homotopyRetract_twice d₁ j p h₀ h₁ sq dj H⟩

end BoundaryControl

end HigherToposTheory.Examples.SplitHomotopyIdempotents
