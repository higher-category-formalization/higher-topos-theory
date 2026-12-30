module

public import HigherToposTheory.Chapter4.ChainComplexMappingGroups
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
public import Mathlib.Algebra.Category.Grp.Adjunctions

/-!
# Strict Alexander–Whitney composition of Dold–Kan chain-complex mapping spaces (HTT 4.4.5.1 input)

Constructs the joint simplicial composition on the Dold–Kan chain-complex mapping simplicial sets
`mappingSimplicialSet C D` from `HigherToposTheory.ChainComplexMappingGroups`, equips chain
complexes and bounded finite-free `R`-module chain complexes with their locally Kan
`SSet`-enrichment, and obtains the associated quasicategory coherent nerve
(prerequisite for [HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321),
April 9, 2017, printed p. 303; Hub `#4095`, building on `#4068` / Book `#1899` and the checked
ordinal-cut and signed-boundary kernels of `@Yonoha` on Hub `#4095`):

1. **Graded composition on good truncations (`truncatedHomToCochain`, `truncatedHomMul`,
   `truncatedHomMulCast`, `truncatedHom_d_mulCast_succ_succ`)**:
   embeds each degree `(truncatedHomChainComplex C D).X p` injectively into degree-`(-p)` cochains
   of `homCochainComplex C D`, defines `m(g, f) ∈ T(C, E)_{p + q}` for `g ∈ T(D, E)_p` and
   `f ∈ T(C, D)_q` via `Cochain.comp` of `f` followed by `g` (using `Cocycle.comp` in degree `0`),
   and proves bilinearity, the signed Leibniz rule `d m(g, f) = m(dg, f) + (-1)^p m(g, df)`
   directly from `HomComplex.δ_comp`, strict graded associativity, two-sided unitality, and exact
   agreement with `truncatedHomPrecomp` / `truncatedHomPostcomp`.
2. **Simplex-chain representation of `Γ(T(C, D))` (`freeStdSimplex`, `simplexNormalizedHomEquiv`,
   `simplexUnnormalizedChainMapEquiv`, `oneReadout`)**:
   identifies `n`-simplices `x ∈ A(C, D)_n` via `AddCommGrpCat.adj`, `SSet.yonedaEquiv`, and the
   Dold–Kan equivalence counit `doldKanCounitIso C D` with chain maps `u_x : N[ℤ[Δ^n]] ⟶ T(C, D)`
   and, via `PInftyToNormalizedMooreComplex`, `inclusionOfMooreComplexMap`, and
   `degeneraciesVanish_iff_QInfty_f_comp`, bijectively with degeneracy-vanishing chain maps
   `a_x : K[ℤ[Δ^n]] ⟶ T(C, D)`, naturally in all ordinal parameter morphisms `⦋m⦌ ⟶ ⦋n⦌`.
3. **Strict Alexander–Whitney joint simplicial composition (`awChainMap`,
   `mappingSimplicialSetCompSimplex`, `mappingSimplicialSetOuterComp`,
   `mappingSimplicialSetComp`)**:
   for `y ∈ A(D, E)_n` and `x ∈ A(C, D)_n`, sends each generator `v : ⦋r⦌ ⟶ ⦋n⦌` to
   `∑_{i = 0}^r m(a_y(front_i ≫ v), a_x(back_i ≫ v))` with the outer factor `y` on the front
   segment and the inner factor `x` on the back segment; verifies `d b = b ∂` (adjacent-cut overlap
   cancellation), vanishing on degenerate generators (`PInfty ≫ b = b`), naturality in all ordinal
   parameter maps, strict associativity, degree-`0` compatibility with `vertexAddEquivHom`, and
   exact agreement in all degrees with `mappingSimplicialSetPrecomp` and
   `mappingSimplicialSetPostcomp` on constant simplices of chain maps.
4. **Locally Kan `SSet`-enriched category and coherent nerve (`chainComplexSimplicialCategory`,
   `BoundedFiniteFreeChainComplex.simplicialCategory`,
   `BoundedFiniteFreeChainComplex.coherentNerve`,
   `BoundedFiniteFreeChainComplex.quasicategory_coherentNerve`)**:
   packages the forward-order swapped cartesian enrichment map into a `SimplicialCategory`
   (`EnrichedOrdinaryCategory SSet`) structure whose hom objects are Kan complexes, so its
   simplicial (homotopy coherent) nerve is a `Quasicategory`.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory Opposite Preadditive
open HigherToposTheory.ChainComplexMappingGroups
open scoped Simplicial BigOperators

universe v u

namespace HigherToposTheory.ChainComplexMappingComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Graded composition `m(g, f) ∈ T(C, E)_{p + q}` and signed Leibniz differential -/

section GradedComposition

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- Canonical monomorphism `(truncatedHomChainComplex C D).X p ⟶ (homCochainComplex C D).X (-p)`
realizing degree `0` via `truncatedHomZeroIsoCocycle` followed by cocycle inclusion, and degree
`n + 1` via `truncatedHomSuccIsoCochain`. -/
def truncatedHomToCochainHom (C D : ChainComplex V ℤ) :
    ∀ p : ℕ, (truncatedHomChainComplex C D).X p ⟶ (homCochainComplex C D).X (-(p : ℤ))
  | 0 =>
      (truncatedHomZeroIsoCocycle C D).hom ≫
        AddCommGrpCat.ofHom
          (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
            (negToCochain C) (negToCochain D) 0)
  | n + 1 => (truncatedHomSuccIsoCochain C D n).hom

/-- Underlying degree-`(-p)` cochain of an element in `(truncatedHomChainComplex C D).X p`. -/
abbrev truncatedHomToCochain (C D : ChainComplex V ℤ) (p : ℕ)
    (x : (truncatedHomChainComplex C D).X p) :
    CochainComplex.HomComplex.Cochain (negToCochain C) (negToCochain D) (-(p : ℤ)) :=
  (truncatedHomToCochainHom C D p).hom x

theorem truncatedHomToCochain_injective (C D : ChainComplex V ℤ) (p : ℕ) :
    Function.Injective (truncatedHomToCochain C D p) := by
  cases p with
  | zero =>
    intro x₁ x₂ h
    have hCoc :
        (truncatedHomZeroIsoCocycle C D).hom.hom x₁ =
          (truncatedHomZeroIsoCocycle C D).hom.hom x₂ :=
      CochainComplex.HomComplex.Cocycle.ext h
    exact (addEquivOfAddCommGrpIso (truncatedHomZeroIsoCocycle C D)).injective hCoc
  | succ n =>
    exact (addEquivOfAddCommGrpIso (truncatedHomSuccIsoCochain C D n)).injective

@[simp]
theorem truncatedHomToCochain_zero (C D : ChainComplex V ℤ) (p : ℕ) :
    truncatedHomToCochain C D p 0 = 0 :=
  map_zero (truncatedHomToCochainHom C D p).hom

@[simp]
theorem truncatedHomToCochain_add (C D : ChainComplex V ℤ) (p : ℕ)
    (x y : (truncatedHomChainComplex C D).X p) :
    truncatedHomToCochain C D p (x + y) =
      truncatedHomToCochain C D p x + truncatedHomToCochain C D p y :=
  map_add (truncatedHomToCochainHom C D p).hom x y

@[simp]
theorem truncatedHomToCochain_neg (C D : ChainComplex V ℤ) (p : ℕ)
    (x : (truncatedHomChainComplex C D).X p) :
    truncatedHomToCochain C D p (-x) = -truncatedHomToCochain C D p x :=
  map_neg (truncatedHomToCochainHom C D p).hom x

@[simp]
theorem truncatedHomToCochain_sub (C D : ChainComplex V ℤ) (p : ℕ)
    (x y : (truncatedHomChainComplex C D).X p) :
    truncatedHomToCochain C D p (x - y) =
      truncatedHomToCochain C D p x - truncatedHomToCochain C D p y :=
  map_sub (truncatedHomToCochainHom C D p).hom x y

@[simp]
theorem truncatedHomToCochain_zsmul (C D : ChainComplex V ℤ) (p : ℕ) (k : ℤ)
    (x : (truncatedHomChainComplex C D).X p) :
    truncatedHomToCochain C D p (k • x) = k • truncatedHomToCochain C D p x :=
  map_zsmul (truncatedHomToCochainHom C D p).hom k x

/-- Every differential `(n + 1) → n` of `truncatedHomChainComplex C D` intertwines
`truncatedHomToCochainHom` with the differential `-(n + 1) → -n` of `homCochainComplex C D`. -/
theorem truncatedHom_d_toCochainHom (C D : ChainComplex V ℤ) (n : ℕ) :
    (truncatedHomChainComplex C D).d (n + 1) n ≫ truncatedHomToCochainHom C D n =
      truncatedHomToCochainHom C D (n + 1) ≫
        (homCochainComplex C D).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) := by
  cases n with
  | zero =>
    dsimp only [truncatedHomToCochainHom]
    rw [← cancel_epi (truncatedHomSuccIsoCochain C D 0).inv, Iso.inv_hom_id_assoc]
    exact truncatedHom_d_one_zero_toCochain C D
  | succ m =>
    dsimp only [truncatedHomToCochainHom]
    rw [← cancel_epi (truncatedHomSuccIsoCochain C D (m + 1)).inv, Iso.inv_hom_id_assoc]
    exact truncatedHom_d_succ_succ C D m

/-- Elementwise comparison of `(truncatedHomChainComplex C D).d (n + 1) n` with
`HomComplex.δ (-(n + 1)) (-n)`. -/
theorem truncatedHomToCochain_d (C D : ChainComplex V ℤ) (n : ℕ)
    (x : (truncatedHomChainComplex C D).X (n + 1)) :
    truncatedHomToCochain C D n (((truncatedHomChainComplex C D).d (n + 1) n).hom x) =
      CochainComplex.HomComplex.δ (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))
        (truncatedHomToCochain C D (n + 1) x) :=
  ConcreteCategory.congr_hom (truncatedHom_d_toCochainHom C D n) x

/-- Degree-zero elements of `truncatedHomChainComplex C D` map to `0`-cocycles, hence have
vanishing coboundary `HomComplex.δ 0 1`. -/
@[simp]
theorem delta_truncatedHomToCochain_zero (C D : ChainComplex V ℤ)
    (x : (truncatedHomChainComplex C D).X 0) :
    CochainComplex.HomComplex.δ 0 1 (truncatedHomToCochain C D 0 x) = 0 :=
  CochainComplex.HomComplex.Cocycle.δ_eq_zero
    ((truncatedHomZeroIsoCocycle C D).hom.hom x) 1

/-- Degree-zero element of `truncatedHomChainComplex C D` associated to a chain map `φ : C ⟶ D`. -/
def truncatedHomOfHom {C D : ChainComplex V ℤ} (φ : C ⟶ D) :
    (truncatedHomChainComplex C D).X 0 :=
  (truncatedHomZeroIsoCocycle C D).inv.hom
    (CochainComplex.HomComplex.Cocycle.ofHom (negToCochainMap φ))

/-- Degree-zero identity element in `(truncatedHomChainComplex C C).X 0`. -/
abbrev truncatedHomId (C : ChainComplex V ℤ) : (truncatedHomChainComplex C C).X 0 :=
  truncatedHomOfHom (𝟙 C)

@[simp]
theorem truncatedHomToCochain_ofHom {C D : ChainComplex V ℤ} (φ : C ⟶ D) :
    truncatedHomToCochain C D 0 (truncatedHomOfHom φ) =
      CochainComplex.HomComplex.Cochain.ofHom (negToCochainMap φ) := by
  dsimp only [truncatedHomToCochain, truncatedHomToCochainHom, truncatedHomOfHom]
  have hInv :
      (truncatedHomZeroIsoCocycle C D).hom.hom
        ((truncatedHomZeroIsoCocycle C D).inv.hom
          (CochainComplex.HomComplex.Cocycle.ofHom (negToCochainMap φ))) =
      CochainComplex.HomComplex.Cocycle.ofHom (negToCochainMap φ) :=
    ConcreteCategory.congr_hom (truncatedHomZeroIsoCocycle C D).inv_hom_id _
  change CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
      (negToCochain C) (negToCochain D) 0
      ((truncatedHomZeroIsoCocycle C D).hom.hom
        ((truncatedHomZeroIsoCocycle C D).inv.hom
          (CochainComplex.HomComplex.Cocycle.ofHom (negToCochainMap φ)))) = _
  rw [hInv]
  exact CochainComplex.HomComplex.Cocycle.ofHom_coe (negToCochainMap φ)

/-- Graded composition `m(g, f) ∈ (truncatedHomChainComplex C E).X (p + q)` for
`g ∈ (truncatedHomChainComplex D E).X p` and `f ∈ (truncatedHomChainComplex C D).X q`,
defined via `Cochain.comp` of `f` followed by `g` (`Cocycle.comp` when `p = q = 0`). -/
def truncatedHomMul {C D E : ChainComplex V ℤ} :
    ∀ {p q : ℕ},
      (truncatedHomChainComplex D E).X p →
      (truncatedHomChainComplex C D).X q →
      (truncatedHomChainComplex C E).X (p + q)
  | 0, 0, g, f =>
      (truncatedHomZeroIsoCocycle C E).inv.hom
        (((truncatedHomZeroIsoCocycle C D).hom.hom f).comp
          ((truncatedHomZeroIsoCocycle D E).hom.hom g) (zero_add 0))
  | p + 1, 0, g, f =>
      (truncatedHomSuccIsoCochain C E p).inv.hom
        ((truncatedHomToCochain C D 0 f).comp
          (truncatedHomToCochain D E (p + 1) g) (zero_add _))
  | p, q + 1, g, f =>
      (truncatedHomSuccIsoCochain C E (p + q)).inv.hom
        ((truncatedHomToCochain C D (q + 1) f).comp
          (truncatedHomToCochain D E p g) (by push_cast; omega))

/-- Cochain readout of `truncatedHomMul g f`: uniformly `(toCochain f).comp (toCochain g)` across
all degree pairs `(p, q)`. -/
@[simp]
theorem truncatedHomToCochain_mul {C D E : ChainComplex V ℤ} {p q : ℕ}
    (g : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomToCochain C E (p + q) (truncatedHomMul g f) =
      (truncatedHomToCochain C D q f).comp (truncatedHomToCochain D E p g)
        (by push_cast; omega) := by
  cases q with
  | zero =>
    cases p with
    | zero =>
      exact congrArg
        (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
          (negToCochain C) (negToCochain E) 0)
        ((addEquivOfAddCommGrpIso (truncatedHomZeroIsoCocycle C E)).right_inv
          (((truncatedHomZeroIsoCocycle C D).hom.hom f).comp
            ((truncatedHomZeroIsoCocycle D E).hom.hom g) (zero_add 0)))
    | succ p =>
      exact (addEquivOfAddCommGrpIso (truncatedHomSuccIsoCochain C E p)).right_inv _
  | succ q =>
    cases p with
    | zero =>
      exact (addEquivOfAddCommGrpIso (truncatedHomSuccIsoCochain C E (0 + q))).right_inv _
    | succ p =>
      exact (addEquivOfAddCommGrpIso (truncatedHomSuccIsoCochain C E (p + 1 + q))).right_inv _

/-- Degree-transported graded composition `m(g, f) ∈ (truncatedHomChainComplex C E).X r` along an
arithmetic degree equality `hpq : p + q = r`. -/
def truncatedHomMulCast {C D E : ChainComplex V ℤ} {p q r : ℕ} (hpq : p + q = r)
    (g : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q) :
    (truncatedHomChainComplex C E).X r :=
  (eqToHom (congrArg (truncatedHomChainComplex C E).X hpq)).hom (truncatedHomMul g f)

@[simp]
theorem truncatedHomMulCast_rfl {C D E : ChainComplex V ℤ} {p q : ℕ}
    (g : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast rfl g f = truncatedHomMul g f :=
  rfl

@[simp]
theorem truncatedHomToCochain_mulCast {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : p + q = r)
    (g : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomToCochain C E r (truncatedHomMulCast hpq g f) =
      (truncatedHomToCochain C D q f).comp (truncatedHomToCochain D E p g)
        (by subst hpq; push_cast; omega) := by
  subst hpq
  exact truncatedHomToCochain_mul g f

@[simp]
theorem truncatedHomMulCast_zero_left {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : p + q = r) (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast hpq (0 : (truncatedHomChainComplex D E).X p) f = 0 := by
  apply truncatedHomToCochain_injective C E r
  simp

@[simp]
theorem truncatedHomMulCast_zero_right {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : p + q = r) (g : (truncatedHomChainComplex D E).X p) :
    truncatedHomMulCast hpq g (0 : (truncatedHomChainComplex C D).X q) = 0 := by
  apply truncatedHomToCochain_injective C E r
  simp

theorem truncatedHomMulCast_add_left {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : p + q = r)
    (g₁ g₂ : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast hpq (g₁ + g₂) f =
      truncatedHomMulCast hpq g₁ f + truncatedHomMulCast hpq g₂ f := by
  apply truncatedHomToCochain_injective C E r
  simp [CochainComplex.HomComplex.Cochain.comp_add]

theorem truncatedHomMulCast_add_right {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : p + q = r)
    (g : (truncatedHomChainComplex D E).X p)
    (f₁ f₂ : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast hpq g (f₁ + f₂) =
      truncatedHomMulCast hpq g f₁ + truncatedHomMulCast hpq g f₂ := by
  apply truncatedHomToCochain_injective C E r
  simp [CochainComplex.HomComplex.Cochain.add_comp]

theorem truncatedHomMulCast_zsmul_left {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : p + q = r) (k : ℤ)
    (g : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast hpq (k • g) f = k • truncatedHomMulCast hpq g f := by
  let hom : (truncatedHomChainComplex D E).X p →+ (truncatedHomChainComplex C E).X r :=
    { toFun := fun g' ↦ truncatedHomMulCast hpq g' f
      map_zero' := truncatedHomMulCast_zero_left hpq f
      map_add' := fun g₁ g₂ ↦ truncatedHomMulCast_add_left hpq g₁ g₂ f }
  exact map_zsmul hom k g

theorem truncatedHomMulCast_zsmul_right {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : p + q = r) (k : ℤ)
    (g : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast hpq g (k • f) = k • truncatedHomMulCast hpq g f := by
  let hom : (truncatedHomChainComplex C D).X q →+ (truncatedHomChainComplex C E).X r :=
    { toFun := fun f' ↦ truncatedHomMulCast hpq g f'
      map_zero' := truncatedHomMulCast_zero_right hpq g
      map_add' := fun f₁ f₂ ↦ truncatedHomMulCast_add_right hpq g f₁ f₂ }
  exact map_zsmul hom k f

/-- Bilinear `AddMonoidHom` packaging of `truncatedHomMulCast`. -/
def truncatedHomMulCastHom (C D E : ChainComplex V ℤ) {p q r : ℕ} (hpq : p + q = r) :
    (truncatedHomChainComplex D E).X p →+
      (truncatedHomChainComplex C D).X q →+
      (truncatedHomChainComplex C E).X r where
  toFun g :=
    { toFun := fun f ↦ truncatedHomMulCast hpq g f
      map_zero' := truncatedHomMulCast_zero_right hpq g
      map_add' := fun f₁ f₂ ↦ truncatedHomMulCast_add_right hpq g f₁ f₂ }
  map_zero' := by
    ext f
    exact truncatedHomMulCast_zero_left hpq f
  map_add' g₁ g₂ := by
    ext f
    exact truncatedHomMulCast_add_left hpq g₁ g₂ f

/-- Bilinear `AddMonoidHom` packaging of `truncatedHomMul`. -/
abbrev truncatedHomMulHom (C D E : ChainComplex V ℤ) (p q : ℕ) :
    (truncatedHomChainComplex D E).X p →+
      (truncatedHomChainComplex C D).X q →+
      (truncatedHomChainComplex C E).X (p + q) :=
  truncatedHomMulCastHom C D E rfl

/-- Strict graded associativity of `truncatedHomMulCast`: `m(m(h, g), f) = m(h, m(g, f))`. -/
theorem truncatedHomMulCast_assoc {C D E W : ChainComplex V ℤ}
    {p q s pq qs r : ℕ} (hpq : p + q = pq) (hqs : q + s = qs)
    (hr₁ : pq + s = r) (hr₂ : p + qs = r)
    (h : (truncatedHomChainComplex E W).X p)
    (g : (truncatedHomChainComplex D E).X q)
    (f : (truncatedHomChainComplex C D).X s) :
    truncatedHomMulCast hr₁ (truncatedHomMulCast hpq h g) f =
      truncatedHomMulCast hr₂ h (truncatedHomMulCast hqs g f) := by
  apply truncatedHomToCochain_injective C W r
  simp only [truncatedHomToCochain_mulCast]
  exact (CochainComplex.HomComplex.Cochain.comp_assoc _ _ _ _ _
    (by omega)).symm

/-- Strict graded associativity of `truncatedHomMul` transported along `Nat.add_assoc`. -/
theorem truncatedHomMul_assoc {C D E W : ChainComplex V ℤ} {p q s : ℕ}
    (h : (truncatedHomChainComplex E W).X p)
    (g : (truncatedHomChainComplex D E).X q)
    (f : (truncatedHomChainComplex C D).X s) :
    (eqToHom (congrArg (truncatedHomChainComplex C W).X (Nat.add_assoc p q s))).hom
        (truncatedHomMul (truncatedHomMul h g) f) =
      truncatedHomMul h (truncatedHomMul g f) :=
  truncatedHomMulCast_assoc rfl rfl (Nat.add_assoc p q s) rfl h g f

/-- Compatibility of `truncatedHomOfHom` with chain-map composition. -/
@[simp]
theorem truncatedHomMul_ofHom {C D E : ChainComplex V ℤ} (ψ : D ⟶ E) (φ : C ⟶ D) :
    truncatedHomMul (truncatedHomOfHom ψ) (truncatedHomOfHom φ) =
      truncatedHomOfHom (φ ≫ ψ) := by
  apply truncatedHomToCochain_injective C E (0 + 0)
  rw [truncatedHomToCochain_mul, truncatedHomToCochain_ofHom, truncatedHomToCochain_ofHom]
  change _ = truncatedHomToCochain C E 0 (truncatedHomOfHom (φ ≫ ψ))
  rw [truncatedHomToCochain_ofHom, negToCochainMap_comp,
    CochainComplex.HomComplex.Cochain.ofHom_comp]

/-- Strict right unitality of `truncatedHomMul` (definitionally in degree `p + 0 = p`). -/
@[simp]
theorem truncatedHomMul_id_right {C D : ChainComplex V ℤ} {p : ℕ}
    (g : (truncatedHomChainComplex C D).X p) :
    truncatedHomMul g (truncatedHomId C) = g := by
  apply truncatedHomToCochain_injective C D (p + 0)
  rw [truncatedHomToCochain_mul, truncatedHomToCochain_ofHom, negToCochainMap_id,
    CochainComplex.HomComplex.Cochain.id_comp]
  rfl

/-- Strict left unitality of `truncatedHomMulCast`. -/
@[simp]
theorem truncatedHomMulCast_id_left {C D : ChainComplex V ℤ} {q : ℕ}
    (hq : 0 + q = q) (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast hq (truncatedHomId D) f = f := by
  apply truncatedHomToCochain_injective C D q
  rw [truncatedHomToCochain_mulCast, truncatedHomToCochain_ofHom, negToCochainMap_id,
    CochainComplex.HomComplex.Cochain.comp_id]

/-- Strict right unitality of `truncatedHomMulCast`. -/
@[simp]
theorem truncatedHomMulCast_id_right {C D : ChainComplex V ℤ} {p : ℕ}
    (hp : p + 0 = p) (g : (truncatedHomChainComplex C D).X p) :
    truncatedHomMulCast hp g (truncatedHomId C) = g :=
  truncatedHomMul_id_right g

/-- Agreement of `truncatedHomMul _ (truncatedHomOfHom φ)` with `truncatedHomPrecomp φ D` in every
degree `p : ℕ`. -/
theorem truncatedHomMulCast_ofHom_right_eq_precomp {C' C D : ChainComplex V ℤ}
    (φ : C' ⟶ C) {p : ℕ} (hp : p + 0 = p)
    (g : (truncatedHomChainComplex C D).X p) :
    truncatedHomMulCast hp g (truncatedHomOfHom φ) =
      ((truncatedHomPrecomp φ D).f p).hom g := by
  apply truncatedHomToCochain_injective C' D p
  rw [truncatedHomToCochain_mulCast, truncatedHomToCochain_ofHom]
  cases p with
  | zero =>
    have hTrunc :
        (truncatedHomPrecomp φ D).f 0 ≫ truncatedHomToCochainHom C' D 0 =
          truncatedHomToCochainHom C D 0 ≫ (homCochainPrecomp φ D).f 0 := by
      dsimp only [truncatedHomToCochainHom, truncatedHomZeroIsoCocycle, Iso.trans_hom,
        truncatedHomPrecomp]
      simp only [assoc, cyclesZeroIsoCocycle_hom_toCochain]
      rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (homCochainPrecomp φ D)
        ComplexShape.embeddingDownNat boundaryLE_embeddingDownNat_zero (i' := 0) (by simp)]
      simp only [assoc, Iso.inv_hom_id_assoc, HomologicalComplex.cyclesMap_i]
    exact (ConcreteCategory.congr_hom hTrunc g).symm
  | succ n =>
    have hTrunc :
        (truncatedHomPrecomp φ D).f (n + 1) ≫ truncatedHomToCochainHom C' D (n + 1) =
          truncatedHomToCochainHom C D (n + 1) ≫
            (homCochainPrecomp φ D).f (-((n + 1 : ℕ) : ℤ)) := by
      dsimp only [truncatedHomToCochainHom, truncatedHomSuccIsoCochain, truncatedHomPrecomp]
      rw [HomologicalComplex.truncLE'Map_f_eq (homCochainPrecomp φ D)
        ComplexShape.embeddingDownNat (not_boundaryLE_embeddingDownNat_succ n)
        (i' := -((n + 1 : ℕ) : ℤ)) (by simp [ComplexShape.embeddingDownNat])]
      simp only [assoc, Iso.inv_hom_id, comp_id]
    exact (ConcreteCategory.congr_hom hTrunc g).symm

/-- Agreement of `truncatedHomMulCast _ (truncatedHomOfHom ψ) _` with `truncatedHomPostcomp C ψ` in
every degree `q : ℕ`. -/
theorem truncatedHomMulCast_ofHom_left_eq_postcomp (C : ChainComplex V ℤ)
    {D D' : ChainComplex V ℤ} (ψ : D ⟶ D') {q : ℕ} (hq : 0 + q = q)
    (f : (truncatedHomChainComplex C D).X q) :
    truncatedHomMulCast hq (truncatedHomOfHom ψ) f =
      ((truncatedHomPostcomp C ψ).f q).hom f := by
  apply truncatedHomToCochain_injective C D' q
  rw [truncatedHomToCochain_mulCast, truncatedHomToCochain_ofHom]
  cases q with
  | zero =>
    have hTrunc :
        (truncatedHomPostcomp C ψ).f 0 ≫ truncatedHomToCochainHom C D' 0 =
          truncatedHomToCochainHom C D 0 ≫ (homCochainPostcomp C ψ).f 0 := by
      dsimp only [truncatedHomToCochainHom, truncatedHomZeroIsoCocycle, Iso.trans_hom,
        truncatedHomPostcomp]
      simp only [assoc, cyclesZeroIsoCocycle_hom_toCochain]
      rw [HomologicalComplex.truncLE'Map_f_eq_cyclesMap (homCochainPostcomp C ψ)
        ComplexShape.embeddingDownNat boundaryLE_embeddingDownNat_zero (i' := 0) (by simp)]
      simp only [assoc, Iso.inv_hom_id_assoc, HomologicalComplex.cyclesMap_i]
    exact (ConcreteCategory.congr_hom hTrunc f).symm
  | succ n =>
    have hTrunc :
        (truncatedHomPostcomp C ψ).f (n + 1) ≫ truncatedHomToCochainHom C D' (n + 1) =
          truncatedHomToCochainHom C D (n + 1) ≫
            (homCochainPostcomp C ψ).f (-((n + 1 : ℕ) : ℤ)) := by
      dsimp only [truncatedHomToCochainHom, truncatedHomSuccIsoCochain, truncatedHomPostcomp]
      rw [HomologicalComplex.truncLE'Map_f_eq (homCochainPostcomp C ψ)
        ComplexShape.embeddingDownNat (not_boundaryLE_embeddingDownNat_succ n)
        (i' := -((n + 1 : ℕ) : ℤ)) (by simp [ComplexShape.embeddingDownNat])]
      simp only [assoc, Iso.inv_hom_id, comp_id]
    exact (ConcreteCategory.congr_hom hTrunc f).symm

private theorem negOnePow_neg_nat_smul {A : Type*} [AddCommGroup A] (p : ℕ) (a : A) :
    (-(p : ℤ)).negOnePow • a = (-1 : ℤ) ^ p • a := by
  rw [Int.negOnePow_neg, Units.smul_def]
  refine congrArg (· • a) ?_
  induction p with
  | zero => rfl
  | succ p ih =>
    push_cast
    rw [Int.negOnePow_succ, Units.val_neg, ih, pow_succ, mul_neg_one]

/-- **Signed Leibniz differential (both factors in positive degree)**:
`d m(g, f) = m(dg, f) + (-1)^(p + 1) • m(g, df)` for `g ∈ T(D, E)_{p + 1}` and
`f ∈ T(C, D)_{q + 1}`. -/
theorem truncatedHom_d_mulCast_succ_succ {C D E : ChainComplex V ℤ} {p q r : ℕ}
    (hpq : (p + 1) + (q + 1) = r + 1)
    (g : (truncatedHomChainComplex D E).X (p + 1))
    (f : (truncatedHomChainComplex C D).X (q + 1)) :
    (((truncatedHomChainComplex C E).d (r + 1) r).hom (truncatedHomMulCast hpq g f)) =
      truncatedHomMulCast (by omega)
          (((truncatedHomChainComplex D E).d (p + 1) p).hom g) f +
        (-1 : ℤ) ^ (p + 1) •
          truncatedHomMulCast (by omega) g
            (((truncatedHomChainComplex C D).d (q + 1) q).hom f) := by
  apply truncatedHomToCochain_injective C E r
  rw [truncatedHomToCochain_d, truncatedHomToCochain_mulCast,
    truncatedHomToCochain_add, truncatedHomToCochain_mulCast,
    truncatedHomToCochain_zsmul, truncatedHomToCochain_mulCast,
    truncatedHomToCochain_d, truncatedHomToCochain_d]
  rw [CochainComplex.HomComplex.δ_comp
    (truncatedHomToCochain C D (q + 1) f)
    (truncatedHomToCochain D E (p + 1) g)
    (by push_cast; omega)
    (-(q : ℤ)) (-(p : ℤ)) (-(r : ℤ))
    (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)]
  rw [negOnePow_neg_nat_smul (p + 1)]

/-- **Signed Leibniz differential (`q = 0`, inner factor a `0`-cocycle)**:
`d m(g, f) = m(dg, f)` for `g ∈ T(D, E)_{p + 1}` and `f ∈ T(C, D)_0`. -/
theorem truncatedHom_d_mulCast_succ_zero {C D E : ChainComplex V ℤ} {p r : ℕ}
    (hp : (p + 1) + 0 = r + 1)
    (g : (truncatedHomChainComplex D E).X (p + 1))
    (f : (truncatedHomChainComplex C D).X 0) :
    (((truncatedHomChainComplex C E).d (r + 1) r).hom (truncatedHomMulCast hp g f)) =
      truncatedHomMulCast (by omega)
        (((truncatedHomChainComplex D E).d (p + 1) p).hom g) f := by
  apply truncatedHomToCochain_injective C E r
  rw [truncatedHomToCochain_d, truncatedHomToCochain_mulCast,
    truncatedHomToCochain_mulCast, truncatedHomToCochain_d]
  rw [CochainComplex.HomComplex.δ_comp
    (truncatedHomToCochain C D 0 f)
    (truncatedHomToCochain D E (p + 1) g)
    (by push_cast; omega)
    1 (-(p : ℤ)) (-(r : ℤ))
    (by push_cast; omega) (zero_add 1) (by push_cast; omega)]
  simp [delta_truncatedHomToCochain_zero]

/-- **Signed Leibniz differential (`p = 0`, outer factor a `0`-cocycle)**:
`d m(g, f) = m(g, df)` for `g ∈ T(D, E)_0` and `f ∈ T(C, D)_{q + 1}` (`(-1)^0 = 1`). -/
theorem truncatedHom_d_mulCast_zero_succ {C D E : ChainComplex V ℤ} {q r : ℕ}
    (hq : 0 + (q + 1) = r + 1)
    (g : (truncatedHomChainComplex D E).X 0)
    (f : (truncatedHomChainComplex C D).X (q + 1)) :
    (((truncatedHomChainComplex C E).d (r + 1) r).hom (truncatedHomMulCast hq g f)) =
      truncatedHomMulCast (by omega) g
        (((truncatedHomChainComplex C D).d (q + 1) q).hom f) := by
  apply truncatedHomToCochain_injective C E r
  rw [truncatedHomToCochain_d, truncatedHomToCochain_mulCast,
    truncatedHomToCochain_mulCast, truncatedHomToCochain_d]
  rw [CochainComplex.HomComplex.δ_comp
    (truncatedHomToCochain C D (q + 1) f)
    (truncatedHomToCochain D E 0 g)
    (by push_cast; omega)
    (-(q : ℤ)) 1 (-(r : ℤ))
    (by push_cast; omega) (by push_cast; omega) (zero_add 1)]
  simp [delta_truncatedHomToCochain_zero]

end GradedComposition

/-! ### Section 2: Simplex-chain representation of `A(C, D) = Γ(T(C, D))` -/

section SimplexChainRepresentation

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- `L_n = ℤ[Δ^n]`: the simplicial free abelian group on the standard `n`-simplex `Δ[n]` in
universe `v`. -/
def freeStdSimplex (n : ℕ) : SimplicialObject AddCommGrpCat.{v} :=
  (SSet.stdSimplex.{v}.obj ⦋n⦌) ⋙ AddCommGrpCat.free.{v}

/-- Functorial action `ℤ[Δ^m] ⟶ ℤ[Δ^n]` of an ordinal map `θ : ⦋m⦌ ⟶ ⦋n⦌`. -/
def freeStdSimplexMap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    freeStdSimplex.{v} m ⟶ freeStdSimplex.{v} n :=
  Functor.whiskerRight (SSet.stdSimplex.{v}.map θ) AddCommGrpCat.free.{v}

/-- The free generator `[v] ∈ (ℤ[Δ^n])_r` corresponding to an ordinal map `v : ⦋r⦌ ⟶ ⦋n⦌`. -/
def simplexGen {r n : ℕ} (v : ⦋r⦌ ⟶ ⦋n⦌) :
    (freeStdSimplex.{v} n).obj (op ⦋r⦌) :=
  FreeAbelianGroup.of (SSet.stdSimplex.objEquiv.{v}.symm v)

@[simp]
theorem freeStdSimplex_map_simplexGen {s r n : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (v : ⦋r⦌ ⟶ ⦋n⦌) :
    ((freeStdSimplex.{v} n).map α.op).hom (simplexGen v) = simplexGen (α ≫ v) := by
  dsimp only [freeStdSimplex, Functor.comp_map, AddCommGrpCat.free_map, simplexGen]
  change FreeAbelianGroup.map ((SSet.stdSimplex.{v}.obj ⦋n⦌).map α.op)
      (FreeAbelianGroup.of (SSet.stdSimplex.objEquiv.{v}.symm v)) = _
  rw [FreeAbelianGroup.map_of_apply]
  congr 1

@[simp]
theorem freeStdSimplexMap_app_simplexGen {r m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (v : ⦋r⦌ ⟶ ⦋m⦌) :
    ((freeStdSimplexMap.{v} θ).app (op ⦋r⦌)).hom (simplexGen v) = simplexGen (v ≫ θ) := by
  dsimp only [freeStdSimplexMap, Functor.whiskerRight_app, AddCommGrpCat.free_map, simplexGen]
  change FreeAbelianGroup.map ((SSet.stdSimplex.{v}.map θ).app (op ⦋r⦌))
      (FreeAbelianGroup.of (SSet.stdSimplex.objEquiv.{v}.symm v)) = _
  rw [FreeAbelianGroup.map_of_apply]
  congr 1

/-- Extensionality for morphisms out of `(freeStdSimplex n).obj (op ⦋r⦌)` on generators
`simplexGen v`. -/
theorem freeStdSimplex_obj_hom_ext {r n : ℕ} {A : AddCommGrpCat.{v}}
    {f g : (freeStdSimplex.{v} n).obj (op ⦋r⦌) ⟶ A}
    (h : ∀ v : ⦋r⦌ ⟶ ⦋n⦌, f.hom (simplexGen v) = g.hom (simplexGen v)) :
    f = g := by
  ext x
  refine FreeAbelianGroup.induction_on x (by simp) (fun α ↦ ?_) (fun α ih ↦ by simp [ih])
    (fun y₁ y₂ ih₁ ih₂ ↦ by simp [ih₁, ih₂])
  have hα : α = SSet.stdSimplex.objEquiv.{v}.symm (SSet.stdSimplex.objEquiv.{v} α) :=
    (SSet.stdSimplex.objEquiv.{v}.symm_apply_apply α).symm
  rw [hα]
  exact h (SSet.stdSimplex.objEquiv.{v} α)

/-- Alternating-face differential on a generator `simplexGen v` (`v : ⦋r + 1⦌ ⟶ ⦋n⦌`) in
`K[ℤ[Δ^n]]`. -/
theorem alternatingFace_d_simplexGen {r n : ℕ} (v : ⦋r + 1⦌ ⟶ ⦋n⦌) :
    (((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
        (freeStdSimplex.{v} n)).d (r + 1) r).hom (simplexGen v) =
      ∑ t : Fin (r + 2), (-1 : ℤ) ^ t.val • simplexGen (SimplexCategory.δ t ≫ v) := by
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d]
  dsimp only [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  have hSum :
      ∀ s : Finset (Fin (r + 2)),
        (s.sum fun i ↦ (-1 : ℤ) ^ (i : ℕ) • (freeStdSimplex.{v} n).δ i).hom (simplexGen v) =
          s.sum fun i ↦ ((-1 : ℤ) ^ (i : ℕ) • (freeStdSimplex.{v} n).δ i).hom (simplexGen v) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, AddCommGrpCat.hom_add, AddMonoidHom.add_apply, ih]
  refine (hSum Finset.univ).trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  change (-1 : ℤ) ^ t.val • (((freeStdSimplex.{v} n).map (SimplexCategory.δ t).op).hom
    (simplexGen v)) = _
  rw [freeStdSimplex_map_simplexGen]

/-- Simplicial abelian morphism `x̃ : ℤ[Δ^n] ⟶ X` corresponding to `x : X_n` via
`SSet.yonedaEquiv` and the free-forgetful adjunction `AddCommGrpCat.adj`. -/
def freeStdSimplexLift {X : SimplicialObject AddCommGrpCat.{v}} {n : ℕ}
    (x : X.obj (op ⦋n⦌)) : freeStdSimplex.{v} n ⟶ X where
  app Δ := AddCommGrpCat.ofHom
    (FreeAbelianGroup.lift fun α : (SSet.stdSimplex.{v}.obj ⦋n⦌).obj Δ ↦
      (X.map (SSet.stdSimplex.objEquiv.{v} α).op).hom x)
  naturality Δ₁ Δ₂ α := by
    refine freeStdSimplex_obj_hom_ext (r := Δ₁.unop.len) (n := n) fun v ↦ ?_
    change FreeAbelianGroup.lift _
        (((freeStdSimplex.{v} n).map α).hom (simplexGen (r := Δ₁.unop.len) v)) =
      (X.map α).hom
        (FreeAbelianGroup.lift _ (simplexGen (r := Δ₁.unop.len) v))
    rw [show α = α.unop.op from rfl, freeStdSimplex_map_simplexGen]
    dsimp only [simplexGen]
    rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, op_comp, X.map_comp]
    rfl

@[simp]
theorem freeStdSimplexLift_app_simplexGen {X : SimplicialObject AddCommGrpCat.{v}} {r n : ℕ}
    (x : X.obj (op ⦋n⦌)) (v : ⦋r⦌ ⟶ ⦋n⦌) :
    ((freeStdSimplexLift x).app (op ⦋r⦌)).hom (simplexGen v) = (X.map v.op).hom x :=
  (FreeAbelianGroup.lift_apply_of
    (fun α ↦ (X.map (SSet.stdSimplex.objEquiv.{v} α).op).hom x)
    (SSet.stdSimplex.objEquiv.{v}.symm v)).trans
    (congrArg (fun u : ⦋r⦌ ⟶ ⦋n⦌ ↦ (X.map u.op).hom x)
      (SSet.stdSimplex.objEquiv.{v}.apply_symm_apply v))

/-- Bijection `(ℤ[Δ^n] ⟶ X) ≃ X_n` combining `AddCommGrpCat.adj` and `SSet.yonedaEquiv`. -/
def freeStdSimplexHomEquiv (X : SimplicialObject AddCommGrpCat.{v}) (n : ℕ) :
    (freeStdSimplex.{v} n ⟶ X) ≃ (X.obj (op ⦋n⦌) : Type v) where
  toFun ψ := (ψ.app (op ⦋n⦌)).hom (simplexGen (𝟙 ⦋n⦌))
  invFun := freeStdSimplexLift
  left_inv ψ := by
    apply NatTrans.ext
    funext Δ
    refine freeStdSimplex_obj_hom_ext (r := Δ.unop.len) (n := n) fun v ↦ ?_
    rw [freeStdSimplexLift_app_simplexGen]
    have hv : simplexGen.{v} v =
        ((freeStdSimplex.{v} n).map v.op).hom (simplexGen (𝟙 ⦋n⦌)) := by
      rw [freeStdSimplex_map_simplexGen, comp_id]
    rw [hv]
    exact (ConcreteCategory.congr_hom (ψ.naturality v.op) (simplexGen (𝟙 ⦋n⦌))).symm
  right_inv x := by
    dsimp only
    rw [freeStdSimplexLift_app_simplexGen, op_id, X.map_id]
    rfl

theorem freeStdSimplexMap_comp_lift {X : SimplicialObject AddCommGrpCat.{v}} {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X.obj (op ⦋n⦌)) :
    freeStdSimplexMap.{v} θ ≫ freeStdSimplexLift x =
      freeStdSimplexLift ((X.map θ.op).hom x) := by
  apply (freeStdSimplexHomEquiv X m).injective
  change ((freeStdSimplexLift x).app (op ⦋m⦌)).hom
      (((freeStdSimplexMap.{v} θ).app (op ⦋m⦌)).hom (simplexGen (𝟙 ⦋m⦌))) =
    ((freeStdSimplexLift ((X.map θ.op).hom x)).app (op ⦋m⦌)).hom (simplexGen (𝟙 ⦋m⦌))
  rw [freeStdSimplexMap_app_simplexGen, id_comp,
    freeStdSimplexLift_app_simplexGen, freeStdSimplexLift_app_simplexGen,
    op_id, X.map_id]
  rfl

theorem freeStdSimplexLift_comp {X Y : SimplicialObject AddCommGrpCat.{v}} {n : ℕ}
    (x : X.obj (op ⦋n⦌)) (α : X ⟶ Y) :
    freeStdSimplexLift x ≫ α = freeStdSimplexLift ((α.app (op ⦋n⦌)).hom x) := by
  apply (freeStdSimplexHomEquiv Y n).injective
  change (α.app (op ⦋n⦌)).hom (((freeStdSimplexLift x).app (op ⦋n⦌)).hom (simplexGen (𝟙 ⦋n⦌))) =
    ((freeStdSimplexLift ((α.app (op ⦋n⦌)).hom x)).app (op ⦋n⦌)).hom (simplexGen (𝟙 ⦋n⦌))
  rw [freeStdSimplexLift_app_simplexGen, freeStdSimplexLift_app_simplexGen,
    op_id, X.map_id, Y.map_id]
  rfl

/-- Normalized simplex-chain representation `u_x : N[ℤ[Δ^n]] ⟶ T(C, D)` of a simplex
`x ∈ A(C, D)_n`, defined as `N(x̃) ≫ (doldKanCounitIso C D).hom`. -/
def simplexToNormalized {C D : ChainComplex V ℤ} {n : ℕ}
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    CategoryTheory.Abelian.DoldKan.N.obj (freeStdSimplex.{v} n) ⟶
      truncatedHomChainComplex C D :=
  CategoryTheory.Abelian.DoldKan.N.map (freeStdSimplexLift x) ≫
    (doldKanCounitIso C D).hom

/-- Equivalence `A(C, D)_n ≃ (N[ℤ[Δ^n]] ⟶ T(C, D))` combining `freeStdSimplexHomEquiv` with the
Dold–Kan adjunction `N ⊣ Γ` using `doldKanCounitIso C D`. -/
def simplexNormalizedHomEquiv (C D : ChainComplex V ℤ) (n : ℕ) :
    ((mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌) : Type v) ≃
      (CategoryTheory.Abelian.DoldKan.N.obj (freeStdSimplex.{v} n) ⟶
        truncatedHomChainComplex C D) :=
  (freeStdSimplexHomEquiv (mappingSimplicialAbelianGroup C D) n).symm.trans
    (CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction.homEquiv
      (freeStdSimplex.{v} n) (truncatedHomChainComplex C D)).symm

@[simp]
theorem simplexNormalizedHomEquiv_apply (C D : ChainComplex V ℤ) (n : ℕ)
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    simplexNormalizedHomEquiv C D n x = simplexToNormalized x :=
  rfl

/-- Naturality of `simplexToNormalized` in all ordinal parameter morphisms `θ : ⦋m⦌ ⟶ ⦋n⦌`. -/
theorem simplexToNormalized_map {C D : ChainComplex V ℤ} {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    simplexToNormalized (((mappingSimplicialAbelianGroup C D).map θ.op).hom x) =
      CategoryTheory.Abelian.DoldKan.N.map (freeStdSimplexMap.{v} θ) ≫
        simplexToNormalized x := by
  dsimp only [simplexToNormalized]
  rw [← freeStdSimplexMap_comp_lift, Functor.map_comp, assoc]

/-- Unnormalized simplex-chain representation `a_x = p ≫ u_x : K[ℤ[Δ^n]] ⟶ T(C, D)` obtained by
precomposing `simplexToNormalized x` with `PInftyToNormalizedMooreComplex`. -/
def simplexToUnnormalized {C D : ChainComplex V ℤ} {n : ℕ}
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
        (freeStdSimplex.{v} n) ⟶
      truncatedHomChainComplex C D :=
  AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex (freeStdSimplex.{v} n) ≫
    simplexToNormalized x

/-- `a_x = simplexToUnnormalized x` vanishes on all degeneracies in every degree `r`. -/
theorem degeneraciesVanish_simplexToUnnormalized {C D : ChainComplex V ℤ} {n : ℕ}
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) (r : ℕ) :
    AlgebraicTopology.DoldKan.DegeneraciesVanish
      (X := freeStdSimplex.{v} n) (n := r) ((simplexToUnnormalized x).f r) := by
  have hP : AlgebraicTopology.DoldKan.PInfty ≫ simplexToUnnormalized x =
      simplexToUnnormalized x := by
    dsimp only [simplexToUnnormalized]
    rw [← assoc, AlgebraicTopology.DoldKan.PInfty_comp_PInftyToNormalizedMooreComplex]
  have hPr : (AlgebraicTopology.DoldKan.PInfty (X := freeStdSimplex.{v} n)).f r ≫
      (simplexToUnnormalized x).f r = (simplexToUnnormalized x).f r :=
    HomologicalComplex.congr_hom hP r
  rw [← hPr]
  exact (AlgebraicTopology.DoldKan.degeneraciesVanishPInfty_f (freeStdSimplex.{v} n) r).comp _

/-- Every chain map `b : K[X] ⟶ T` whose components satisfy `DegeneraciesVanish` satisfies
`PInfty ≫ b = b` (`b P_∞ = b` in function composition order), proved via
`degeneraciesVanish_iff_QInfty_f_comp` and `PInfty + QInfty = 𝟙`. -/
theorem PInfty_comp_eq_self_of_degeneraciesVanish
    {X : SimplicialObject AddCommGrpCat.{v}}
    {T : ChainComplex AddCommGrpCat.{v} ℕ}
    (b : (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj X ⟶ T)
    (hb : ∀ r : ℕ, AlgebraicTopology.DoldKan.DegeneraciesVanish (X := X) (n := r) (b.f r)) :
    AlgebraicTopology.DoldKan.PInfty ≫ b = b := by
  apply HomologicalComplex.hom_ext
  intro r
  have hQ : (AlgebraicTopology.DoldKan.QInfty (X := X)).f r ≫ b.f r = 0 :=
    (AlgebraicTopology.DoldKan.degeneraciesVanish_iff_QInfty_f_comp
      (X := X) (n := r) (b.f r)).1 (hb r)
  have hPQ := AlgebraicTopology.DoldKan.PInfty_f_add_QInfty_f (X := X) r =≫ b.f r
  rw [add_comp, id_comp, hQ, add_zero] at hPQ
  exact hPQ

/-- Bijection between `n`-simplices `x ∈ A(C, D)_n` and degeneracy-vanishing chain maps
`b : K[ℤ[Δ^n]] ⟶ T(C, D)`, recovering the normalized chain map as
`inclusionOfMooreComplexMap _ ≫ b` whose unnormalized extension is literally `b`. -/
def simplexUnnormalizedChainMapEquiv (C D : ChainComplex V ℤ) (n : ℕ) :
    ((mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌) : Type v) ≃
      { b : (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
              (freeStdSimplex.{v} n) ⟶ truncatedHomChainComplex C D //
        ∀ r : ℕ, AlgebraicTopology.DoldKan.DegeneraciesVanish
          (X := freeStdSimplex.{v} n) (n := r) (b.f r) } where
  toFun x := ⟨simplexToUnnormalized x, degeneraciesVanish_simplexToUnnormalized x⟩
  invFun b :=
    (simplexNormalizedHomEquiv C D n).symm
      (AlgebraicTopology.inclusionOfMooreComplexMap (freeStdSimplex.{v} n) ≫ b.1)
  left_inv x := by
    apply (simplexNormalizedHomEquiv C D n).injective
    rw [Equiv.apply_symm_apply, simplexNormalizedHomEquiv_apply]
    dsimp only [simplexToUnnormalized]
    have hId :
        (AlgebraicTopology.inclusionOfMooreComplexMap (freeStdSimplex.{v} n) :
            CategoryTheory.Abelian.DoldKan.N.obj (freeStdSimplex.{v} n) ⟶ _) ≫
          AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex (freeStdSimplex.{v} n) =
        𝟙 (CategoryTheory.Abelian.DoldKan.N.obj (freeStdSimplex.{v} n)) :=
      (AlgebraicTopology.DoldKan.splitMonoInclusionOfMooreComplexMap (freeStdSimplex.{v} n)).id
    rw [← assoc, hId, id_comp]
  right_inv b := by
    apply Subtype.ext
    dsimp only [simplexToUnnormalized]
    have hNorm :
        simplexToNormalized ((simplexNormalizedHomEquiv C D n).symm
          (AlgebraicTopology.inclusionOfMooreComplexMap (freeStdSimplex.{v} n) ≫ b.1)) =
        AlgebraicTopology.inclusionOfMooreComplexMap (freeStdSimplex.{v} n) ≫ b.1 :=
      (simplexNormalizedHomEquiv C D n).apply_symm_apply _
    rw [hNorm, ← assoc,
      AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
    exact PInfty_comp_eq_self_of_degeneraciesVanish b.1 b.2

/-- Naturality of `simplexToUnnormalized` in all ordinal parameter morphisms `θ : ⦋m⦌ ⟶ ⦋n⦌`. -/
theorem simplexToUnnormalized_map {C D : ChainComplex V ℤ} {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    simplexToUnnormalized (((mappingSimplicialAbelianGroup C D).map θ.op).hom x) =
      (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).map
          (freeStdSimplexMap.{v} θ) ≫
        simplexToUnnormalized x := by
  dsimp only [simplexToUnnormalized]
  rw [simplexToNormalized_map]
  have hNat :
      AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex (freeStdSimplex.{v} m) ≫
        CategoryTheory.Abelian.DoldKan.N.map (freeStdSimplexMap.{v} θ) =
      (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).map
        (freeStdSimplexMap.{v} θ) ≫
        AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex (freeStdSimplex.{v} n) :=
    (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex_naturality
      (freeStdSimplexMap.{v} θ)).symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ simplexToNormalized x) hNat).trans (Category.assoc _ _ _))

theorem simplexToUnnormalized_map_simplexGen {C D : ChainComplex V ℤ} {r m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r⦌ ⟶ ⦋m⦌) :
    ((simplexToUnnormalized (((mappingSimplicialAbelianGroup C D).map θ.op).hom x)).f r).hom
        (simplexGen v) =
      ((simplexToUnnormalized x).f r).hom (simplexGen (v ≫ θ)) :=
  let u₁ := simplexToUnnormalized (((mappingSimplicialAbelianGroup C D).map θ.op).hom x)
  let u₂ := simplexToUnnormalized x
  let φ := (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).map
    (freeStdSimplexMap.{v} θ)
  have h₁ : u₁.f r = (freeStdSimplexMap.{v} θ).app (op ⦋r⦌) ≫ u₂.f r :=
    (congrArg (fun ψ ↦ ψ.f r) (simplexToUnnormalized_map θ x)).trans
      ((HomologicalComplex.comp_f φ u₂ r).trans
        (congrArg (· ≫ u₂.f r)
          (AlgebraicTopology.alternatingFaceMapComplex_map_f (freeStdSimplexMap.{v} θ) r)))
  (congrArg (fun ψ ↦ ψ.hom (simplexGen v)) h₁).trans
    ((congrArg (fun g : (freeStdSimplex.{v} m).obj (op ⦋r⦌) →+
          (truncatedHomChainComplex C D).X r ↦ g (simplexGen v))
        (AddCommGrpCat.hom_comp ((freeStdSimplexMap.{v} θ).app (op ⦋r⦌)) (u₂.f r))).trans
      (congrArg (u₂.f r).hom (freeStdSimplexMap_app_simplexGen θ v)))

/-- Compatibility of `simplexToUnnormalized` with `Γ.map f` (in particular
`mappingSimplicialPrecomp` and `mappingSimplicialPostcomp`) via Dold–Kan counit naturality. -/
theorem simplexToUnnormalized_Γ_map {C D C' D' : ChainComplex V ℤ}
    (φ : truncatedHomChainComplex C D ⟶ truncatedHomChainComplex C' D')
    {n : ℕ} (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    simplexToUnnormalized
        (((CategoryTheory.Abelian.DoldKan.Γ.map φ).app (op ⦋n⦌)).hom x) =
      simplexToUnnormalized x ≫ φ := by
  dsimp only [simplexToUnnormalized, simplexToNormalized]
  rw [← freeStdSimplexLift_comp, Functor.map_comp]
  have hCounit :
      CategoryTheory.Abelian.DoldKan.N.map (CategoryTheory.Abelian.DoldKan.Γ.map φ) ≫
        (doldKanCounitIso C' D').hom =
      (doldKanCounitIso C D).hom ≫ φ :=
    CategoryTheory.Abelian.DoldKan.equivalence.counit.naturality φ
  simp only [assoc, hCounit]

/-- Non-injective ordinal maps `v : ⦋r⦌ ⟶ ⦋n⦌` factor through a degeneracy `σ i` (checked
kernel `factors_degen` from Hub `#4095`). -/
theorem factors_degen {r n : ℕ} (v : ⦋r⦌ ⟶ ⦋n⦌)
    (h : ¬ Function.Injective v.toOrderHom) :
    ∃ k : ℕ, ∃ (i : Fin (k + 1)) (w : ⦋k⦌ ⟶ ⦋n⦌),
      ∃ e : r = k + 1,
        v = eqToHom (congrArg SimplexCategory.mk e) ≫ SimplexCategory.σ i ≫ w := by
  cases r with
  | zero =>
    exfalso
    apply h
    intro a b _
    apply Fin.ext
    have ha : a.val < 1 := a.is_lt
    have hb : b.val < 1 := b.is_lt
    omega
  | succ k =>
    obtain ⟨i, w, hw⟩ := SimplexCategory.eq_σ_comp_of_not_injective v h
    exact ⟨k, i, w, rfl, by simpa using hw⟩

/-- `simplexToUnnormalized x` kills every non-injective ordinal generator `v : ⦋r⦌ ⟶ ⦋n⦌`. -/
theorem simplexToUnnormalized_eq_zero_of_not_injective {C D : ChainComplex V ℤ}
    {r n : ℕ} (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r⦌ ⟶ ⦋n⦌) (h : ¬ Function.Injective v.toOrderHom) :
    ((simplexToUnnormalized x).f r).hom (simplexGen v) = 0 := by
  obtain ⟨k, i, w, rfl, hv⟩ := factors_degen v h
  rw [eqToHom_refl, id_comp] at hv
  rw [hv, ← freeStdSimplex_map_simplexGen]
  have hσ := (degeneraciesVanish_simplexToUnnormalized x (k + 1)).σ_comp i
  exact ConcreteCategory.congr_hom hσ (simplexGen w)

/-- Degree-zero readout of `simplexToUnnormalized`: on any vertex `v : ⦋0⦌ ⟶ ⦋n⦌`, `(a_x)_0([v])`
is `truncatedHomOfHom` of the chain map associated via `vertexAddEquivHom` to the vertex
`A(C, D)(vᵒᵖ) x`. -/
theorem simplexToUnnormalized_zero_simplexGen {C D : ChainComplex V ℤ} {n : ℕ}
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) (v : ⦋0⦌ ⟶ ⦋n⦌) :
    ((simplexToUnnormalized x).f 0).hom (simplexGen v) =
      truncatedHomOfHom
        (vertexAddEquivHom C D (((mappingSimplicialAbelianGroup C D).map v.op).hom x)) := by
  have h0 : ((simplexToUnnormalized x).f 0).hom (simplexGen v) =
      ((simplexToUnnormalized (((mappingSimplicialAbelianGroup C D).map v.op).hom x)).f 0).hom
        (simplexGen (𝟙 ⦋0⦌)) := by
    rw [simplexToUnnormalized_map_simplexGen, id_comp]
  rw [h0]
  set x₀ := ((mappingSimplicialAbelianGroup C D).map v.op).hom x
  apply truncatedHomToCochain_injective C D 0
  rw [truncatedHomToCochain_ofHom, ← vertexIsoCocycle_hom_toCochain]
  have hP0 : ∀ X : SimplicialObject AddCommGrpCat.{v},
      (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex X).f 0 =
        (mooreZeroIso X).inv := by
    intro X
    rw [← cancel_mono (mooreZeroIso X).hom, Iso.inv_hom_id, mooreZeroIso_hom]
    change (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex X ≫
      AlgebraicTopology.inclusionOfMooreComplexMap X).f 0 = _
    rw [AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
    simp
  have hNat0 :
      (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex (freeStdSimplex.{v} 0)).f 0 ≫
        (CategoryTheory.Abelian.DoldKan.N.map (freeStdSimplexLift x₀)).f 0 =
      (freeStdSimplexLift x₀).app (op ⦋0⦌) ≫
        (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
          (mappingSimplicialAbelianGroup C D)).f 0 :=
    (HomologicalComplex.congr_hom
      (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex_naturality
        (freeStdSimplexLift x₀)) 0).symm
  have hComp :
      (simplexToUnnormalized x₀).f 0 ≫ truncatedHomToCochainHom C D 0 =
        (freeStdSimplexLift x₀).app (op ⦋0⦌) ≫
          (vertexIsoCocycle C D).hom ≫
          AddCommGrpCat.ofHom
            (CochainComplex.HomComplex.Cocycle.toCochainAddMonoidHom
              (negToCochain C) (negToCochain D) 0) := by
    dsimp only [simplexToUnnormalized, simplexToNormalized, truncatedHomToCochainHom,
      vertexIsoCocycle, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      HomologicalComplex.eval_map]
    simp only [HomologicalComplex.comp_f, assoc]
    rw [reassoc_of% hNat0, hP0 (mappingSimplicialAbelianGroup C D)]
  have hEval := ConcreteCategory.congr_hom hComp (simplexGen (𝟙 ⦋0⦌))
  change truncatedHomToCochain C D 0 (((simplexToUnnormalized x₀).f 0).hom (simplexGen (𝟙 ⦋0⦌))) =
    ((vertexIsoCocycle C D).hom.hom (((freeStdSimplexLift x₀).app (op ⦋0⦌)).hom
      (simplexGen (𝟙 ⦋0⦌))) : CochainComplex.HomComplex.Cochain _ _ 0) at hEval
  rw [hEval, freeStdSimplexLift_app_simplexGen, op_id,
    (mappingSimplicialAbelianGroup C D).map_id]
  rfl

/-- Reusable normalized degree-one cochain readout `A(C, D)_1 ⟶ HomComplex(C, D)^{-1}`
(`oneReadout` from Hub `#4095` Comment 2). -/
def oneReadout (C D : ChainComplex V ℤ) :
    (mappingSimplicialAbelianGroup C D).obj (op ⦋1⦌) ⟶
      (homCochainComplex C D).X (-1) :=
  (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
    (mappingSimplicialAbelianGroup C D)).f 1 ≫
    (mooreOneIsoCochainNegOne C D).hom

/-- On any `1`-simplex generator `v : ⦋1⦌ ⟶ ⦋n⦌`, `truncatedHomToCochain` of `(a_x)_1([v])` is
`oneReadout C D` applied to the edge `A(C, D)(vᵒᵖ) x`. -/
theorem truncatedHomToCochain_simplexToUnnormalized_one {C D : ChainComplex V ℤ} {n : ℕ}
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) (v : ⦋1⦌ ⟶ ⦋n⦌) :
    truncatedHomToCochain C D 1 (((simplexToUnnormalized x).f 1).hom (simplexGen v)) =
      (oneReadout C D).hom (((mappingSimplicialAbelianGroup C D).map v.op).hom x) := by
  have h1 : ((simplexToUnnormalized x).f 1).hom (simplexGen v) =
      ((simplexToUnnormalized (((mappingSimplicialAbelianGroup C D).map v.op).hom x)).f 1).hom
        (simplexGen (𝟙 ⦋1⦌)) := by
    rw [simplexToUnnormalized_map_simplexGen, id_comp]
  rw [h1]
  set e := ((mappingSimplicialAbelianGroup C D).map v.op).hom x
  have hNat1 :
      (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex (freeStdSimplex.{v} 1)).f 1 ≫
        (CategoryTheory.Abelian.DoldKan.N.map (freeStdSimplexLift e)).f 1 =
      (freeStdSimplexLift e).app (op ⦋1⦌) ≫
        (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
          (mappingSimplicialAbelianGroup C D)).f 1 :=
    (HomologicalComplex.congr_hom
      (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex_naturality
        (freeStdSimplexLift e)) 1).symm
  have hComp :
      (simplexToUnnormalized e).f 1 ≫ truncatedHomToCochainHom C D 1 =
        (freeStdSimplexLift e).app (op ⦋1⦌) ≫ oneReadout C D := by
    dsimp only [simplexToUnnormalized, simplexToNormalized, truncatedHomToCochainHom,
      oneReadout, mooreOneIsoCochainNegOne, Iso.trans_hom, Functor.mapIso_hom,
      HomologicalComplex.eval_map]
    simp only [HomologicalComplex.comp_f, assoc]
    rw [reassoc_of% hNat1]
  have hEval := ConcreteCategory.congr_hom hComp (simplexGen (𝟙 ⦋1⦌))
  change truncatedHomToCochain C D 1 (((simplexToUnnormalized e).f 1).hom (simplexGen (𝟙 ⦋1⦌))) =
    (oneReadout C D).hom (((freeStdSimplexLift e).app (op ⦋1⦌)).hom (simplexGen (𝟙 ⦋1⦌))) at hEval
  rw [hEval, freeStdSimplexLift_app_simplexGen, op_id,
    (mappingSimplicialAbelianGroup C D).map_id]
  rfl

/-- `oneReadout` recovers `Cochain.ofHomotopy (negToCochainHomotopy h)` on the Moore `1`-simplex
associated to `mooreBoundaryWitnessOfHomotopy h`. -/
@[simp]
theorem oneReadout_mooreBoundaryWitnessOfHomotopy {C D : ChainComplex V ℤ} {f₁ f₂ : C ⟶ D}
    (h : Homotopy f₁ f₂) :
    (oneReadout C D).hom
        (((AlgebraicTopology.inclusionOfMooreComplexMap
          (mappingSimplicialAbelianGroup C D)).f 1).hom
          (mooreBoundaryWitnessOfHomotopy h)) =
      CochainComplex.HomComplex.Cochain.ofHomotopy (negToCochainHomotopy h) := by
  have hSplit :
      ((AlgebraicTopology.inclusionOfMooreComplexMap
          (mappingSimplicialAbelianGroup C D)).f 1 :
          (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 1 ⟶ _) ≫
        (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
          (mappingSimplicialAbelianGroup C D)).f 1 = 𝟙 _ :=
    HomologicalComplex.congr_hom
      (AlgebraicTopology.DoldKan.splitMonoInclusionOfMooreComplexMap
        (mappingSimplicialAbelianGroup C D)).id 1
  have hComp :
      ((AlgebraicTopology.inclusionOfMooreComplexMap
          (mappingSimplicialAbelianGroup C D)).f 1 :
          (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 1 ⟶ _) ≫
        oneReadout C D =
      (mooreOneIsoCochainNegOne C D).hom := by
    dsimp only [oneReadout]
    rw [← Category.assoc, hSplit, Category.id_comp]
  have hEval := ConcreteCategory.congr_hom hComp (mooreBoundaryWitnessOfHomotopy h)
  have hStep :
      (((AlgebraicTopology.inclusionOfMooreComplexMap
          (mappingSimplicialAbelianGroup C D)).f 1 :
          (CategoryTheory.Abelian.DoldKan.N.obj (mappingSimplicialAbelianGroup C D)).X 1 ⟶ _) ≫
        oneReadout C D).hom (mooreBoundaryWitnessOfHomotopy h) =
      (oneReadout C D).hom
        (((AlgebraicTopology.inclusionOfMooreComplexMap
          (mappingSimplicialAbelianGroup C D)).f 1).hom
          (mooreBoundaryWitnessOfHomotopy h)) :=
    rfl
  rw [← hStep, hEval]
  dsimp only [mooreBoundaryWitnessOfHomotopy]
  exact ConcreteCategory.congr_hom (mooreOneIsoCochainNegOne C D).inv_hom_id _

/-- `oneReadout` vanishes on every degenerate `1`-simplex `s_0(v₀)`. -/
@[simp]
theorem oneReadout_σ_zero (C D : ChainComplex V ℤ)
    (v₀ : (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌)) :
    (oneReadout C D).hom (((mappingSimplicialAbelianGroup C D).σ (0 : Fin 1)).hom v₀) = 0 := by
  have hDeg :
      AlgebraicTopology.DoldKan.DegeneraciesVanish (oneReadout C D) := by
    dsimp only [oneReadout]
    have hP :
        (AlgebraicTopology.DoldKan.PInfty
            (X := mappingSimplicialAbelianGroup C D)).f 1 ≫
          (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
            (mappingSimplicialAbelianGroup C D)).f 1 =
        (AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
          (mappingSimplicialAbelianGroup C D)).f 1 :=
      HomologicalComplex.congr_hom
        (AlgebraicTopology.DoldKan.PInfty_comp_PInftyToNormalizedMooreComplex
          (mappingSimplicialAbelianGroup C D)) 1
    rw [← hP, assoc]
    exact (AlgebraicTopology.DoldKan.degeneraciesVanishPInfty_f
      (mappingSimplicialAbelianGroup C D) 1).comp _
  exact ConcreteCategory.congr_hom (hDeg.σ_comp 0) v₀

end SimplexChainRepresentation

/-! ### Section 3: Strict Alexander–Whitney cuts and joint simplicial composition -/

section StrictAWCuts

/-- Contiguous interval morphism `⦋d⦌ ⟶ ⦋r⦌` sending `k ↦ a + k` in `SimplexCategory`
(checked kernel from `@Yonoha` on Hub `#4095`). -/
def seg {r : ℕ} (a d : ℕ) (h : a + d ≤ r) : ⦋d⦌ ⟶ ⦋r⦌ :=
  SimplexCategory.mkHom ⟨fun k ↦ ⟨a + k.val, by omega⟩, fun i j hij ↦ by
    change a + i.val ≤ a + j.val
    omega⟩

@[simp]
theorem seg_val {r a d : ℕ} (h : a + d ≤ r) (k : Fin (d + 1)) :
    ((seg a d h).toOrderHom k).val = a + k.val :=
  rfl

theorem seg_comp {r b a c d : ℕ} (h : a + d ≤ b) (h' : c + b ≤ r) :
    seg a d h ≫ seg c b h' = seg (c + a) d (by omega) := by
  ext k : 3
  apply Fin.ext
  simp [SimplexCategory.comp_toOrderHom, Nat.add_assoc]

/-- Front segment `[0, i]` inside `⦋r⦌`. -/
def front {r : ℕ} (i : Fin (r + 1)) : ⦋i.val⦌ ⟶ ⦋r⦌ :=
  seg 0 i.val (by omega)

/-- Back segment `[i, r]` inside `⦋r⦌`. -/
def back {r : ℕ} (i : Fin (r + 1)) : ⦋r - i.val⦌ ⟶ ⦋r⦌ :=
  seg i.val (r - i.val) (by omega)

@[simp]
theorem front_val {r : ℕ} (i : Fin (r + 1)) (k : Fin (i.val + 1)) :
    ((front i).toOrderHom k).val = k.val := by
  simp [front]

@[simp]
theorem back_val {r : ℕ} (i : Fin (r + 1)) (k : Fin (r - i.val + 1)) :
    ((back i).toOrderHom k).val = i.val + k.val :=
  rfl

@[simp]
theorem back_zero (r : ℕ) : back (0 : Fin (r + 1)) = 𝟙 ⦋r⦌ := by
  ext k : 3
  apply Fin.ext
  simp [back]

@[simp]
theorem front_last (r : ℕ) : front (Fin.last r) = 𝟙 ⦋r⦌ := by
  ext k : 3
  apply Fin.ext
  simp [front]

/-- Ordered pair of cuts `0 ≤ i ≤ j ≤ r` for triple subdivision associativity. -/
abbrev CutPair (r : ℕ) := { a : Fin (r + 1) × Fin (r + 1) // a.1 ≤ a.2 }

/-- Outer subdivision indexing `Σ j : Fin (r + 1), Fin (j.val + 1)`. -/
abbrev OuterCuts (r : ℕ) := Σ j : Fin (r + 1), Fin (j.val + 1)

/-- Inner subdivision indexing `Σ i : Fin (r + 1), Fin (r - i.val + 1)`. -/
abbrev InnerCuts (r : ℕ) := Σ i : Fin (r + 1), Fin (r - i.val + 1)

/-- Equivalence from outer subdivision cuts to `CutPair r`. -/
def outerEquiv (r : ℕ) : OuterCuts r ≃ CutPair r where
  toFun x := ⟨(⟨x.2.val, by have := x.2.is_lt; omega⟩, x.1), by
    change x.2.val ≤ x.1.val
    omega⟩
  invFun x := ⟨x.val.2, ⟨x.val.1.val, by have := x.property; omega⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- Equivalence from inner subdivision cuts to `CutPair r`. -/
def innerEquiv (r : ℕ) : InnerCuts r ≃ CutPair r where
  toFun x := ⟨(x.1, ⟨x.1.val + x.2.val, by
      have := x.2.is_lt; have := x.1.is_lt; omega⟩), by
    change x.1.val ≤ x.1.val + x.2.val; omega⟩
  invFun x := ⟨x.val.1, ⟨x.val.2.val - x.val.1.val, by
    have := x.val.2.is_lt; omega⟩⟩
  left_inv x := by
    cases x with
    | mk i j =>
      change (⟨i, ⟨i.val + j.val - i.val, _⟩⟩ : InnerCuts r) = ⟨i, j⟩
      have he : (⟨i.val + j.val - i.val, by omega⟩ : Fin (r - i.val + 1)) = j :=
        Fin.ext (by change i.val + j.val - i.val = j.val; omega)
      rw [he]
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hh := x.property
      change x.val.1.val + (x.val.2.val - x.val.1.val) = x.val.2.val
      omega

/-- Direct bijection between outer and inner subdivision cuts. -/
def cutsEquiv (r : ℕ) : OuterCuts r ≃ InnerCuts r :=
  (outerEquiv r).trans (innerEquiv r).symm

theorem cuts_same {r : ℕ} (x : OuterCuts r) :
    innerEquiv r (cutsEquiv r x) = outerEquiv r x :=
  (innerEquiv r).apply_symm_apply _

theorem cut_sum_eq {R : Type*} [AddCommMonoid R] {r : ℕ} (F : CutPair r → R) :
    (∑ j : OuterCuts r, F (outerEquiv r j)) =
      ∑ i : InnerCuts r, F (innerEquiv r i) := by
  refine Fintype.sum_equiv (cutsEquiv r) _ _ fun x ↦ ?_
  rw [cuts_same]

/-- Every repeated adjacent vertex `v(t) = v(t + 1)` remains repeated in either the front segment
or the back segment for every cut `i`. -/
theorem cut_repeated {r n : ℕ} (v : ⦋r + 1⦌ ⟶ ⦋n⦌)
    (t : Fin (r + 1)) (h : v.toOrderHom t.castSucc = v.toOrderHom t.succ)
    (i : Fin (r + 2)) :
    ¬ Function.Injective (front i ≫ v).toOrderHom ∨
      ¬ Function.Injective (back i ≫ v).toOrderHom := by
  by_cases hi : t.val < i.val
  · left
    intro hinj
    let a : Fin (i.val + 1) := ⟨t.val, by omega⟩
    let b : Fin (i.val + 1) := ⟨t.val + 1, by omega⟩
    have ha : (front i).toOrderHom a = t.castSucc := by apply Fin.ext; simp [a]
    have hb : (front i).toOrderHom b = t.succ := by apply Fin.ext; simp [b]
    have hEq : (front i ≫ v).toOrderHom a = (front i ≫ v).toOrderHom b := by
      change v.toOrderHom ((front i).toOrderHom a) = v.toOrderHom ((front i).toOrderHom b)
      rw [ha, hb, h]
    have he : a = b := hinj hEq
    have hh := congrArg Fin.val he
    change t.val = t.val + 1 at hh
    omega
  · right
    intro hinj
    let a : Fin ((r + 1) - i.val + 1) := ⟨t.val - i.val, by omega⟩
    let b : Fin ((r + 1) - i.val + 1) := ⟨t.val + 1 - i.val, by omega⟩
    have ha : (back i).toOrderHom a = t.castSucc := by
      apply Fin.ext; simp [a]; omega
    have hb : (back i).toOrderHom b = t.succ := by
      apply Fin.ext; simp [b]; omega
    have hEq : (back i ≫ v).toOrderHom a = (back i ≫ v).toOrderHom b := by
      change v.toOrderHom ((back i).toOrderHom a) = v.toOrderHom ((back i).toOrderHom b)
      rw [ha, hb, h]
    have he : a = b := hinj hEq
    have hh := congrArg Fin.val he
    change t.val - i.val = t.val + 1 - i.val at hh
    omega

/-- Generic Alexander–Whitney cut sum `∑_{i = 0}^r mul(front_i ≫ v, back_i ≫ v)`. -/
def aw {R : Type*} [AddCommMonoid R] {n r : ℕ} (v : ⦋r⦌ ⟶ ⦋n⦌)
    (mul : ∀ {a b : ℕ}, (⦋a⦌ ⟶ ⦋n⦌) → (⦋b⦌ ⟶ ⦋n⦌) → R) : R :=
  ∑ i : Fin (r + 1), mul (front i ≫ v) (back i ≫ v)

theorem aw_natural {R : Type*} [AddCommMonoid R] {n r m : ℕ}
    (v : ⦋r⦌ ⟶ ⦋n⦌) (f : ⦋n⦌ ⟶ ⦋m⦌)
    (mul : ∀ {a b : ℕ}, (⦋a⦌ ⟶ ⦋m⦌) → (⦋b⦌ ⟶ ⦋m⦌) → R) :
    aw (v ≫ f) mul = aw v (fun a b ↦ mul (a ≫ f) (b ≫ f)) := by
  simp [aw, Category.assoc]

theorem aw_zero_of_repeat {R : Type*} [AddCommMonoid R] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (t : Fin (r + 1))
    (h : v.toOrderHom t.castSucc = v.toOrderHom t.succ)
    (mul : ∀ {a b : ℕ}, (⦋a⦌ ⟶ ⦋n⦌) → (⦋b⦌ ⟶ ⦋n⦌) → R)
    (hzero : ∀ {a b : ℕ} (x : ⦋a⦌ ⟶ ⦋n⦌) (y : ⦋b⦌ ⟶ ⦋n⦌),
      (¬ Function.Injective x.toOrderHom ∨ ¬ Function.Injective y.toOrderHom) → mul x y = 0) :
    aw v mul = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact hzero _ _ (cut_repeated v t h i)

theorem delta_val {r : ℕ} (t : Fin (r + 2)) (j : Fin (r + 1)) :
    ((SimplexCategory.δ t).toOrderHom j).val = if j.val < t.val then j.val else j.val + 1 := by
  change (t.succAbove j).val = _
  by_cases h : j.val < t.val
  · have hh : j.castSucc < t := Fin.lt_def.mpr h
    simp [Fin.succAbove_of_castSucc_lt _ _ hh, h]
  · have hh : t ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by change t.val ≤ j.val; omega)
    simp [Fin.succAbove_of_le_castSucc _ _ hh, h]

theorem triple_segments {r p q s : ℕ} (h : p + q + s ≤ r) :
    (seg (r := p + q) 0 p (by omega) ≫ seg (r := r) 0 (p + q) (by omega) =
      seg (r := r) 0 p (by omega)) ∧
    (seg (r := p + q) p q (by omega) ≫ seg (r := r) 0 (p + q) (by omega) =
      seg (r := r) p q (by omega)) ∧
    (seg (r := q + s) 0 q (by omega) ≫ seg (r := r) p (q + s) (by omega) =
      seg (r := r) p q (by omega)) ∧
    (seg (r := q + s) q s (by omega) ≫ seg (r := r) p (q + s) (by omega) =
      seg (r := r) (p + q) s (by omega)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    ext k : 3
    apply Fin.ext
    simp [SimplexCategory.comp_toOrderHom, Nat.add_assoc]

/-- Polymorphic simplex-segment pairing target type for `@Yonoha`'s signed boundary kernel. -/
abbrev Pairing (n : ℕ) (A : Type*) := ∀ {a b : ℕ}, (⦋a⦌ ⟶ ⦋n⦌) → (⦋b⦌ ⟶ ⦋n⦌) → A

/-- Outer-segment face deletion contribution at cut `p + 1`. -/
def firstTerm {A : Type*} [AddCommGroup A] {n r : ℕ} (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A)
    (p : Fin (r + 1)) (t : Fin (p.val + 2)) : A :=
  (-1 : ℤ) ^ t.val • m (SimplexCategory.δ t ≫ seg 0 (p.val + 1) (by omega) ≫ v)
    (seg (p.val + 1) (r - p.val) (by omega) ≫ v)

/-- Inner-segment face deletion contribution at cut `p` with Leibniz sign `(-1)^(p + t)`. -/
def secondTerm {A : Type*} [AddCommGroup A] {n r : ℕ} (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A)
    (p : Fin (r + 1)) (t : Fin (r - p.val + 2)) : A :=
  (-1 : ℤ) ^ (p.val + t.val) • m (seg 0 p.val (by omega) ≫ v)
    (SimplexCategory.δ t ≫ seg p.val (r - p.val + 1) (by omega) ≫ v)

/-- Cut `p` applied after deleting vertex `t` of the original `(r + 1)`-simplex `v`. -/
def faceTerm {A : Type*} [AddCommGroup A] {n r : ℕ} (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A)
    (p : Fin (r + 1)) (t : Fin (r + 2)) : A :=
  (-1 : ℤ) ^ t.val • m (front p ≫ SimplexCategory.δ t ≫ v) (back p ≫ SimplexCategory.δ t ≫ v)

theorem firstTerm_before {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) (p : Fin (r + 1)) (t : Fin (p.val + 1)) :
    firstTerm v m p t.castSucc = faceTerm v m p ⟨t.val, by omega⟩ := by
  have h1 : SimplexCategory.δ t.castSucc ≫ seg (r := r + 1) 0 (p.val + 1) (by omega) =
      front p ≫ SimplexCategory.δ (⟨t.val, by omega⟩ : Fin (r + 2)) := by
    ext j : 3
    apply Fin.ext
    simp [SimplexCategory.comp_toOrderHom, delta_val]
  have h2 : seg (r := r + 1) (p.val + 1) (r - p.val) (by omega) =
      back p ≫ SimplexCategory.δ (⟨t.val, by omega⟩ : Fin (r + 2)) := by
    ext j : 3
    apply Fin.ext
    have hn : ¬ p.val + j.val < t.val := by omega
    simp [SimplexCategory.comp_toOrderHom, delta_val, hn]
    omega
  unfold firstTerm faceTerm
  rw [← Category.assoc (SimplexCategory.δ t.castSucc), h1, Category.assoc, h2, Category.assoc]
  rfl

theorem secondTerm_after {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) (p : Fin (r + 1)) (t : Fin (r - p.val + 1)) :
    secondTerm v m p t.succ = faceTerm v m p ⟨p.val + t.val + 1, by omega⟩ := by
  have h1 : seg (r := r + 1) 0 p.val (by omega) =
      front p ≫ SimplexCategory.δ (⟨p.val + t.val + 1, by omega⟩ : Fin (r + 2)) := by
    ext j : 3
    apply Fin.ext
    simp [SimplexCategory.comp_toOrderHom, delta_val]
    omega
  have h2 : SimplexCategory.δ t.succ ≫ seg (r := r + 1) p.val (r - p.val + 1) (by omega) =
      back p ≫ SimplexCategory.δ (⟨p.val + t.val + 1, by omega⟩ : Fin (r + 2)) := by
    ext j : 3
    apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      seg_val, back_val, delta_val, Fin.val_succ]
    by_cases hh : j.val < t.val + 1
    · have hh' : p.val + j.val < p.val + t.val + 1 := by omega
      simp [hh, hh']
    · simp [hh, Nat.add_assoc]
  unfold secondTerm faceTerm
  rw [h1, Category.assoc, ← Category.assoc (SimplexCategory.δ t.succ), h2, Category.assoc]
  rfl

/-- Exact cancellation of adjacent-cut overlap deletions (`t = p + 1` in `firstTerm` vs `t = 0` in
`secondTerm`). -/
theorem overlap_cancel_group {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) (p : Fin (r + 1)) :
    firstTerm v m p (Fin.last (p.val + 1)) + secondTerm v m p 0 = 0 := by
  have h1 : SimplexCategory.δ (Fin.last (p.val + 1)) ≫
      seg (r := r + 1) 0 (p.val + 1) (by omega) =
      seg (r := r + 1) 0 p.val (by omega) := by
    ext j : 3
    apply Fin.ext
    have hj : j.val < p.val + 1 := j.is_lt
    simp [SimplexCategory.comp_toOrderHom, delta_val, hj]
  have h2 : SimplexCategory.δ (0 : Fin (r - p.val + 2)) ≫
      seg (r := r + 1) p.val (r - p.val + 1) (by omega) =
      seg (r := r + 1) (p.val + 1) (r - p.val) (by omega) := by
    ext j : 3
    apply Fin.ext
    simp [SimplexCategory.comp_toOrderHom, delta_val]
    omega
  unfold firstTerm secondTerm
  rw [← Category.assoc (SimplexCategory.δ (Fin.last (p.val + 1))), h1,
    ← Category.assoc (SimplexCategory.δ (0 : Fin (r - p.val + 2))), h2]
  simp only [Fin.val_last, Fin.val_zero, Nat.add_zero, pow_succ, mul_neg, mul_one,
    neg_zsmul, neg_add_cancel]

private theorem split_faces {A : Type*} [AddCommGroup A] {r : ℕ}
    (f : Fin (r + 2) → A) (p : Fin (r + 1)) :
    (∑ i : Fin (p.val + 1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (r - p.val + 1), f ⟨p.val + i.val + 1, by omega⟩) =
      ∑ i, f i := by
  have he : (p.val + 1) + (r - p.val + 1) = r + 2 := by omega
  have h := Fin.sum_univ_add (fun i : Fin ((p.val + 1) + (r - p.val + 1)) ↦ f (Fin.cast he i))
  calc
    _ = ∑ i : Fin ((p.val + 1) + (r - p.val + 1)), f (Fin.cast he i) := by
      rw [h]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      apply Fin.ext
      simp
      omega
    _ = _ := Fintype.sum_equiv (finCongr he) _ _ (fun _ ↦ rfl)

theorem boundary_cut_sum {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) (p : Fin (r + 1)) :
    (∑ t : Fin (p.val + 2), firstTerm v m p t) +
      (∑ t : Fin (r - p.val + 2), secondTerm v m p t) =
      ∑ t : Fin (r + 2), faceTerm v m p t := by
  rw [Fin.sum_univ_castSucc (firstTerm v m p), Fin.sum_univ_succ (secondTerm v m p),
    ← add_assoc, add_assoc (∑ t : Fin (p.val + 1), firstTerm v m p t.castSucc),
    overlap_cancel_group, add_zero]
  simpa only [firstTerm_before, secondTerm_after] using split_faces (faceTerm v m p) p

theorem boundary_all_cuts {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) :
    (∑ p : Fin (r + 1), ((∑ t : Fin (p.val + 2), firstTerm v m p t) +
      (∑ t : Fin (r - p.val + 2), secondTerm v m p t))) =
      ∑ t : Fin (r + 2), (-1 : ℤ) ^ t.val • aw (SimplexCategory.δ t ≫ v) m := by
  calc
    _ = ∑ p : Fin (r + 1), ∑ t : Fin (r + 2), faceTerm v m p t :=
      Finset.sum_congr rfl fun p _ ↦ boundary_cut_sum v m p
    _ = ∑ t : Fin (r + 2), ∑ p : Fin (r + 1), faceTerm v m p t := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      unfold aw faceTerm
      let h : A →+ A :=
        { toFun := fun x ↦ (-1 : ℤ) ^ t.val • x
          map_zero' := zsmul_zero _
          map_add' := fun a b ↦ zsmul_add a b _ }
      exact (map_sum h _ _).symm

/-- Outer-factor Leibniz boundary contribution at original cut `i : Fin (r + 2)`. -/
def frontBoundary {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) : Fin (r + 2) → A :=
  Fin.cases 0 (fun p ↦ ∑ t : Fin (p.val + 2), firstTerm v m p t)

/-- Inner-factor Leibniz boundary contribution at original cut `i : Fin (r + 2)`. -/
def backBoundary {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) : Fin (r + 2) → A :=
  Fin.lastCases 0 (fun p ↦ ∑ t : Fin (r - p.val + 2), secondTerm v m p t)

theorem original_boundary_sum {A : Type*} [AddCommGroup A] {n r : ℕ}
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (m : Pairing n A) :
    (∑ i : Fin (r + 2), (frontBoundary v m i + backBoundary v m i)) =
      ∑ t : Fin (r + 2), (-1 : ℤ) ^ t.val • aw (SimplexCategory.δ t ≫ v) m := by
  have hFront :
      (∑ i : Fin (r + 2), frontBoundary v m i) =
        ∑ p : Fin (r + 1), ∑ t : Fin (p.val + 2), firstTerm v m p t := by
    rw [Fin.sum_univ_succ]
    simp only [frontBoundary, Fin.cases_zero, Fin.cases_succ, zero_add]
  have hBack :
      (∑ i : Fin (r + 2), backBoundary v m i) =
        ∑ p : Fin (r + 1), ∑ t : Fin (r - p.val + 2), secondTerm v m p t := by
    rw [Fin.sum_univ_castSucc]
    simp only [backBoundary, Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
  rw [Finset.sum_add_distrib, hFront, hBack, ← Finset.sum_add_distrib]
  exact boundary_all_cuts v m

/-- Master generator-level `d b = b ∂` identity once the cutwise Leibniz expansion is supplied. -/
theorem boundary_chain_map {A : Type*} [AddCommGroup A] {B : Type*} [AddCommMonoid B]
    {n r : ℕ} (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (hi : Pairing n B) (lo : Pairing n A) (d : B →+ A)
    (leibniz : ∀ i : Fin (r + 2),
      d (hi (front i ≫ v) (back i ≫ v)) = frontBoundary v lo i + backBoundary v lo i) :
    d (aw v hi) = ∑ t : Fin (r + 2), (-1 : ℤ) ^ t.val • aw (SimplexCategory.δ t ≫ v) lo := by
  rw [aw, map_sum, ← original_boundary_sum v lo]
  exact Finset.sum_congr rfl fun i _ ↦ leibniz i

private theorem front_at_succ {r : ℕ} (p : Fin (r + 1)) :
    front p.succ = seg (r := r + 1) 0 (p.val + 1) (by omega) :=
  rfl

private theorem back_at_succ {r : ℕ} (p : Fin (r + 1)) :
    eqToHom (congrArg SimplexCategory.mk (Nat.succ_sub_succ_eq_sub r p.val).symm) ≫
      back p.succ = seg (r := r + 1) (p.val + 1) (r - p.val) (by omega) := by
  ext j : 3
  apply Fin.ext
  simp [back, SimplexCategory.comp_toOrderHom]

private theorem front_at_castSucc {r : ℕ} (p : Fin (r + 1)) :
    front p.castSucc = seg (r := r + 1) 0 p.val (by omega) :=
  rfl

private theorem back_at_castSucc {r : ℕ} (p : Fin (r + 1)) :
    eqToHom (congrArg SimplexCategory.mk (show r - p.val + 1 = r + 1 - p.val by omega)) ≫
      back p.castSucc = seg (r := r + 1) p.val (r - p.val + 1) (by omega) := by
  ext j : 3
  apply Fin.ext
  simp [back, SimplexCategory.comp_toOrderHom]

end StrictAWCuts

section JointSimplicialComposition

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- Fixed-total-degree `s` pairing on ordinal maps into `⦋n⦌` combining `simplexToUnnormalized y`
(outer factor) and `simplexToUnnormalized x` (inner factor) via `truncatedHomMulCast`. -/
def gradedSimplexPairing {C D E : ChainComplex V ℤ} {n : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) (s : ℕ) :
    Pairing n ((truncatedHomChainComplex C E).X s) :=
  fun {a b} u₁ u₂ ↦
    if h : a + b = s then
      truncatedHomMulCast h
        (((simplexToUnnormalized y).f a).hom (simplexGen u₁))
        (((simplexToUnnormalized x).f b).hom (simplexGen u₂))
    else 0

@[simp]
theorem gradedSimplexPairing_eq {C D E : ChainComplex V ℤ} {n s a b : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (h : a + b = s) (u₁ : ⦋a⦌ ⟶ ⦋n⦌) (u₂ : ⦋b⦌ ⟶ ⦋n⦌) :
    gradedSimplexPairing y x s u₁ u₂ =
      truncatedHomMulCast h
        (((simplexToUnnormalized y).f a).hom (simplexGen u₁))
        (((simplexToUnnormalized x).f b).hom (simplexGen u₂)) :=
  dite_eq_left h

private theorem simplexToUnnormalized_eqToHom_comp {C D : ChainComplex V ℤ} {n b₁ b₂ : ℕ}
    (hb : b₁ = b₂) (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (u : ⦋b₂⦌ ⟶ ⦋n⦌) :
    ((simplexToUnnormalized x).f b₁).hom
        (simplexGen (eqToHom (congrArg SimplexCategory.mk hb) ≫ u)) =
      (eqToHom (congrArg (truncatedHomChainComplex C D).X hb.symm)).hom
        (((simplexToUnnormalized x).f b₂).hom (simplexGen u)) := by
  subst hb
  simp

private theorem truncatedHomMulCast_eqToHom_right {C D E : ChainComplex V ℤ}
    {p q₁ q₂ r : ℕ} (hq : q₁ = q₂) (hpq₁ : p + q₁ = r) (hpq₂ : p + q₂ = r)
    (g : (truncatedHomChainComplex D E).X p)
    (f : (truncatedHomChainComplex C D).X q₁) :
    truncatedHomMulCast hpq₂ g
        ((eqToHom (congrArg (truncatedHomChainComplex C D).X hq)).hom f) =
      truncatedHomMulCast hpq₁ g f := by
  subst hq
  rfl

/-- Strict Alexander–Whitney value `b_r([v]) = ∑_{i = 0}^r m(a_y(front_i ≫ v), a_x(back_i ≫ v))`
on a degree-`r` generator `v : ⦋r⦌ ⟶ ⦋n⦌`. -/
def awGen {C D E : ChainComplex V ℤ} {n r : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r⦌ ⟶ ⦋n⦌) : (truncatedHomChainComplex C E).X r :=
  aw v (gradedSimplexPairing y x r)

theorem awGen_eq_sum {C D E : ChainComplex V ℤ} {n r : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r⦌ ⟶ ⦋n⦌) :
    awGen y x v =
      ∑ i : Fin (r + 1),
        truncatedHomMulCast (show i.val + (r - i.val) = r by omega)
          (((simplexToUnnormalized y).f i.val).hom (simplexGen (front i ≫ v)))
          (((simplexToUnnormalized x).f (r - i.val)).hom (simplexGen (back i ≫ v))) := by
  unfold awGen aw
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact gradedSimplexPairing_eq y x (by omega) _ _

private theorem aw_front_d_expand {C D E : ChainComplex V ℤ} {n r : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (p : Fin (r + 1)) :
    truncatedHomMulCast (show p.val + (r + 1 - (p.val + 1)) = r by omega)
        (((truncatedHomChainComplex D E).d (p.val + 1) p.val).hom
          (((simplexToUnnormalized y).f (p.val + 1)).hom (simplexGen (front p.succ ≫ v))))
        (((simplexToUnnormalized x).f (r + 1 - (p.val + 1))).hom
          (simplexGen (back p.succ ≫ v))) =
      ∑ t : Fin (p.val + 2), firstTerm v (gradedSimplexPairing y x r) p t := by
  have hCommY :=
    ConcreteCategory.congr_hom ((simplexToUnnormalized y).comm (p.val + 1) p.val)
      (simplexGen (front p.succ ≫ v))
  change (((truncatedHomChainComplex D E).d (p.val + 1) p.val).hom
      (((simplexToUnnormalized y).f (p.val + 1)).hom (simplexGen (front p.succ ≫ v)))) =
    ((simplexToUnnormalized y).f p.val).hom
      ((((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
        (freeStdSimplex.{v} n)).d (p.val + 1) p.val).hom (simplexGen (front p.succ ≫ v))) at hCommY
  rw [hCommY, alternatingFace_d_simplexGen, map_sum]
  have hSub : r - p.val = r + 1 - (p.val + 1) := (Nat.succ_sub_succ_eq_sub r p.val).symm
  have hBack :
      ((simplexToUnnormalized x).f (r - p.val)).hom
          (simplexGen (seg (p.val + 1) (r - p.val) (by omega) ≫ v)) =
        (eqToHom (congrArg (truncatedHomChainComplex C D).X hSub.symm)).hom
          (((simplexToUnnormalized x).f (r + 1 - (p.val + 1))).hom
            (simplexGen (back p.succ ≫ v))) := by
    rw [← back_at_succ p, Category.assoc]
    exact simplexToUnnormalized_eqToHom_comp hSub x (back p.succ ≫ v)
  let leftHom : (truncatedHomChainComplex D E).X p.val →+ (truncatedHomChainComplex C E).X r :=
    (truncatedHomMulCastHom C D E (show p.val + (r + 1 - (p.val + 1)) = r by omega)).flip
      (((simplexToUnnormalized x).f (r + 1 - (p.val + 1))).hom (simplexGen (back p.succ ≫ v)))
  change leftHom (∑ t : Fin (p.val + 2), _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [leftHom, AddMonoidHom.flip_apply, truncatedHomMulCastHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, firstTerm]
  rw [map_zsmul, truncatedHomMulCast_zsmul_left, gradedSimplexPairing_eq y x (by omega)]
  congr 1
  rw [hBack, truncatedHomMulCast_eqToHom_right hSub.symm (by omega) (by omega)]
  rfl

private theorem aw_back_d_expand {C D E : ChainComplex V ℤ} {n r q : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) (p : Fin (r + 1)) (hq : r + 1 - p.val = q + 1) :
    (-1 : ℤ) ^ p.val •
        truncatedHomMulCast (show p.val + q = r by omega)
          (((simplexToUnnormalized y).f p.val).hom (simplexGen (front p.castSucc ≫ v)))
          (((truncatedHomChainComplex C D).d (q + 1) q).hom
            ((eqToHom (congrArg (truncatedHomChainComplex C D).X hq)).hom
              (((simplexToUnnormalized x).f (r + 1 - p.val)).hom
                (simplexGen (back p.castSucc ≫ v))))) =
      ∑ t : Fin (r - p.val + 2), secondTerm v (gradedSimplexPairing y x r) p t := by
  have hq' : r - p.val = q := by omega
  subst hq'
  have hSub : r - p.val + 1 = r + 1 - p.val := hq.symm
  have hEqBack :
      (eqToHom (congrArg (truncatedHomChainComplex C D).X hq)).hom
          (((simplexToUnnormalized x).f (r + 1 - p.val)).hom
            (simplexGen (back p.castSucc ≫ v))) =
        ((simplexToUnnormalized x).f (r - p.val + 1)).hom
          (simplexGen (seg p.val (r - p.val + 1) (by omega) ≫ v)) := by
    rw [← back_at_castSucc p, Category.assoc,
      simplexToUnnormalized_eqToHom_comp hSub x (back p.castSucc ≫ v)]
  rw [hEqBack]
  have hCommX :=
    ConcreteCategory.congr_hom ((simplexToUnnormalized x).comm (r - p.val + 1) (r - p.val))
      (simplexGen (seg p.val (r - p.val + 1) (by omega) ≫ v))
  change (((truncatedHomChainComplex C D).d (r - p.val + 1) (r - p.val)).hom
      (((simplexToUnnormalized x).f (r - p.val + 1)).hom _)) =
    ((simplexToUnnormalized x).f (r - p.val)).hom
      ((((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
        (freeStdSimplex.{v} n)).d (r - p.val + 1) (r - p.val)).hom _) at hCommX
  rw [hCommX, alternatingFace_d_simplexGen, map_sum]
  let rightHom :
      (truncatedHomChainComplex C D).X (r - p.val) →+ (truncatedHomChainComplex C E).X r :=
    truncatedHomMulCastHom C D E (show p.val + (r - p.val) = r by omega)
      (((simplexToUnnormalized y).f p.val).hom (simplexGen (front p.castSucc ≫ v)))
  change (-1 : ℤ) ^ p.val • rightHom (∑ t : Fin (r - p.val + 2), _) = _
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [rightHom, truncatedHomMulCastHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, secondTerm]
  rw [map_zsmul, truncatedHomMulCast_zsmul_right, smul_smul, ← pow_add,
    gradedSimplexPairing_eq y x (by omega)]
  rfl

/-- Generator-level chain-map equation `d(awGen y x v) = ∑_t (-1)^t • awGen y x (δ_t ≫ v)`. -/
theorem truncatedHom_d_awGen {C D E : ChainComplex V ℤ} {n r : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r + 1⦌ ⟶ ⦋n⦌) :
    (((truncatedHomChainComplex C E).d (r + 1) r).hom (awGen y x v)) =
      ∑ t : Fin (r + 2), (-1 : ℤ) ^ t.val • awGen y x (SimplexCategory.δ t ≫ v) := by
  refine boundary_chain_map v (gradedSimplexPairing y x (r + 1)) (gradedSimplexPairing y x r)
    ((truncatedHomChainComplex C E).d (r + 1) r).hom fun i ↦ ?_
  refine Fin.cases ?_ (fun p ↦ ?_) i
  · have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
    rw [frontBoundary, Fin.cases_zero, zero_add, h0, backBoundary, Fin.lastCases_castSucc]
    rw [gradedSimplexPairing_eq y x (show (0 : Fin (r + 1)).castSucc.val +
      (r + 1 - (0 : Fin (r + 1)).castSucc.val) = r + 1 from Nat.zero_add (r + 1))]
    rw [truncatedHom_d_mulCast_zero_succ]
    have hExp := aw_back_d_expand y x v (0 : Fin (r + 1)) (q := r)
      (show r + 1 - (0 : Fin (r + 1)).val = r + 1 from rfl)
    dsimp only [Fin.val_castSucc, Fin.val_zero, eqToHom_refl] at hExp ⊢
    rw [pow_zero, one_smul] at hExp
    exact hExp
  · rw [frontBoundary, Fin.cases_succ]
    by_cases hp : p.val = r
    · have hpLast : p.succ = Fin.last (r + 1) := by
        apply Fin.ext
        simp [hp]
      rw [hpLast, backBoundary, Fin.lastCases_last, add_zero, ← hpLast]
      rw [gradedSimplexPairing_eq y x (show (p.val + 1) + (r + 1 - (p.val + 1)) = r + 1 by omega)]
      have hZeroDeg : r + 1 - (p.val + 1) = 0 := by omega
      have hCast :
          truncatedHomMulCast (show (p.val + 1) + (r + 1 - (p.val + 1)) = r + 1 by omega)
              (((simplexToUnnormalized y).f (p.val + 1)).hom (simplexGen (front p.succ ≫ v)))
              (((simplexToUnnormalized x).f (r + 1 - (p.val + 1))).hom
                (simplexGen (back p.succ ≫ v))) =
            truncatedHomMulCast (show (p.val + 1) + 0 = r + 1 by omega)
              (((simplexToUnnormalized y).f (p.val + 1)).hom (simplexGen (front p.succ ≫ v)))
              ((eqToHom (congrArg (truncatedHomChainComplex C D).X hZeroDeg)).hom
                (((simplexToUnnormalized x).f (r + 1 - (p.val + 1))).hom
                  (simplexGen (back p.succ ≫ v)))) :=
        (truncatedHomMulCast_eqToHom_right hZeroDeg _ _ _ _).symm
      rw [hCast, truncatedHom_d_mulCast_succ_zero,
        truncatedHomMulCast_eqToHom_right hZeroDeg (by omega) (by omega)]
      exact aw_front_d_expand y x v p
    · let p' : Fin (r + 1) := ⟨p.val + 1, by omega⟩
      have hp'Val : p'.val = p.val + 1 := rfl
      have hpCast : p.succ = p'.castSucc := rfl
      have hq : r + 1 - p'.val = (r - p'.val) + 1 := by
        rw [hp'Val]
        omega
      rw [hpCast, backBoundary, Fin.lastCases_castSucc]
      rw [gradedSimplexPairing_eq y x
        (show (p.val + 1) + (r + 1 - (p.val + 1)) = r + 1 by omega)]
      have hCast :
          truncatedHomMulCast (show (p.val + 1) + (r + 1 - (p.val + 1)) = r + 1 by omega)
              (((simplexToUnnormalized y).f (p.val + 1)).hom
                (simplexGen (front p'.castSucc ≫ v)))
              (((simplexToUnnormalized x).f (r + 1 - (p.val + 1))).hom
                (simplexGen (back p'.castSucc ≫ v))) =
            truncatedHomMulCast
              (show (p.val + 1) + ((r - p'.val) + 1) = r + 1 by rw [hp'Val]; omega)
              (((simplexToUnnormalized y).f (p.val + 1)).hom
                (simplexGen (front p'.castSucc ≫ v)))
              ((eqToHom (congrArg (truncatedHomChainComplex C D).X hq)).hom
                (((simplexToUnnormalized x).f (r + 1 - p'.val)).hom
                  (simplexGen (back p'.castSucc ≫ v)))) :=
        (truncatedHomMulCast_eqToHom_right hq _ _ _ _).symm
      rw [hCast, truncatedHom_d_mulCast_succ_succ]
      congr 1
      · rw [truncatedHomMulCast_eqToHom_right hq (by omega)
          (by rw [hp'Val]; omega)]
        exact aw_front_d_expand y x v p
      · exact aw_back_d_expand y x v p' hq

/-- Degree-`r` component `(ℤ[Δ^n])_r ⟶ T(C, E)_r` of `awChainMap y x`. -/
def awChainMapHom {C D E : ChainComplex V ℤ} {n : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) (r : ℕ) :
    (freeStdSimplex.{v} n).obj (op ⦋r⦌) ⟶ (truncatedHomChainComplex C E).X r :=
  AddCommGrpCat.ofHom
    (FreeAbelianGroup.lift fun α ↦ awGen y x (SSet.stdSimplex.objEquiv.{v} α))

@[simp]
theorem awChainMapHom_simplexGen {C D E : ChainComplex V ℤ} {n r : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r⦌ ⟶ ⦋n⦌) :
    (awChainMapHom y x r).hom (simplexGen v) = awGen y x v :=
  (FreeAbelianGroup.lift_apply_of
    (fun α ↦ awGen y x (SSet.stdSimplex.objEquiv.{v} α))
    (SSet.stdSimplex.objEquiv.{v}.symm v)).trans
    (congrArg (awGen y x) (SSet.stdSimplex.objEquiv.{v}.apply_symm_apply v))

/-- Bundled strict Alexander–Whitney chain map `b(y, x) : K[ℤ[Δ^n]] ⟶ T(C, E)` associated to
`y ∈ A(D, E)_n` and `x ∈ A(C, D)_n`. -/
def awChainMap {C D E : ChainComplex V ℤ} {n : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
        (freeStdSimplex.{v} n) ⟶
      truncatedHomChainComplex C E where
  f r := awChainMapHom y x r
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    refine freeStdSimplex_obj_hom_ext fun v ↦ ?_
    change ((truncatedHomChainComplex C E).d (j + 1) j).hom
        ((awChainMapHom y x (j + 1)).hom (simplexGen v)) =
      (awChainMapHom y x j).hom
        ((((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{v}).obj
          (freeStdSimplex.{v} n)).d (j + 1) j).hom (simplexGen v))
    rw [awChainMapHom_simplexGen, truncatedHom_d_awGen, alternatingFace_d_simplexGen, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_zsmul, awChainMapHom_simplexGen]

@[simp]
theorem awChainMap_f_simplexGen {C D E : ChainComplex V ℤ} {n r : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌))
    (v : ⦋r⦌ ⟶ ⦋n⦌) :
    ((awChainMap y x).f r).hom (simplexGen v) = awGen y x v :=
  awChainMapHom_simplexGen y x v

/-- `awChainMap y x` vanishes on all degenerate generators (`PInfty ≫ awChainMap y x = awChainMap y x`). -/
theorem degeneraciesVanish_awChainMap {C D E : ChainComplex V ℤ} {n : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) (r : ℕ) :
    AlgebraicTopology.DoldKan.DegeneraciesVanish
      (X := freeStdSimplex.{v} n) (n := r) ((awChainMap y x).f r) := by
  cases r with
  | zero =>
    exact (AlgebraicTopology.DoldKan.degeneraciesVanish_zero_iff_true _).2 trivial
  | succ k =>
    rw [AlgebraicTopology.DoldKan.degeneraciesVanish_succ_iff]
    intro t
    refine freeStdSimplex_obj_hom_ext fun w ↦ ?_
    change ((awChainMap y x).f (k + 1)).hom
      (((freeStdSimplex.{v} n).map (SimplexCategory.σ t).op).hom (simplexGen w)) = 0
    rw [freeStdSimplex_map_simplexGen, awChainMap_f_simplexGen]
    refine aw_zero_of_repeat (SimplexCategory.σ t ≫ w) t ?_ (gradedSimplexPairing y x (k + 1))
      fun {a b} u₁ u₂ hNotInj ↦ ?_
    · change w.toOrderHom ((SimplexCategory.σ t).toOrderHom t.castSucc) =
        w.toOrderHom ((SimplexCategory.σ t).toOrderHom t.succ)
      have hσ : (SimplexCategory.σ t).toOrderHom t.castSucc =
          (SimplexCategory.σ t).toOrderHom t.succ := by
        change t.predAbove t.castSucc = t.predAbove t.succ
        simp
      rw [hσ]
    · by_cases hab : a + b = k + 1
      · rw [gradedSimplexPairing_eq y x hab]
        rcases hNotInj with h₁ | h₂
        · rw [simplexToUnnormalized_eq_zero_of_not_injective y u₁ h₁,
            truncatedHomMulCast_zero_left]
        · rw [simplexToUnnormalized_eq_zero_of_not_injective x u₂ h₂,
            truncatedHomMulCast_zero_right]
      · exact dite_eq_right hab

theorem PInfty_comp_awChainMap {C D E : ChainComplex V ℤ} {n : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    AlgebraicTopology.DoldKan.PInfty ≫ awChainMap y x = awChainMap y x :=
  PInfty_comp_eq_self_of_degeneraciesVanish (awChainMap y x)
    (degeneraciesVanish_awChainMap y x)

/-- Joint composition `n`-simplex in `A(C, E)_n` obtained by transporting `awChainMap y x` back
across `simplexUnnormalizedChainMapEquiv`. -/
def mappingSimplicialSetCompSimplex {C D E : ChainComplex V ℤ} {n : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    (mappingSimplicialAbelianGroup C E).obj (op ⦋n⦌) :=
  (simplexUnnormalizedChainMapEquiv C E n).symm
    ⟨awChainMap y x, degeneraciesVanish_awChainMap y x⟩

/-- The unnormalized simplex-chain map of `mappingSimplicialSetCompSimplex y x` is literally
`awChainMap y x`. -/
@[simp]
theorem simplexToUnnormalized_compSimplex {C D E : ChainComplex V ℤ} {n : ℕ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    simplexToUnnormalized (mappingSimplicialSetCompSimplex y x) = awChainMap y x := by
  have h := (simplexUnnormalizedChainMapEquiv C E n).apply_symm_apply
    ⟨awChainMap y x, degeneraciesVanish_awChainMap y x⟩
  exact congrArg Subtype.val h

/-- Naturality of `mappingSimplicialSetCompSimplex` in all ordinal parameter morphisms
`θ : ⦋m⦌ ⟶ ⦋n⦌`. -/
theorem mappingSimplicialSetCompSimplex_map {C D E : ChainComplex V ℤ} {m n : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    ((mappingSimplicialAbelianGroup C E).map θ.op).hom
        (mappingSimplicialSetCompSimplex y x) =
      mappingSimplicialSetCompSimplex
        (((mappingSimplicialAbelianGroup D E).map θ.op).hom y)
        (((mappingSimplicialAbelianGroup C D).map θ.op).hom x) := by
  apply (simplexUnnormalizedChainMapEquiv C E m).injective
  apply Subtype.ext
  apply HomologicalComplex.hom_ext
  intro r
  refine freeStdSimplex_obj_hom_ext fun v ↦ ?_
  change ((simplexToUnnormalized (((mappingSimplicialAbelianGroup C E).map θ.op).hom
      (mappingSimplicialSetCompSimplex y x))).f r).hom (simplexGen v) =
    ((simplexToUnnormalized (mappingSimplicialSetCompSimplex _ _)).f r).hom (simplexGen v)
  rw [simplexToUnnormalized_map_simplexGen, simplexToUnnormalized_compSimplex,
    simplexToUnnormalized_compSimplex, awChainMap_f_simplexGen, awChainMap_f_simplexGen,
    awGen_eq_sum, awGen_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [simplexToUnnormalized_map_simplexGen, simplexToUnnormalized_map_simplexGen,
    Category.assoc, Category.assoc]

/-- Pointwise extensionality for morphisms of simplicial sets (`SSet.{v}`). -/
theorem sset_hom_ext {X Y : SSet.{v}} {f g : X ⟶ Y}
    (h : ∀ (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ), f.app Δ x = g.app Δ x) : f = g := by
  apply NatTrans.ext
  funext Δ
  apply ConcreteCategory.hom_ext
  exact h Δ

private theorem truncatedHomMulCast_eqToHom_both {C D E : ChainComplex V ℤ}
    {p₁ p₂ q₁ q₂ r : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (hpq₁ : p₁ + q₁ = r) (hpq₂ : p₂ + q₂ = r)
    (g : (truncatedHomChainComplex D E).X p₁)
    (f : (truncatedHomChainComplex C D).X q₁) :
    truncatedHomMulCast hpq₂
        ((eqToHom (congrArg (truncatedHomChainComplex D E).X hp)).hom g)
        ((eqToHom (congrArg (truncatedHomChainComplex C D).X hq)).hom f) =
      truncatedHomMulCast hpq₁ g f := by
  subst hp hq
  rfl

/-- Outer-first joint simplicial composition morphism
`mappingSimplicialSet D E ⊗ mappingSimplicialSet C D ⟶ mappingSimplicialSet C E`. -/
def mappingSimplicialSetOuterComp (C D E : ChainComplex V ℤ) :
    mappingSimplicialSet D E ⊗ mappingSimplicialSet C D ⟶ mappingSimplicialSet C E where
  app Δ := ↾fun (p : (mappingSimplicialSet D E).obj Δ × (mappingSimplicialSet C D).obj Δ) ↦
    mappingSimplicialSetCompSimplex (n := Δ.unop.len) p.1 p.2
  naturality Δ₁ Δ₂ α := by
    apply ConcreteCategory.hom_ext
    intro p
    simp only [CategoryTheory.types_comp_apply, Functor.Monoidal.tensorObj_map]
    exact (mappingSimplicialSetCompSimplex_map α.unop p.1 p.2).symm

/-- Forward-order swapped cartesian enrichment composition morphism
`mappingSimplicialSet C D ⊗ mappingSimplicialSet D E ⟶ mappingSimplicialSet C E`. -/
def mappingSimplicialSetComp (C D E : ChainComplex V ℤ) :
    mappingSimplicialSet C D ⊗ mappingSimplicialSet D E ⟶ mappingSimplicialSet C E where
  app Δ := ↾fun (p : (mappingSimplicialSet C D).obj Δ × (mappingSimplicialSet D E).obj Δ) ↦
    mappingSimplicialSetCompSimplex (n := Δ.unop.len) p.2 p.1
  naturality Δ₁ Δ₂ α := by
    apply ConcreteCategory.hom_ext
    intro p
    simp only [CategoryTheory.types_comp_apply, Functor.Monoidal.tensorObj_map]
    exact (mappingSimplicialSetCompSimplex_map α.unop p.2 p.1).symm

@[simp]
theorem braiding_comp_mappingSimplicialSetOuterComp (C D E : ChainComplex V ℤ) :
    (β_ (mappingSimplicialSet C D) (mappingSimplicialSet D E)).hom ≫
        mappingSimplicialSetOuterComp C D E =
      mappingSimplicialSetComp C D E := by
  refine sset_hom_ext fun Δ p ↦ ?_
  rw [NatTrans.comp_app, CategoryTheory.types_comp_apply]
  have hBraid :
      ((β_ (mappingSimplicialSet C D) (mappingSimplicialSet D E)).hom.app Δ) p = (p.2, p.1) := by
    have h1 := congrArg (fun η ↦ η.app Δ p)
      (CartesianMonoidalCategory.braiding_hom_fst
        (mappingSimplicialSet C D) (mappingSimplicialSet D E))
    have h2 := congrArg (fun η ↦ η.app Δ p)
      (CartesianMonoidalCategory.braiding_hom_snd
        (mappingSimplicialSet C D) (mappingSimplicialSet D E))
    simp only [NatTrans.comp_app, CategoryTheory.types_comp_apply,
      Functor.Monoidal.fst_app, Functor.Monoidal.snd_app] at h1 h2
    exact Prod.ext h1 h2
  rw [hBraid]
  rfl

/-- Strict associativity of `mappingSimplicialSetCompSimplex` on triples `(z, y, x)`. -/
theorem mappingSimplicialSetCompSimplex_assoc {C D E W : ChainComplex V ℤ} {n : ℕ}
    (z : (mappingSimplicialAbelianGroup E W).obj (op ⦋n⦌))
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋n⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    mappingSimplicialSetCompSimplex (mappingSimplicialSetCompSimplex z y) x =
      mappingSimplicialSetCompSimplex z (mappingSimplicialSetCompSimplex y x) := by
  apply (simplexUnnormalizedChainMapEquiv C W n).injective
  apply Subtype.ext
  apply HomologicalComplex.hom_ext
  intro r
  refine freeStdSimplex_obj_hom_ext fun v ↦ ?_
  change ((simplexToUnnormalized (mappingSimplicialSetCompSimplex _ x)).f r).hom (simplexGen v) =
    ((simplexToUnnormalized (mappingSimplicialSetCompSimplex z _)).f r).hom (simplexGen v)
  rw [simplexToUnnormalized_compSimplex, simplexToUnnormalized_compSimplex,
    awChainMap_f_simplexGen, awChainMap_f_simplexGen, awGen_eq_sum, awGen_eq_sum]
  let F : CutPair r → (truncatedHomChainComplex C W).X r := fun c ↦
    truncatedHomMulCast (show c.val.1.val + (r - c.val.1.val) = r by have := c.val.1.is_lt; omega)
      (((simplexToUnnormalized z).f c.val.1.val).hom
        (simplexGen (seg 0 c.val.1.val (by have := c.val.1.is_lt; omega) ≫ v)))
      (truncatedHomMulCast
        (show (c.val.2.val - c.val.1.val) + (r - c.val.2.val) = r - c.val.1.val by
          have := c.property; have := c.val.2.is_lt; omega)
        (((simplexToUnnormalized y).f (c.val.2.val - c.val.1.val)).hom
          (simplexGen (seg c.val.1.val (c.val.2.val - c.val.1.val)
            (by have := c.property; have := c.val.2.is_lt; omega) ≫ v)))
        (((simplexToUnnormalized x).f (r - c.val.2.val)).hom
          (simplexGen (seg c.val.2.val (r - c.val.2.val)
            (by have := c.val.2.is_lt; omega) ≫ v))))
  have hLHS :
      (∑ j : Fin (r + 1),
        truncatedHomMulCast (show j.val + (r - j.val) = r by omega)
          (((simplexToUnnormalized (mappingSimplicialSetCompSimplex z y)).f j.val).hom
            (simplexGen (front j ≫ v)))
          (((simplexToUnnormalized x).f (r - j.val)).hom
            (simplexGen (back j ≫ v)))) =
        ∑ c : OuterCuts r, F (outerEquiv r c) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [simplexToUnnormalized_compSimplex, awChainMap_f_simplexGen, awGen_eq_sum]
    let leftHom :
        (truncatedHomChainComplex D W).X j.val →+ (truncatedHomChainComplex C W).X r :=
      (truncatedHomMulCastHom C D W (show j.val + (r - j.val) = r by omega)).flip
        (((simplexToUnnormalized x).f (r - j.val)).hom (simplexGen (back j ≫ v)))
    change leftHom (∑ i : Fin (j.val + 1), _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [leftHom, AddMonoidHom.flip_apply, truncatedHomMulCastHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, F, outerEquiv, Equiv.coe_fn_mk]
    have hSeg1 :
        seg (r := j.val) 0 i.val (by omega) ≫
          seg (r := r) 0 j.val (by omega) =
        seg (r := r) 0 i.val (by omega) :=
      seg_comp _ _
    have hSeg2 :
        seg (r := j.val) i.val (j.val - i.val) (by omega) ≫
          seg (r := r) 0 j.val (by omega) =
        seg (r := r) i.val (j.val - i.val) (by omega) := by
      simpa only [Nat.zero_add] using
        seg_comp (r := r) (b := j.val) (a := i.val) (c := 0) (d := j.val - i.val)
          (by omega) (by omega)
    rw [truncatedHomMulCast_assoc (qs := r - i.val) (by omega) (by omega) (by omega) (by omega)]
    dsimp only [front, back]
    rw [← Category.assoc (seg (r := j.val) 0 i.val (by omega))
          (seg (r := r) 0 j.val (by omega)), hSeg1,
      ← Category.assoc (seg (r := j.val) i.val (j.val - i.val) (by omega))
          (seg (r := r) 0 j.val (by omega)), hSeg2]
  have hRHS :
      (∑ i : Fin (r + 1),
        truncatedHomMulCast (show i.val + (r - i.val) = r by omega)
          (((simplexToUnnormalized z).f i.val).hom (simplexGen (front i ≫ v)))
          (((simplexToUnnormalized (mappingSimplicialSetCompSimplex y x)).f (r - i.val)).hom
            (simplexGen (back i ≫ v)))) =
        ∑ c : InnerCuts r, F (innerEquiv r c) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [simplexToUnnormalized_compSimplex, awChainMap_f_simplexGen, awGen_eq_sum]
    let rightHom :
        (truncatedHomChainComplex C E).X (r - i.val) →+ (truncatedHomChainComplex C W).X r :=
      truncatedHomMulCastHom C E W (show i.val + (r - i.val) = r by omega)
        (((simplexToUnnormalized z).f i.val).hom (simplexGen (front i ≫ v)))
    change rightHom (∑ l : Fin (r - i.val + 1), _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [rightHom, truncatedHomMulCastHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      F, innerEquiv, Equiv.coe_fn_mk]
    have hSub1 : i.val + l.val - i.val = l.val := by omega
    have hSub2 : r - (i.val + l.val) = r - i.val - l.val := by omega
    have hSeg1 :
        seg (r := r - i.val) 0 l.val (by omega) ≫
          seg (r := r) i.val (r - i.val) (by omega) =
        seg (r := r) i.val l.val (by omega) := by
      simpa only [Nat.add_zero] using
        seg_comp (r := r) (b := r - i.val) (a := 0) (c := i.val) (d := l.val)
          (by omega) (by omega)
    have hSeg2 :
        seg (r := r - i.val) l.val (r - i.val - l.val) (by omega) ≫
          seg (r := r) i.val (r - i.val) (by omega) =
        seg (r := r) (i.val + l.val) (r - i.val - l.val) (by omega) :=
      seg_comp _ _
    dsimp only [front, back]
    rw [← Category.assoc _ (seg i.val (r - i.val) _), hSeg1,
      ← Category.assoc _ (seg i.val (r - i.val) _), hSeg2]
    congr 1
    have hY :
        ((simplexToUnnormalized y).f (i.val + l.val - i.val)).hom
            (simplexGen (seg i.val (i.val + l.val - i.val) (by omega) ≫ v)) =
          (eqToHom (congrArg (truncatedHomChainComplex D E).X hSub1.symm)).hom
            (((simplexToUnnormalized y).f l.val).hom
              (simplexGen (seg i.val l.val (by omega) ≫ v))) := by
      have hEqSeg :
          seg (r := r) i.val (i.val + l.val - i.val) (by omega) =
            eqToHom (congrArg SimplexCategory.mk hSub1) ≫
              seg (r := r) i.val l.val (by omega) := by
        ext k : 3; apply Fin.ext; simp [SimplexCategory.comp_toOrderHom]
      rw [hEqSeg, Category.assoc]
      exact simplexToUnnormalized_eqToHom_comp hSub1 y _
    have hX :
        ((simplexToUnnormalized x).f (r - (i.val + l.val))).hom
            (simplexGen (seg (i.val + l.val) (r - (i.val + l.val)) (by omega) ≫ v)) =
          (eqToHom (congrArg (truncatedHomChainComplex C D).X hSub2.symm)).hom
            (((simplexToUnnormalized x).f (r - i.val - l.val)).hom
              (simplexGen (seg (i.val + l.val) (r - i.val - l.val) (by omega) ≫ v))) := by
      have hEqSeg :
          seg (r := r) (i.val + l.val) (r - (i.val + l.val)) (by omega) =
            eqToHom (congrArg SimplexCategory.mk hSub2) ≫
              seg (r := r) (i.val + l.val) (r - i.val - l.val) (by omega) := by
        ext k : 3; apply Fin.ext; simp [SimplexCategory.comp_toOrderHom]
      rw [hEqSeg, Category.assoc]
      exact simplexToUnnormalized_eqToHom_comp hSub2 x _
    rw [hY, hX, truncatedHomMulCast_eqToHom_both hSub1.symm hSub2.symm (by omega) (by omega)]
  rw [hLHS, hRHS]
  exact cut_sum_eq F

/-- Degree-zero compatibility with `vertexAddEquivHom`: composing two vertices `y ∈ A(D, E)_0` and
`x ∈ A(C, D)_0` yields `vertexAddEquivHom C D x ≫ vertexAddEquivHom D E y`. -/
@[simp]
theorem vertexAddEquivHom_compSimplex {C D E : ChainComplex V ℤ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋0⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋0⦌)) :
    vertexAddEquivHom C E (mappingSimplicialSetCompSimplex y x) =
      vertexAddEquivHom C D x ≫ vertexAddEquivHom D E y := by
  have h0 := simplexToUnnormalized_zero_simplexGen (mappingSimplicialSetCompSimplex y x) (𝟙 ⦋0⦌)
  rw [op_id, (mappingSimplicialAbelianGroup C E).map_id, AddCommGrpCat.id_apply,
    simplexToUnnormalized_compSimplex, awChainMap_f_simplexGen, awGen_eq_sum] at h0
  rw [Fin.sum_univ_one] at h0
  dsimp only [Fin.val_zero] at h0
  have hFront : front (0 : Fin 1) ≫ 𝟙 ⦋0⦌ = 𝟙 ⦋0⦌ := by
    ext k : 3; apply Fin.ext; simp [front]
  have hBack : back (0 : Fin 1) ≫ 𝟙 ⦋0⦌ = 𝟙 ⦋0⦌ := by
    ext k : 3; apply Fin.ext; simp [back]
  rw [hFront, hBack, simplexToUnnormalized_zero_simplexGen,
    simplexToUnnormalized_zero_simplexGen, op_id,
    (mappingSimplicialAbelianGroup D E).map_id,
    (mappingSimplicialAbelianGroup C D).map_id] at h0
  change truncatedHomMulCast rfl
      (truncatedHomOfHom (vertexAddEquivHom D E y))
      (truncatedHomOfHom (vertexAddEquivHom C D x)) =
    truncatedHomOfHom (vertexAddEquivHom C E (mappingSimplicialSetCompSimplex y x)) at h0
  rw [truncatedHomMulCast_rfl, truncatedHomMul_ofHom] at h0
  have hCoch := congrArg (truncatedHomToCochain C E 0) h0.symm
  rw [truncatedHomToCochain_ofHom, truncatedHomToCochain_ofHom] at hCoch
  apply (negToCochainHomAddEquiv C E).injective
  ext p : 2
  have hV := CochainComplex.HomComplex.Cochain.congr_v hCoch p p (add_zero p)
  simpa [negToCochainHomAddEquiv] using hV

/-- Constant `n`-simplex in `A(C, D)_n` associated to an original chain map `φ : C ⟶ D`. -/
def constSimplex {C D : ChainComplex V ℤ} (φ : C ⟶ D) (n : ℕ) :
    (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌) :=
  ((mappingSimplicialAbelianGroup C D).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).hom
    ((vertexAddEquivHom C D).symm φ)

@[simp]
theorem simplexToUnnormalized_constSimplex_zero {C D : ChainComplex V ℤ}
    (φ : C ⟶ D) {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) :
    ((simplexToUnnormalized (constSimplex φ n)).f 0).hom (simplexGen v) =
      truncatedHomOfHom φ := by
  dsimp only [constSimplex]
  rw [simplexToUnnormalized_map_simplexGen]
  have hConst : v ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    rw [SimplexCategory.eq_const_to_zero (v ≫ _), SimplexCategory.const_eq_id]
  rw [hConst, simplexToUnnormalized_zero_simplexGen, op_id,
    (mappingSimplicialAbelianGroup C D).map_id, AddCommGrpCat.id_apply,
    AddEquiv.apply_symm_apply]

@[simp]
theorem simplexToUnnormalized_constSimplex_succ {C D : ChainComplex V ℤ}
    (φ : C ⟶ D) {n k : ℕ} (v : ⦋k + 1⦌ ⟶ ⦋n⦌) :
    ((simplexToUnnormalized (constSimplex φ n)).f (k + 1)).hom (simplexGen v) = 0 := by
  dsimp only [constSimplex]
  rw [simplexToUnnormalized_map_simplexGen]
  refine simplexToUnnormalized_eq_zero_of_not_injective _ _ fun hInj ↦ ?_
  have hEq : (v ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom 0 =
      (v ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom 1 := by
    apply Fin.ext
    have h0 := ((v ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom 0).is_lt
    have h1 := ((v ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom 1).is_lt
    change _ < 1 at h0 h1
    omega
  have h01 : (0 : Fin (k + 2)) = (1 : Fin (k + 2)) := hInj hEq
  exact Fin.zero_ne_one h01

/-- Composing any `n`-simplex `x ∈ A(C, D)_n` on the outside with `constSimplex ψ n` agrees
literally with `mappingSimplicialSetPostcomp C ψ` (`mappingSimplicialPostcomp C ψ`). -/
@[simp]
theorem mappingSimplicialSetCompSimplex_const_left (C : ChainComplex V ℤ)
    {D D' : ChainComplex V ℤ} (ψ : D ⟶ D') {n : ℕ}
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    mappingSimplicialSetCompSimplex (constSimplex ψ n) x =
      ((mappingSimplicialPostcomp C ψ).app (op ⦋n⦌)).hom x := by
  apply (simplexUnnormalizedChainMapEquiv C D' n).injective
  apply Subtype.ext
  apply HomologicalComplex.hom_ext
  intro r
  refine freeStdSimplex_obj_hom_ext fun v ↦ ?_
  change ((simplexToUnnormalized (mappingSimplicialSetCompSimplex _ x)).f r).hom (simplexGen v) =
    ((simplexToUnnormalized (((mappingSimplicialPostcomp C ψ).app (op ⦋n⦌)).hom x)).f r).hom
      (simplexGen v)
  rw [simplexToUnnormalized_compSimplex, awChainMap_f_simplexGen, awGen_eq_sum,
    Fin.sum_univ_succ, Finset.sum_eq_zero]
  · rw [add_zero]
    have hTerm :
        truncatedHomMulCast
            (show (0 : Fin (r + 1)).val + (r - (0 : Fin (r + 1)).val) = r by omega)
            (((simplexToUnnormalized (constSimplex ψ n)).f (0 : Fin (r + 1)).val).hom
              (simplexGen (front (0 : Fin (r + 1)) ≫ v)))
            (((simplexToUnnormalized x).f (r - (0 : Fin (r + 1)).val)).hom
              (simplexGen (back (0 : Fin (r + 1)) ≫ v))) =
          truncatedHomMulCast (Nat.zero_add r) (truncatedHomOfHom ψ)
            (((simplexToUnnormalized x).f r).hom (simplexGen v)) := by
      have hb0 : back (0 : Fin (r + 1)) ≫ v = v := by
        have hbEq : back (0 : Fin (r + 1)) = 𝟙 ⦋r⦌ := back_zero r
        dsimp only [Fin.val_zero, Nat.sub_zero] at hbEq ⊢
        rw [hbEq, Category.id_comp]
      dsimp only [Fin.val_zero, Nat.sub_zero] at hb0 ⊢
      rw [hb0, simplexToUnnormalized_constSimplex_zero]
    rw [hTerm, truncatedHomMulCast_ofHom_left_eq_postcomp C ψ (Nat.zero_add r)]
    dsimp only [mappingSimplicialPostcomp]
    rw [simplexToUnnormalized_Γ_map]
    rfl
  · intro i _
    dsimp only [Fin.val_succ]
    rw [simplexToUnnormalized_constSimplex_succ, truncatedHomMulCast_zero_left]

/-- Composing any `n`-simplex `y ∈ A(C, D)_n` on the inside with `constSimplex φ n` agrees
literally with `mappingSimplicialSetPrecomp φ D` (`mappingSimplicialPrecomp φ D`). -/
@[simp]
theorem mappingSimplicialSetCompSimplex_const_right {C' C : ChainComplex V ℤ}
    (φ : C' ⟶ C) (D : ChainComplex V ℤ) {n : ℕ}
    (y : (mappingSimplicialAbelianGroup C D).obj (op ⦋n⦌)) :
    mappingSimplicialSetCompSimplex y (constSimplex φ n) =
      ((mappingSimplicialPrecomp φ D).app (op ⦋n⦌)).hom y := by
  apply (simplexUnnormalizedChainMapEquiv C' D n).injective
  apply Subtype.ext
  apply HomologicalComplex.hom_ext
  intro r
  refine freeStdSimplex_obj_hom_ext fun v ↦ ?_
  change ((simplexToUnnormalized (mappingSimplicialSetCompSimplex y _)).f r).hom (simplexGen v) =
    ((simplexToUnnormalized (((mappingSimplicialPrecomp φ D).app (op ⦋n⦌)).hom y)).f r).hom
      (simplexGen v)
  rw [simplexToUnnormalized_compSimplex, awChainMap_f_simplexGen, awGen_eq_sum,
    Fin.sum_univ_castSucc, Finset.sum_eq_zero]
  · rw [zero_add]
    dsimp only [Fin.val_last]
    have hSub : r - r = 0 := Nat.sub_self r
    have hZero :
        ((simplexToUnnormalized (constSimplex φ n)).f (r - r)).hom
            (simplexGen (back (Fin.last r) ≫ v)) =
          (eqToHom (congrArg (truncatedHomChainComplex C' C).X hSub.symm)).hom
            (truncatedHomOfHom φ) := by
      have hEqSeg :
          back (Fin.last r) ≫ v =
            eqToHom (congrArg SimplexCategory.mk hSub) ≫
              (eqToHom (congrArg SimplexCategory.mk hSub.symm) ≫ back (Fin.last r) ≫ v) := by
        simp
      rw [hEqSeg, simplexToUnnormalized_eqToHom_comp hSub (constSimplex φ n) _,
        simplexToUnnormalized_constSimplex_zero]
    rw [hZero, truncatedHomMulCast_eqToHom_right hSub.symm (Nat.add_zero r) (by omega),
      front_last, id_comp,
      truncatedHomMulCast_ofHom_right_eq_precomp φ (Nat.add_zero r)]
    dsimp only [mappingSimplicialPrecomp]
    rw [simplexToUnnormalized_Γ_map]
    rfl
  · intro i _
    dsimp only [Fin.val_castSucc]
    have hk : ∃ k : ℕ, r - i.val = k + 1 := ⟨r - i.val - 1, by have := i.is_lt; omega⟩
    obtain ⟨k, hk⟩ := hk
    have hZero :
        ((simplexToUnnormalized (constSimplex φ n)).f (r - i.val)).hom
            (simplexGen (back i.castSucc ≫ v)) = 0 := by
      have hEqSeg :
          back i.castSucc ≫ v =
            eqToHom (congrArg SimplexCategory.mk hk) ≫
              (eqToHom (congrArg SimplexCategory.mk hk.symm) ≫ back i.castSucc ≫ v) := by
        simp
      rw [hEqSeg, simplexToUnnormalized_eqToHom_comp hk (constSimplex φ n) _,
        simplexToUnnormalized_constSimplex_succ, map_zero]
    rw [hZero, truncatedHomMulCast_zero_right]

/-- Degree-one parameter formula on `K[ℤ[Δ^1]]` (`b([0, 1]) = m(a_y[0], a_x[0, 1]) + m(a_y[0, 1], a_x[1])`). -/
theorem awGen_one_id {C D E : ChainComplex V ℤ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋1⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋1⦌)) :
    awGen y x (𝟙 ⦋1⦌) =
      truncatedHomMulCast (Nat.zero_add 1)
          (((simplexToUnnormalized y).f 0).hom (simplexGen (SimplexCategory.δ (1 : Fin 2))))
          (((simplexToUnnormalized x).f 1).hom (simplexGen (𝟙 ⦋1⦌))) +
        truncatedHomMulCast (Nat.add_zero 1)
          (((simplexToUnnormalized y).f 1).hom (simplexGen (𝟙 ⦋1⦌)))
          (((simplexToUnnormalized x).f 0).hom (simplexGen (SimplexCategory.δ (0 : Fin 2)))) := by
  rw [awGen_eq_sum, Fin.sum_univ_two]
  have hf0 : front (0 : Fin 2) ≫ 𝟙 ⦋1⦌ = SimplexCategory.δ (1 : Fin 2) := by
    rw [Category.comp_id]
    ext k : 3
    have hk : k.val < 1 := by
      change k.val < (0 : Fin 2).val + 1
      exact k.is_lt
    have hk0 : k = 0 := Fin.ext (by change k.val = 0; omega)
    subst hk0
    apply Fin.ext
    simp [front, delta_val]
  have hb0 : back (0 : Fin 2) ≫ 𝟙 ⦋1⦌ = 𝟙 ⦋1⦌ := by
    rw [Category.comp_id]
    exact back_zero 1
  have hf1 : front (1 : Fin 2) ≫ 𝟙 ⦋1⦌ = 𝟙 ⦋1⦌ := by
    rw [Category.comp_id]
    exact front_last 1
  have hb1 : back (1 : Fin 2) ≫ 𝟙 ⦋1⦌ = SimplexCategory.δ (0 : Fin 2) := by
    rw [Category.comp_id]
    ext k : 3
    have hk : k.val < 1 := by
      change k.val < (1 - (1 : Fin 2).val) + 1
      exact k.is_lt
    have hk0 : k = 0 := Fin.ext (by change k.val = 0; omega)
    subst hk0
    apply Fin.ext
    simp [back, delta_val]
  congr 1
  · rw [hf0, hb0]
    rfl
  · rw [hf1, hb1]
    rfl

/-- Normalized degree-one cochain readout of `mappingSimplicialSetCompSimplex y x`:
`(oneReadout C E)(y ∘ x) = (oneReadout C D x).comp (ofHom y(0)) + (ofHom x(1)).comp (oneReadout D E y)`. -/
theorem oneReadout_compSimplex {C D E : ChainComplex V ℤ}
    (y : (mappingSimplicialAbelianGroup D E).obj (op ⦋1⦌))
    (x : (mappingSimplicialAbelianGroup C D).obj (op ⦋1⦌)) :
    (oneReadout C E).hom (mappingSimplicialSetCompSimplex y x) =
      ((oneReadout C D).hom x).comp
          (CochainComplex.HomComplex.Cochain.ofHom
            (negToCochainMap
              (vertexAddEquivHom D E
                (((mappingSimplicialAbelianGroup D E).δ (1 : Fin 2)).hom y))))
          (add_zero (-1)) +
        (CochainComplex.HomComplex.Cochain.ofHom
            (negToCochainMap
              (vertexAddEquivHom C D
                (((mappingSimplicialAbelianGroup C D).δ (0 : Fin 2)).hom x)))).comp
          ((oneReadout D E).hom y)
          (zero_add (-1)) := by
  have h1 := truncatedHomToCochain_simplexToUnnormalized_one
    (mappingSimplicialSetCompSimplex y x) (𝟙 ⦋1⦌)
  rw [op_id, (mappingSimplicialAbelianGroup C E).map_id, AddCommGrpCat.id_apply,
    simplexToUnnormalized_compSimplex, awChainMap_f_simplexGen, awGen_one_id] at h1
  rw [← h1, truncatedHomToCochain_add, truncatedHomToCochain_mulCast,
    truncatedHomToCochain_mulCast, simplexToUnnormalized_zero_simplexGen,
    simplexToUnnormalized_zero_simplexGen, truncatedHomToCochain_ofHom,
    truncatedHomToCochain_ofHom, truncatedHomToCochain_simplexToUnnormalized_one,
    truncatedHomToCochain_simplexToUnnormalized_one, op_id,
    (mappingSimplicialAbelianGroup C D).map_id,
    (mappingSimplicialAbelianGroup D E).map_id]
  rfl

end JointSimplicialComposition

/-! ### Section 4: Locally Kan `SSet`-enriched category and coherent nerve quasicategory -/

section SimplicialEnrichment

open EnrichedCategory

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- `SimplicialCategory` (`EnrichedOrdinaryCategory SSet.{v}`) structure on `ChainComplex V ℤ`
whose hom objects are `mappingSimplicialSet C D` and whose composition is
`mappingSimplicialSetComp` (activated locally via `letI` without registering a global instance on
Mathlib's `ChainComplex V ℤ`). -/
@[instance_reducible]
def chainComplexSimplicialCategory (V : Type u) [Category.{v} V] [Preadditive V] :
    SimplicialCategory (ChainComplex V ℤ) where
  Hom := mappingSimplicialSet
  id C := (SSet.unitHomEquiv (mappingSimplicialSet C C)).symm
    ((vertexAddEquivHom C C).symm (𝟙 C))
  comp := mappingSimplicialSetComp
  id_comp C D := by
    refine sset_hom_ext fun Δ y ↦ ?_
    change mappingSimplicialSetCompSimplex (n := Δ.unop.len) y
        (constSimplex (𝟙 C) Δ.unop.len) = y
    rw [mappingSimplicialSetCompSimplex_const_right, mappingSimplicialPrecomp_id]
    rfl
  comp_id C D := by
    refine sset_hom_ext fun Δ x ↦ ?_
    change mappingSimplicialSetCompSimplex (n := Δ.unop.len)
        (constSimplex (𝟙 D) Δ.unop.len) x = x
    rw [mappingSimplicialSetCompSimplex_const_left, mappingSimplicialPostcomp_id]
    rfl
  assoc C D E W :=
    sset_hom_ext fun Δ p ↦
      (mappingSimplicialSetCompSimplex_assoc (n := Δ.unop.len) p.2.2 p.2.1 p.1).symm
  homEquiv {C D} :=
    (vertexAddEquivHom C D).symm.toEquiv.trans
      (SSet.unitHomEquiv (mappingSimplicialSet C D)).symm
  homEquiv_id _ := rfl
  homEquiv_comp {C D E} f g := by
    apply (SSet.unitHomEquiv (mappingSimplicialSet C E)).injective
    have hLHS :
        SSet.unitHomEquiv (mappingSimplicialSet C E)
          (((vertexAddEquivHom C E).symm.toEquiv.trans
            (SSet.unitHomEquiv (mappingSimplicialSet C E)).symm) (f ≫ g)) =
        (vertexAddEquivHom C E).symm (f ≫ g) :=
      (SSet.unitHomEquiv (mappingSimplicialSet C E)).apply_symm_apply _
    rw [hLHS]
    change (vertexAddEquivHom C E).symm (f ≫ g) =
      mappingSimplicialSetCompSimplex
        (((mappingSimplicialAbelianGroup D E).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).hom
          ((vertexAddEquivHom D E).symm g))
        (((mappingSimplicialAbelianGroup C D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).hom
          ((vertexAddEquivHom C D).symm f))
    rw [SimplexCategory.const_eq_id, op_id,
      (mappingSimplicialAbelianGroup D E).map_id,
      (mappingSimplicialAbelianGroup C D).map_id,
      AddCommGrpCat.id_apply, AddCommGrpCat.id_apply]
    apply (vertexAddEquivHom C E).injective
    rw [AddEquiv.apply_symm_apply, vertexAddEquivHom_compSimplex,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Enriched right-whiskering by a fixed chain map `f : C' ⟶ C` agrees literally with
`mappingSimplicialSetPrecomp f D` in all degrees. -/
theorem eHomWhiskerRight_eq_mappingSimplicialSetPrecomp {C' C : ChainComplex V ℤ}
    (f : C' ⟶ C) (D : ChainComplex V ℤ) :
    @eHomWhiskerRight SSet.{v} _ _ (ChainComplex V ℤ) _
        (chainComplexSimplicialCategory V) _ _ f D =
      mappingSimplicialSetPrecomp f D :=
  sset_hom_ext fun _ y ↦ mappingSimplicialSetCompSimplex_const_right f D y

/-- Enriched left-whiskering by a fixed chain map `g : D ⟶ D'` agrees literally with
`mappingSimplicialSetPostcomp C g` in all degrees. -/
theorem eHomWhiskerLeft_eq_mappingSimplicialSetPostcomp (C : ChainComplex V ℤ)
    {D D' : ChainComplex V ℤ} (g : D ⟶ D') :
    @eHomWhiskerLeft SSet.{v} _ _ (ChainComplex V ℤ) _
        (chainComplexSimplicialCategory V) C D D' g =
      mappingSimplicialSetPostcomp C g :=
  sset_hom_ext fun _ x ↦ mappingSimplicialSetCompSimplex_const_left C g x

/-- Homotopy coherent nerve of `ChainComplex V ℤ` equipped with `chainComplexSimplicialCategory V`. -/
def chainComplexCoherentNerve (V : Type u) [Category.{v} V] [Preadditive V] :
    SSet.{max (max u v) v} :=
  letI := chainComplexSimplicialCategory V
  CategoryTheory.SimplicialNerve (ChainComplex V ℤ)

/-- `chainComplexCoherentNerve V` is a quasicategory because every mapping simplicial set
`mappingSimplicialSet C D` is a Kan complex. -/
theorem quasicategory_chainComplexCoherentNerve (V : Type u) [Category.{v} V] [Preadditive V] :
    (chainComplexCoherentNerve V).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (ChainComplex V ℤ) _
    (chainComplexSimplicialCategory V)
    (fun C D ↦ kanComplex_mappingSimplicialSet C D)

end SimplicialEnrichment

/-! ### Section 5: Bounded finite-free chain complexes over `R` and their coherent nerve -/

namespace BoundedFiniteFreeChainComplex

open EnrichedCategory

variable {R : Type u} [CommRing R]

/-- Ordinary category structure on `BoundedFiniteFreeChainComplex.{v, u} R` as a full subcategory
of `ChainComplex (ModuleCat.{v} R) ℤ` (activated locally without registering a global orphan
typeclass). -/
@[instance_reducible]
def category (R : Type u) [CommRing R] :
    Category.{v} (BoundedFiniteFreeChainComplex.{v, u} R) where
  Hom C D := C.complex ⟶ D.complex
  id C := 𝟙 C.complex
  comp f g := f ≫ g

/-- Joint outer-first simplicial composition
`D.mappingSSet E ⊗ C.mappingSSet D ⟶ C.mappingSSet E` on bounded finite-free chain complexes. -/
abbrev mappingSSetOuterComp (C D E : BoundedFiniteFreeChainComplex.{v, u} R) :
    D.mappingSSet E ⊗ C.mappingSSet D ⟶ C.mappingSSet E :=
  mappingSimplicialSetOuterComp C.complex D.complex E.complex

/-- Forward-order cartesian enrichment composition
`C.mappingSSet D ⊗ D.mappingSSet E ⟶ C.mappingSSet E` on bounded finite-free chain complexes. -/
abbrev mappingSSetComp (C D E : BoundedFiniteFreeChainComplex.{v, u} R) :
    C.mappingSSet D ⊗ D.mappingSSet E ⟶ C.mappingSSet E :=
  mappingSimplicialSetComp C.complex D.complex E.complex

/-- Locally Kan `SimplicialCategory` (`EnrichedOrdinaryCategory SSet.{v}`) structure on
`BoundedFiniteFreeChainComplex.{v, u} R`. -/
@[instance_reducible]
def simplicialCategory (R : Type u) [CommRing R] :
    @SimplicialCategory (BoundedFiniteFreeChainComplex.{v, u} R) (category.{v, u} R) :=
  @EnrichedOrdinaryCategory.mk SSet.{v} _ _
    (BoundedFiniteFreeChainComplex.{v, u} R) (category.{v, u} R)
    { Hom := fun C D ↦ C.mappingSSet D
      id := fun C ↦ (SSet.unitHomEquiv (C.mappingSSet C)).symm
        ((C.vertexAddEquiv C).symm (𝟙 C.complex))
      comp := fun C D E ↦ mappingSSetComp C D E
      id_comp := fun C D ↦ by
        refine sset_hom_ext fun Δ y ↦ ?_
        change mappingSimplicialSetCompSimplex (n := Δ.unop.len) y
            (constSimplex (𝟙 C.complex) Δ.unop.len) = y
        rw [mappingSimplicialSetCompSimplex_const_right, mappingSimplicialPrecomp_id]
        rfl
      comp_id := fun C D ↦ by
        refine sset_hom_ext fun Δ x ↦ ?_
        change mappingSimplicialSetCompSimplex (n := Δ.unop.len)
            (constSimplex (𝟙 D.complex) Δ.unop.len) x = x
        rw [mappingSimplicialSetCompSimplex_const_left, mappingSimplicialPostcomp_id]
        rfl
      assoc := fun C D E W ↦
        sset_hom_ext fun Δ p ↦
          (mappingSimplicialSetCompSimplex_assoc (n := Δ.unop.len) p.2.2 p.2.1 p.1).symm }
    (fun {C D} ↦
      (C.vertexAddEquiv D).symm.toEquiv.trans
        (SSet.unitHomEquiv (C.mappingSSet D)).symm)
    (fun _ ↦ rfl)
    (fun {C D E} f g ↦
      (chainComplexSimplicialCategory (ModuleCat.{v} R)).homEquiv_comp
        (X := C.complex) (Y := D.complex) (Z := E.complex) f g)

/-- Every enriched hom object `(C ⟶[SSet.{v}] D)` of `BoundedFiniteFreeChainComplex.{v, u} R` is a
Kan complex (locally Kan enrichment). -/
theorem kanComplex_enrichedHom (C D : BoundedFiniteFreeChainComplex.{v, u} R) :
    (@EnrichedCategory.Hom SSet.{v} _ _ (BoundedFiniteFreeChainComplex.{v, u} R)
      (simplicialCategory.{v, u} R).toEnrichedCategory C D).KanComplex :=
  C.kanComplex_mappingSSet D

/-- The associated ∞-category `N(C_•(R))` of bounded finite-free chain complexes over `R`,
defined as the simplicial (homotopy coherent) nerve of `BoundedFiniteFreeChainComplex.{v, u} R`. -/
def coherentNerve (R : Type u) [CommRing R] : SSet.{max u (v + 1)} :=
  letI := category.{v, u} R
  letI := simplicialCategory.{v, u} R
  CategoryTheory.SimplicialNerve (BoundedFiniteFreeChainComplex.{v, u} R)

/-- `coherentNerve R` is a quasicategory (locally Kan simplicial nerve theorem). -/
theorem quasicategory_coherentNerve (R : Type u) [CommRing R] :
    (coherentNerve.{v, u} R).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory
    (BoundedFiniteFreeChainComplex.{v, u} R)
    (category.{v, u} R) (simplicialCategory.{v, u} R)
    (fun C D ↦ kanComplex_enrichedHom C D)

end BoundedFiniteFreeChainComplex

end

end HigherToposTheory.ChainComplexMappingComposition
