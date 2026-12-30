module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Injective-resolution comparison for sheaf cohomology (HTT Remark 7.2.2.17)

This module formalizes the homological-algebra comparison mechanism underlying
[HTT Remark 7.2.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747)
(April 9, 2017, PDF pp. 747–748, printed pp. 729–730).

In Remark 7.2.2.17, given a small site `(C, J)` and an abelian sheaf `A` on `(C, J)`, one
compares the cohomology groups `H^n(𝒳; A) = π₀ Map_𝒳(1_𝒳, K(A, n))` of the `∞`-topos
`𝒳 = Shv(N(C))` with the classical sheaf cohomology groups `H^n_sheaf(Disc(𝒳); A)` via a
truncated injective resolution `0 ⟶ A ⟶ I⁰ ⟶ I¹ ⟶ ⋯ ⟶ Iⁿ⁻¹ ⟶ J ⟶ 0` in
`Ab(Disc(𝒳)) ≃ Sheaf J AddCommGrpCat`, identifying `H^n(A)` with
`cokernel (Γ(Iⁿ⁻¹) ⟶ Γ(J))`, with the `n`-th cohomology of `Γ(I•)` for a full injective
resolution `I•`, and with the unique universal cohomological `δ`-functor extending `Γ`.

## Main definitions and results

* `DeltaFunctor A B`: cohomological `δ`-functors `T : ℕ → (A ⥤ B)` between abelian categories
  with natural connecting morphisms `δ` and long exact sequences.
* `DeltaFunctorHom`, `DeltaFunctorIso`, `DeltaFunctor.IsUniversal`, `DeltaFunctor.IsEffaceable`,
  `DeltaFunctor.VanishesOnInjectives`: morphisms, isomorphisms, universality, effaceability, and
  injective-vanishing for `δ`-functors.
* `DeltaFunctor.isUniversal_of_effaceable` and `DeltaFunctor.isUniversal_of_vanishesOnInjectives`:
  Grothendieck's effaceability criterion (every effaceable `δ`-functor is universal).
* `DeltaFunctor.uniqueIso_of_isUniversal`: uniqueness up to unique isomorphism of universal
  `δ`-functors extending a given degree-`0` natural isomorphism.
* `TruncatedInjectiveResolution` and `DeltaFunctor.isoCokernelOfTruncatedResolution`: dimension
  shifting and the truncated-resolution cokernel formula `Tⁿ⁺¹(A) ≅ cokernel (T⁰(Iⁿ ⟶ J))`
  (the algebraic core of HTT Remark 7.2.2.17 (3)).
* `DeltaFunctor.isoHomologyOfInjectiveResolution`, `DeltaFunctor.isoRightDerived`, and
  `DeltaFunctor.isoRightDerivedOfIsoZero`: natural comparison of any injective-vanishing
  `δ`-functor with injective-resolution cochain cohomology and Mathlib's `Functor.rightDerived`.
* `sheafCohomologyDeltaFunctor`, `sheafCohomologyDeltaFunctor_isUniversal`,
  `sheafCohomologyIsoRightDerived`, `sheafCohomologyIsoCokernelOfTruncatedResolution`, and
  `toposSheafCohomologyComparisonIso`: instantiation on `Sheaf J AddCommGrpCat` for any small
  site `(C, J)` with a terminal object, comparing any injective-vanishing `δ`-functor extending
  global sections uniquely with classical sheaf cohomology `Sheaf.functorH J`.
* `pointSiteSheafEquiv` and `twoPosetTerminal`: concrete instantiations on the point site
  `PUnit` and the finite two-object poset site `Fin 2`.

## Scope note

The `∞`-topos construction of Eilenberg–MacLane objects `K(A, n)` (HTT 7.2.2.12, 7.2.2.14), the
Dold–Kan simplicial-presheaf model in `Shv(N(C))` (clauses (1)–(2) of Remark 7.2.2.17), and the
verification that `π₀ Map_𝒳(1_𝒳, K(-, n))` satisfies the `DeltaFunctor` and injective-vanishing
hypotheses remain open; `docs/ledger.csv` therefore keeps row `7.2.2.17` as `planned`.
-/

@[expose] public section

open CategoryTheory Category Limits Opposite

namespace HigherToposTheory.SheafCohomologyInjectiveComparison

noncomputable section

/-! ### Section 1: Cohomological `δ`-functors, morphisms, and universality -/

section DeltaFunctors

universe uA vA uB vB

variable (A : Type uA) [Category.{vA} A] [Abelian A]
variable (B : Type uB) [Category.{vB} B] [Abelian B]

/-- A cohomological `δ`-functor between abelian categories `A` and `B`: a sequence of additive
functors `obj n : A ⥤ B` equipped with natural connecting morphisms `δ n hS : Tⁿ(X₃) ⟶ Tⁿ⁺¹(X₁)`
for short exact sequences `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, forming long exact sequences starting with a
monomorphism in degree `0`. -/
structure DeltaFunctor where
  /-- The degree-`n` functor `Tⁿ : A ⥤ B`. -/
  obj : ℕ → (A ⥤ B)
  /-- Each `Tⁿ` is an additive functor. -/
  additive : ∀ n, (obj n).Additive
  /-- Connecting morphism `δⁿ : Tⁿ(X₃) ⟶ Tⁿ⁺¹(X₁)` for a short exact sequence `S`. -/
  δ : ∀ (n : ℕ) {S : ShortComplex A}, S.ShortExact →
    ((obj n).obj S.X₃ ⟶ (obj (n + 1)).obj S.X₁)
  /-- Naturality of `δⁿ` with respect to morphisms of short exact sequences. -/
  δ_naturality : ∀ (n : ℕ) {S₁ S₂ : ShortComplex A}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂),
    (obj n).map φ.τ₃ ≫ δ n h₂ = δ n h₁ ≫ (obj (n + 1)).map φ.τ₁
  /-- In degree `0`, `T⁰` preserves monomorphisms of short exact sequences. -/
  mono_zero : ∀ {S : ShortComplex A}, S.ShortExact → Mono ((obj 0).map S.f)
  /-- Composition `Tⁿ(g) ≫ δⁿ = 0`. -/
  g_comp_δ : ∀ (n : ℕ) {S : ShortComplex A} (hS : S.ShortExact),
    (obj n).map S.g ≫ δ n hS = 0
  /-- Composition `δⁿ ≫ Tⁿ⁺¹(f) = 0`. -/
  δ_comp_f : ∀ (n : ℕ) {S : ShortComplex A} (hS : S.ShortExact),
    δ n hS ≫ (obj (n + 1)).map S.f = 0
  /-- Exactness at `Tⁿ(X₂)`: `Tⁿ(X₁) ⟶ Tⁿ(X₂) ⟶ Tⁿ(X₃)`. -/
  exact_f_g : ∀ (n : ℕ) {S : ShortComplex A} (_ : S.ShortExact),
    letI := additive n
    (S.map (obj n)).Exact
  /-- Exactness at `Tⁿ(X₃)`: `Tⁿ(X₂) ⟶ Tⁿ(X₃) ⟶ Tⁿ⁺¹(X₁)`. -/
  exact_g_δ : ∀ (n : ℕ) {S : ShortComplex A} (hS : S.ShortExact),
    (ShortComplex.mk ((obj n).map S.g) (δ n hS) (g_comp_δ n hS)).Exact
  /-- Exactness at `Tⁿ⁺¹(X₁)`: `Tⁿ(X₃) ⟶ Tⁿ⁺¹(X₁) ⟶ Tⁿ⁺¹(X₂)`. -/
  exact_δ_f : ∀ (n : ℕ) {S : ShortComplex A} (hS : S.ShortExact),
    (ShortComplex.mk (δ n hS) ((obj (n + 1)).map S.f) (δ_comp_f n hS)).Exact

variable {A B}

/-- A morphism of cohomological `δ`-functors `S ⟶ T`: a family of natural transformations
commuting with all connecting morphisms `δⁿ`. -/
structure DeltaFunctorHom (S T : DeltaFunctor A B) where
  /-- Component natural transformation in degree `n`. -/
  app : ∀ n : ℕ, S.obj n ⟶ T.obj n
  /-- Commutativity with the connecting morphisms `δⁿ`. -/
  comm_δ : ∀ (n : ℕ) {E : ShortComplex A} (hE : E.ShortExact),
    (app n).app E.X₃ ≫ T.δ n hE = S.δ n hE ≫ (app (n + 1)).app E.X₁

namespace DeltaFunctorHom

@[ext]
theorem ext {S T : DeltaFunctor A B} {α β : DeltaFunctorHom S T}
    (h : ∀ n, α.app n = β.app n) : α = β := by
  cases α; cases β
  congr
  exact funext h

/-- Identity morphism of `δ`-functors. -/
def id (T : DeltaFunctor A B) : DeltaFunctorHom T T where
  app _ := 𝟙 _
  comm_δ _ _ _ := by simp

/-- Composition of morphisms of `δ`-functors. -/
def comp {R S T : DeltaFunctor A B} (α : DeltaFunctorHom R S) (β : DeltaFunctorHom S T) :
    DeltaFunctorHom R T where
  app n := α.app n ≫ β.app n
  comm_δ n _ hE := by
    change ((α.app n).app _ ≫ (β.app n).app _) ≫ T.δ n hE =
      R.δ n hE ≫ (α.app (n + 1)).app _ ≫ (β.app (n + 1)).app _
    rw [Category.assoc, β.comm_δ n hE, ← Category.assoc, α.comm_δ n hE, Category.assoc]

@[simp]
theorem id_app (T : DeltaFunctor A B) (n : ℕ) : (id T).app n = 𝟙 (T.obj n) := rfl

@[simp]
theorem comp_app {R S T : DeltaFunctor A B} (α : DeltaFunctorHom R S) (β : DeltaFunctorHom S T)
    (n : ℕ) : (comp α β).app n = α.app n ≫ β.app n := rfl

end DeltaFunctorHom

/-- An isomorphism of cohomological `δ`-functors `S ≅ T`. -/
structure DeltaFunctorIso (S T : DeltaFunctor A B) where
  /-- Forward morphism of `δ`-functors. -/
  hom : DeltaFunctorHom S T
  /-- Inverse morphism of `δ`-functors. -/
  inv : DeltaFunctorHom T S
  /-- Left inverse identity. -/
  hom_inv_id : DeltaFunctorHom.comp hom inv = DeltaFunctorHom.id S
  /-- Right inverse identity. -/
  inv_hom_id : DeltaFunctorHom.comp inv hom = DeltaFunctorHom.id T

namespace DeltaFunctorIso

/-- Degree-`n` natural isomorphism extracted from a `DeltaFunctorIso`. -/
def degreeIso {S T : DeltaFunctor A B} (e : DeltaFunctorIso S T) (n : ℕ) :
    S.obj n ≅ T.obj n where
  hom := e.hom.app n
  inv := e.inv.app n
  hom_inv_id := congrFun (congrArg DeltaFunctorHom.app e.hom_inv_id) n
  inv_hom_id := congrFun (congrArg DeltaFunctorHom.app e.inv_hom_id) n

/-- Symmetry of `DeltaFunctorIso`. -/
def symm {S T : DeltaFunctor A B} (e : DeltaFunctorIso S T) : DeltaFunctorIso T S where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

end DeltaFunctorIso

namespace DeltaFunctor

/-- A cohomological `δ`-functor `T` is *universal* if for every `δ`-functor `U`, every natural
transformation `T⁰ ⟶ U⁰` extends uniquely to a morphism of `δ`-functors `T ⟶ U`. -/
def IsUniversal (T : DeltaFunctor A B) : Prop :=
  ∀ (U : DeltaFunctor A B) (f₀ : T.obj 0 ⟶ U.obj 0),
    ∃! α : DeltaFunctorHom T U, α.app 0 = f₀

/-- A cohomological `δ`-functor `T` is *effaceable* if for every `n : ℕ` and every object `X : A`,
there exists a monomorphism `u : X ⟶ M` killed by `Tⁿ⁺¹`. -/
def IsEffaceable (T : DeltaFunctor A B) : Prop :=
  ∀ (n : ℕ) (X : A), ∃ (M : A) (u : X ⟶ M), Mono u ∧ (T.obj (n + 1)).map u = 0

/-- A cohomological `δ`-functor `T` *vanishes on injectives* if `Tⁿ⁺¹(I) = 0` for every injective
object `I : A` and every `n : ℕ`. -/
def VanishesOnInjectives (T : DeltaFunctor A B) : Prop :=
  ∀ (n : ℕ) (I : A) [Injective I], IsZero ((T.obj (n + 1)).obj I)

/-- In an abelian category with enough injectives, every `δ`-functor that vanishes on injectives
is effaceable. -/
theorem isEffaceable_of_vanishesOnInjectives [EnoughInjectives A] {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) : T.IsEffaceable := by
  intro n X
  refine ⟨Injective.under X, Injective.ι X, inferInstance, ?_⟩
  exact (hT n (Injective.under X)).eq_of_tgt _ _

/-- The degree-`0` functor `T⁰` of any cohomological `δ`-functor is left exact (preserves finite
limits). -/
theorem preservesFiniteLimits_obj_zero (T : DeltaFunctor A B) :
    PreservesFiniteLimits (T.obj 0) := by
  let _ := T.additive 0
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  exact ⟨T.exact_f_g 0 hS, T.mono_zero hS⟩

/-- Uniqueness up to unique isomorphism of universal `δ`-functors extending a given degree-`0`
natural isomorphism `e₀ : S⁰ ≅ T⁰`. -/
theorem existsUnique_deltaFunctorHom_of_isUniversal {S T : DeltaFunctor A B}
    (hS : S.IsUniversal) (f₀ : S.obj 0 ⟶ T.obj 0) :
    ∃! α : DeltaFunctorHom S T, α.app 0 = f₀ :=
  hS T f₀

/-- Given two universal `δ`-functors `S` and `T` and a degree-`0` isomorphism `e₀ : S⁰ ≅ T⁰`,
construct the unique isomorphism of `δ`-functors `S ≅ T` extending `e₀`. -/
def uniqueIso_of_isUniversal {S T : DeltaFunctor A B}
    (hS : S.IsUniversal) (hT : T.IsUniversal) (e₀ : S.obj 0 ≅ T.obj 0) :
    DeltaFunctorIso S T := by
  let α : DeltaFunctorHom S T := (hS T e₀.hom).choose
  have hα : α.app 0 = e₀.hom := (hS T e₀.hom).choose_spec.1
  let β : DeltaFunctorHom T S := (hT S e₀.inv).choose
  have hβ : β.app 0 = e₀.inv := (hT S e₀.inv).choose_spec.1
  have hαβ : DeltaFunctorHom.comp α β = DeltaFunctorHom.id S := by
    have h1 := (hS S (𝟙 (S.obj 0))).choose_spec.2 (DeltaFunctorHom.comp α β)
      (by simp [hα, hβ])
    have h2 := (hS S (𝟙 (S.obj 0))).choose_spec.2 (DeltaFunctorHom.id S) rfl
    exact h1.trans h2.symm
  have hβα : DeltaFunctorHom.comp β α = DeltaFunctorHom.id T := by
    have h1 := (hT T (𝟙 (T.obj 0))).choose_spec.2 (DeltaFunctorHom.comp β α)
      (by simp [hα, hβ])
    have h2 := (hT T (𝟙 (T.obj 0))).choose_spec.2 (DeltaFunctorHom.id T) rfl
    exact h1.trans h2.symm
  exact ⟨α, β, hαβ, hβα⟩

@[simp]
theorem uniqueIso_of_isUniversal_hom_app_zero {S T : DeltaFunctor A B}
    (hS : S.IsUniversal) (hT : T.IsUniversal) (e₀ : S.obj 0 ≅ T.obj 0) :
    (uniqueIso_of_isUniversal hS hT e₀).hom.app 0 = e₀.hom :=
  (hS T e₀.hom).choose_spec.1

@[simp]
theorem uniqueIso_of_isUniversal_inv_app_zero {S T : DeltaFunctor A B}
    (hS : S.IsUniversal) (hT : T.IsUniversal) (e₀ : S.obj 0 ≅ T.obj 0) :
    (uniqueIso_of_isUniversal hS hT e₀).inv.app 0 = e₀.inv :=
  (hT S e₀.inv).choose_spec.1

/-- Any morphism of `δ`-functors `α : S ⟶ T` from a universal `S` with `α⁰ = e₀.hom` equals
the forward morphism of `uniqueIso_of_isUniversal`. -/
theorem eq_uniqueIso_of_isUniversal_hom {S T : DeltaFunctor A B}
    (hS : S.IsUniversal) (hT : T.IsUniversal) (e₀ : S.obj 0 ≅ T.obj 0)
    (α : DeltaFunctorHom S T) (hα : α.app 0 = e₀.hom) :
    α = (uniqueIso_of_isUniversal hS hT e₀).hom :=
  (hS T e₀.hom).choose_spec.2 α hα

/-! ### Section 2: Grothendieck's effaceability theorem -/

section Effaceable

/-- The short exact sequence `0 ⟶ X ⟶ M ⟶ cokernel u ⟶ 0` associated to a monomorphism `u`. -/
private abbrev cokernelShortComplex {X M : A} (u : X ⟶ M) : ShortComplex A :=
  ShortComplex.mk u (cokernel.π u) (cokernel.condition u)

private theorem shortExact_cokernelShortComplex {X M : A} (u : X ⟶ M) [Mono u] :
    (cokernelShortComplex u).ShortExact :=
  { exact := ShortComplex.exact_cokernel u
    mono_f := inferInstance
    epi_g := inferInstance }

/-- If `Tⁿ⁺¹(u) = 0` for a short exact sequence `0 ⟶ X ⟶ M ⟶ Q ⟶ 0`, then `T.δ n hS` is an
epimorphism. -/
theorem epi_δ_of_map_eq_zero (T : DeltaFunctor A B) (n : ℕ) {S : ShortComplex A}
    (hS : S.ShortExact) (hu : (T.obj (n + 1)).map S.f = 0) :
    Epi (T.δ n hS) :=
  (T.exact_δ_f n hS).epi_f hu

/-- If `Tⁿ⁺¹(u) = 0` for a short exact sequence `0 ⟶ X ⟶ M ⟶ Q ⟶ 0`, then `T.δ n hS` is a
cokernel of `Tⁿ(g) : Tⁿ(M) ⟶ Tⁿ(Q)`. -/
def isColimit_δ_of_map_eq_zero (T : DeltaFunctor A B) (n : ℕ) {S : ShortComplex A}
    (hS : S.ShortExact) (hu : (T.obj (n + 1)).map S.f = 0) :
    IsColimit (CokernelCofork.ofπ (T.δ n hS) (T.g_comp_δ n hS)) := by
  haveI : Epi (T.δ n hS) := T.epi_δ_of_map_eq_zero n hS hu
  exact (T.exact_g_δ n hS).gIsCokernel

/-- Induced morphism `Tⁿ⁺¹(X) ⟶ Uⁿ⁺¹(X)` from a degree-`n` natural transformation `αₙ` using an
effacing monomorphism `u : X ⟶ M` with `Tⁿ⁺¹(u) = 0`. -/
private def effaceStep {T U : DeltaFunctor A B} {n : ℕ}
    (αₙ : T.obj n ⟶ U.obj n) {X M : A} (u : X ⟶ M) [Mono u]
    (hu : (T.obj (n + 1)).map u = 0) :
    (T.obj (n + 1)).obj X ⟶ (U.obj (n + 1)).obj X :=
  let hE := shortExact_cokernelShortComplex u
  (T.isColimit_δ_of_map_eq_zero n hE hu).desc <|
    CokernelCofork.ofπ (αₙ.app (cokernel u) ≫ U.δ n hE) <| by
      change (T.obj n).map (cokernel.π u) ≫ αₙ.app (cokernel u) ≫ U.δ n hE = 0
      rw [αₙ.naturality_assoc (cokernel.π u), U.g_comp_δ n hE, comp_zero]

private theorem δ_comp_effaceStep {T U : DeltaFunctor A B} {n : ℕ}
    (αₙ : T.obj n ⟶ U.obj n) {X M : A} (u : X ⟶ M) [Mono u]
    (hu : (T.obj (n + 1)).map u = 0) :
    T.δ n (shortExact_cokernelShortComplex u) ≫ effaceStep αₙ u hu =
      αₙ.app (cokernel u) ≫ U.δ n (shortExact_cokernelShortComplex u) :=
  (T.isColimit_δ_of_map_eq_zero n (shortExact_cokernelShortComplex u) hu).fac _
    WalkingParallelPair.one

/-- Key compatibility lemma: if `φ : E₁ ⟶ E₂` is a morphism of short exact sequences with
`Tⁿ⁺¹(E₁.f) = 0`, and `γ₁, γ₂` intertwine `δ` with `αₙ`, then `γ₁, γ₂` intertwine `φ.τ₁`. -/
private theorem effaceStep_compat {T U : DeltaFunctor A B} {n : ℕ}
    (αₙ : T.obj n ⟶ U.obj n)
    {E₁ E₂ : ShortComplex A} (h₁ : E₁.ShortExact) (h₂ : E₂.ShortExact)
    (φ : E₁ ⟶ E₂) (hu₁ : (T.obj (n + 1)).map E₁.f = 0)
    (γ₁ : (T.obj (n + 1)).obj E₁.X₁ ⟶ (U.obj (n + 1)).obj E₁.X₁)
    (γ₂ : (T.obj (n + 1)).obj E₂.X₁ ⟶ (U.obj (n + 1)).obj E₂.X₁)
    (hγ₁ : T.δ n h₁ ≫ γ₁ = αₙ.app E₁.X₃ ≫ U.δ n h₁)
    (hγ₂ : T.δ n h₂ ≫ γ₂ = αₙ.app E₂.X₃ ≫ U.δ n h₂) :
    (T.obj (n + 1)).map φ.τ₁ ≫ γ₂ = γ₁ ≫ (U.obj (n + 1)).map φ.τ₁ := by
  have : Epi (T.δ n h₁) := T.epi_δ_of_map_eq_zero n h₁ hu₁
  rw [← cancel_epi (T.δ n h₁)]
  calc
    T.δ n h₁ ≫ (T.obj (n + 1)).map φ.τ₁ ≫ γ₂
      = (T.δ n h₁ ≫ (T.obj (n + 1)).map φ.τ₁) ≫ γ₂ := (Category.assoc _ _ _).symm
    _ = ((T.obj n).map φ.τ₃ ≫ T.δ n h₂) ≫ γ₂ := by rw [T.δ_naturality n h₁ h₂ φ]
    _ = (T.obj n).map φ.τ₃ ≫ (T.δ n h₂ ≫ γ₂) := Category.assoc _ _ _
    _ = (T.obj n).map φ.τ₃ ≫ αₙ.app E₂.X₃ ≫ U.δ n h₂ := by rw [hγ₂]
    _ = αₙ.app E₁.X₃ ≫ (U.obj n).map φ.τ₃ ≫ U.δ n h₂ := by rw [← αₙ.naturality_assoc φ.τ₃]
    _ = αₙ.app E₁.X₃ ≫ U.δ n h₁ ≫ (U.obj (n + 1)).map φ.τ₁ := by rw [U.δ_naturality n h₁ h₂ φ]
    _ = (αₙ.app E₁.X₃ ≫ U.δ n h₁) ≫ (U.obj (n + 1)).map φ.τ₁ := (Category.assoc _ _ _).symm
    _ = (T.δ n h₁ ≫ γ₁) ≫ (U.obj (n + 1)).map φ.τ₁ := by rw [hγ₁]
    _ = T.δ n h₁ ≫ γ₁ ≫ (U.obj (n + 1)).map φ.τ₁ := Category.assoc _ _ _

/-- Morphism between cokernel short exact sequences induced by a commuting square. -/
private def cokernelShortComplexHom {X Y M N : A} {u : X ⟶ M} {v : Y ⟶ N}
    (f : X ⟶ Y) (g : M ⟶ N) (w : u ≫ g = f ≫ v) :
    cokernelShortComplex u ⟶ cokernelShortComplex v where
  τ₁ := f
  τ₂ := g
  τ₃ := cokernel.desc u (g ≫ cokernel.π v) <| by
    rw [← Category.assoc, w, Category.assoc, cokernel.condition, comp_zero]
  comm₁₂ := w.symm
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- For an additive functor `F`, `F.map (biprod.lift u w) = 0` whenever `F.map u = 0` and
`F.map w = 0`. -/
private theorem map_biprod_lift_eq_zero {F : A ⥤ B} [F.Additive]
    {X M N : A} (u : X ⟶ M) (w : X ⟶ N) (hu : F.map u = 0) (hw : F.map w = 0) :
    F.map (biprod.lift u w) = 0 := by
  have h1 : F.map (biprod.lift u w) ≫ F.map biprod.fst = 0 := by
    rw [← F.map_comp, biprod.lift_fst, hu]
  have h2 : F.map (biprod.lift u w) ≫ F.map biprod.snd = 0 := by
    rw [← F.map_comp, biprod.lift_snd, hw]
  have hdecomp : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (M ⊞ N) :=
    biprod.total
  calc
    F.map (biprod.lift u w)
      = F.map (biprod.lift u w) ≫ F.map (𝟙 (M ⊞ N)) := by simp
    _ = F.map (biprod.lift u w) ≫
          F.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by rw [hdecomp]
    _ = F.map (biprod.lift u w) ≫
          (F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr) := by
            rw [F.map_add, F.map_comp, F.map_comp]
    _ = (F.map (biprod.lift u w) ≫ F.map biprod.fst) ≫ F.map biprod.inl +
          (F.map (biprod.lift u w) ≫ F.map biprod.snd) ≫ F.map biprod.inr := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
    _ = 0 := by rw [h1, h2, zero_comp, zero_comp, add_zero]

/-- Given any morphism `f : X ⟶ Y` and effacing monomorphisms `u : X ⟶ M` and `v : Y ⟶ N`,
`effaceStep` intertwines `f`. -/
private theorem effaceStep_naturality {T U : DeltaFunctor A B} {n : ℕ}
    (αₙ : T.obj n ⟶ U.obj n) {X Y M N : A} (f : X ⟶ Y)
    (u : X ⟶ M) [Mono u] (hu : (T.obj (n + 1)).map u = 0)
    (v : Y ⟶ N) [Mono v] (hv : (T.obj (n + 1)).map v = 0) :
    (T.obj (n + 1)).map f ≫ effaceStep αₙ v hv =
      effaceStep αₙ u hu ≫ (U.obj (n + 1)).map f := by
  let _ := T.additive (n + 1)
  let w : X ⟶ M ⊞ N := biprod.lift u (f ≫ v)
  have : Mono w := mono_of_mono_fac (biprod.lift_fst u (f ≫ v))
  have hw : (T.obj (n + 1)).map w = 0 :=
    map_biprod_lift_eq_zero u (f ≫ v) hu (by rw [(T.obj (n + 1)).map_comp, hv, comp_zero])
  have h1 : (T.obj (n + 1)).map (𝟙 X) ≫ effaceStep αₙ u hu =
      effaceStep αₙ w hw ≫ (U.obj (n + 1)).map (𝟙 X) :=
    effaceStep_compat αₙ (shortExact_cokernelShortComplex w) (shortExact_cokernelShortComplex u)
      (cokernelShortComplexHom (𝟙 X) biprod.fst (by simp [w])) hw
      (effaceStep αₙ w hw) (effaceStep αₙ u hu)
      (δ_comp_effaceStep αₙ w hw) (δ_comp_effaceStep αₙ u hu)
  rw [(T.obj (n + 1)).map_id, (U.obj (n + 1)).map_id, id_comp, comp_id] at h1
  have h2 : (T.obj (n + 1)).map f ≫ effaceStep αₙ v hv =
      effaceStep αₙ w hw ≫ (U.obj (n + 1)).map f :=
    effaceStep_compat αₙ (shortExact_cokernelShortComplex w) (shortExact_cokernelShortComplex v)
      (cokernelShortComplexHom f biprod.snd (by simp [w])) hw
      (effaceStep αₙ w hw) (effaceStep αₙ v hv)
      (δ_comp_effaceStep αₙ w hw) (δ_comp_effaceStep αₙ v hv)
  rw [← h1] at h2
  exact h2

/-- Independence of `effaceStep` from the choice of effacing monomorphism `u`. -/
private theorem effaceStep_eq {T U : DeltaFunctor A B} {n : ℕ}
    (αₙ : T.obj n ⟶ U.obj n) {X M₁ M₂ : A}
    (u₁ : X ⟶ M₁) [Mono u₁] (hu₁ : (T.obj (n + 1)).map u₁ = 0)
    (u₂ : X ⟶ M₂) [Mono u₂] (hu₂ : (T.obj (n + 1)).map u₂ = 0) :
    effaceStep αₙ u₁ hu₁ = effaceStep αₙ u₂ hu₂ := by
  have h := effaceStep_naturality αₙ (𝟙 X) u₁ hu₁ u₂ hu₂
  rw [(T.obj (n + 1)).map_id, (U.obj (n + 1)).map_id, id_comp, comp_id] at h
  exact h.symm

/-- Construction of the next-degree natural transformation `α_{n+1} : Tⁿ⁺¹ ⟶ Uⁿ⁺¹` from `αₙ`
when `T` is effaceable. -/
private def extendOne {T U : DeltaFunctor A B} (hT : T.IsEffaceable) {n : ℕ}
    (αₙ : T.obj n ⟶ U.obj n) : T.obj (n + 1) ⟶ U.obj (n + 1) where
  app X :=
    let h := hT n X
    letI : Mono h.choose_spec.choose := h.choose_spec.choose_spec.1
    effaceStep αₙ h.choose_spec.choose h.choose_spec.choose_spec.2
  naturality {X Y} f := by
    dsimp only
    let hX := hT n X
    let hY := hT n Y
    have : Mono hX.choose_spec.choose := hX.choose_spec.choose_spec.1
    have : Mono hY.choose_spec.choose := hY.choose_spec.choose_spec.1
    exact effaceStep_naturality αₙ f
      hX.choose_spec.choose hX.choose_spec.choose_spec.2
      hY.choose_spec.choose hY.choose_spec.choose_spec.2

private theorem extendOne_comm_δ {T U : DeltaFunctor A B} (hT : T.IsEffaceable) {n : ℕ}
    (αₙ : T.obj n ⟶ U.obj n) {E : ShortComplex A} (hE : E.ShortExact) :
    αₙ.app E.X₃ ≫ U.δ n hE = T.δ n hE ≫ (extendOne hT αₙ).app E.X₁ := by
  obtain ⟨N, v, hv_mono, hv_zero⟩ := hT n E.X₂
  have : Mono E.f := hE.mono_f
  have : Mono v := hv_mono
  let u' : E.X₁ ⟶ N := E.f ≫ v
  have : Mono u' := mono_comp E.f v
  have hu' : (T.obj (n + 1)).map u' = 0 := by
    rw [(T.obj (n + 1)).map_comp, hv_zero, comp_zero]
  have heq : (extendOne hT αₙ).app E.X₁ = effaceStep αₙ u' hu' := by
    dsimp only [extendOne]
    let hX := hT n E.X₁
    have : Mono hX.choose_spec.choose := hX.choose_spec.choose_spec.1
    exact effaceStep_eq αₙ hX.choose_spec.choose hX.choose_spec.choose_spec.2 u' hu'
  let vbar : E.X₃ ⟶ cokernel u' :=
    hE.gIsCokernel.desc <| CokernelCofork.ofπ (v ≫ cokernel.π u') <| by
      rw [← Category.assoc]
      exact cokernel.condition u'
  have hvbar : E.g ≫ vbar = v ≫ cokernel.π u' :=
    hE.gIsCokernel.fac _ WalkingParallelPair.one
  let φ : E ⟶ cokernelShortComplex u' :=
    { τ₁ := 𝟙 E.X₁
      τ₂ := v
      τ₃ := vbar
      comm₁₂ := by simp [u']
      comm₂₃ := hvbar.symm }
  have hEu' : (cokernelShortComplex u').ShortExact := shortExact_cokernelShortComplex u'
  have hTδ : (T.obj n).map vbar ≫ T.δ n hEu' = T.δ n hE := by
    have h := T.δ_naturality n hE hEu' φ
    simpa [φ] using h
  have hUδ : (U.obj n).map vbar ≫ U.δ n hEu' = U.δ n hE := by
    have h := U.δ_naturality n hE hEu' φ
    simpa [φ] using h
  calc
    αₙ.app E.X₃ ≫ U.δ n hE
      = αₙ.app E.X₃ ≫ (U.obj n).map vbar ≫ U.δ n hEu' := by rw [hUδ]
    _ = ((T.obj n).map vbar ≫ αₙ.app (cokernel u')) ≫ U.δ n hEu' := by
          rw [← Category.assoc, ← αₙ.naturality vbar]
    _ = (T.obj n).map vbar ≫ αₙ.app (cokernel u') ≫ U.δ n hEu' := Category.assoc _ _ _
    _ = (T.obj n).map vbar ≫ T.δ n hEu' ≫ effaceStep αₙ u' hu' := by
          rw [δ_comp_effaceStep αₙ u' hu']
    _ = ((T.obj n).map vbar ≫ T.δ n hEu') ≫ effaceStep αₙ u' hu' := (Category.assoc _ _ _).symm
    _ = T.δ n hE ≫ (extendOne hT αₙ).app E.X₁ := by rw [hTδ, heq]

/-- **Grothendieck's effaceability theorem (Tôhoku Theorem 2.2.1).** Every effaceable
cohomological `δ`-functor between abelian categories is universal. -/
theorem isUniversal_of_effaceable {T : DeltaFunctor A B} (hT : T.IsEffaceable) :
    T.IsUniversal := by
  intro U f₀
  let αapp : ∀ n : ℕ, T.obj n ⟶ U.obj n :=
    Nat.rec f₀ (fun _ prev ↦ extendOne hT prev)
  let α : DeltaFunctorHom T U :=
    { app := αapp
      comm_δ := fun n _ hE ↦ extendOne_comm_δ hT (αapp n) hE }
  refine ⟨α, rfl, fun β hβ ↦ DeltaFunctorHom.ext fun n ↦ ?_⟩
  induction n with
  | zero => exact hβ
  | succ n ih =>
    ext X
    obtain ⟨M, u, hu_mono, hu_zero⟩ := hT n X
    have : Mono u := hu_mono
    have hE := shortExact_cokernelShortComplex u
    have : Epi (T.δ n hE) := T.epi_δ_of_map_eq_zero n hE hu_zero
    rw [← cancel_epi (T.δ n hE), ← β.comm_δ n hE, ← α.comm_δ n hE, ih]

/-- In an abelian category with enough injectives, every cohomological `δ`-functor that vanishes
on injectives in positive degrees is universal. -/
theorem isUniversal_of_vanishesOnInjectives [EnoughInjectives A] {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) : T.IsUniversal :=
  isUniversal_of_effaceable (isEffaceable_of_vanishesOnInjectives hT)

end Effaceable

/-! ### Section 3: Dimension shifting and truncated injective resolutions (HTT Remark 7.2.2.17 (3)) -/

section DimensionShifting

/-- Dimension shifting in positive degrees: for a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with
`I` injective and an injective-vanishing `δ`-functor `T`, the connecting morphism
`δ^{n+1} : T^{n+1}(Q) ⟶ T^{n+2}(X)` is an isomorphism. -/
theorem isIso_δ_of_injective {T : DeltaFunctor A B} (hT : T.VanishesOnInjectives)
    (n : ℕ) {S : ShortComplex A} (hS : S.ShortExact) [Injective S.X₂] :
    IsIso (T.δ (n + 1) hS) := by
  have hz₁ : IsZero ((T.obj (n + 1)).obj S.X₂) := hT n S.X₂
  have hz₂ : IsZero ((T.obj (n + 2)).obj S.X₂) := hT (n + 1) S.X₂
  have : Mono (T.δ (n + 1) hS) :=
    (T.exact_g_δ (n + 1) hS).mono_g (hz₁.eq_of_src _ _)
  have : Epi (T.δ (n + 1) hS) :=
    (T.exact_δ_f (n + 1) hS).epi_f (hz₂.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (T.δ (n + 1) hS)

/-- Dimension-shifting isomorphism `T^{n+1}(Q) ≅ T^{n+2}(X)` for a short exact sequence
`0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective. -/
def δIsoOfInjective {T : DeltaFunctor A B} (hT : T.VanishesOnInjectives)
    (n : ℕ) {S : ShortComplex A} (hS : S.ShortExact) [Injective S.X₂] :
    (T.obj (n + 1)).obj S.X₃ ≅ (T.obj (n + 2)).obj S.X₁ :=
  letI := isIso_δ_of_injective hT n hS
  asIso (T.δ (n + 1) hS)

/-- In degree `0`, for a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective,
`δ⁰ : T⁰(Q) ⟶ T¹(X)` exhibits `T¹(X)` as the cokernel of `T⁰(I) ⟶ T⁰(Q)`. -/
def isCokernel_δ_zero_of_injective {T : DeltaFunctor A B} (hT : T.VanishesOnInjectives)
    {S : ShortComplex A} (hS : S.ShortExact) [Injective S.X₂] :
    IsColimit (CokernelCofork.ofπ (T.δ 0 hS) (T.g_comp_δ 0 hS)) :=
  T.isColimit_δ_of_map_eq_zero 0 hS ((hT 0 S.X₂).eq_of_tgt _ _)

/-- Canonical isomorphism `T¹(X) ≅ cokernel (T⁰(I) ⟶ T⁰(Q))` for a short exact sequence
`0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective. -/
def isoCokernelOfShortExact {T : DeltaFunctor A B} (hT : T.VanishesOnInjectives)
    {S : ShortComplex A} (hS : S.ShortExact) [Injective S.X₂] :
    (T.obj 1).obj S.X₁ ≅ cokernel ((T.obj 0).map S.g) :=
  IsColimit.coconePointUniqueUpToIso (isCokernel_δ_zero_of_injective hT hS) (colimit.isColimit _)

@[reassoc (attr := simp)]
theorem δ_zero_comp_isoCokernelOfShortExact_hom {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) {S : ShortComplex A} (hS : S.ShortExact) [Injective S.X₂] :
    T.δ 0 hS ≫ (isoCokernelOfShortExact hT hS).hom = cokernel.π ((T.obj 0).map S.g) := by
  simpa [isoCokernelOfShortExact] using
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (isCokernel_δ_zero_of_injective hT hS) (colimit.isColimit _) WalkingParallelPair.one

end DimensionShifting

end DeltaFunctor

/-- A truncated injective resolution of `X : A` of length `n + 1`:
`0 ⟶ X ⟶ I⁰ ⟶ I¹ ⟶ ⋯ ⟶ Iⁿ ⟶ J ⟶ 0` with `I⁰, …, Iⁿ` injective and `J` arbitrary,
presented recursively via its short exact factorizations `0 ⟶ Zᵏ ⟶ Iᵏ ⟶ Zᵏ⁺¹ ⟶ 0`
(the exact setup of HTT Remark 7.2.2.17). -/
inductive TruncatedInjectiveResolution : A → ℕ → Type (max uA vA)
  | base {X : A} (S : ShortComplex A) (hS : S.ShortExact) (hX : S.X₁ = X)
      (hI : Injective S.X₂) : TruncatedInjectiveResolution X 0
  | step {X : A} {n : ℕ} (S : ShortComplex A) (hS : S.ShortExact) (hX : S.X₁ = X)
      (hI : Injective S.X₂) (tail : TruncatedInjectiveResolution S.X₃ n) :
      TruncatedInjectiveResolution X (n + 1)

namespace TruncatedInjectiveResolution

/-- The last injective object `Iⁿ` of a truncated injective resolution of length `n + 1`. -/
def lastInjective : ∀ {X : A} {n : ℕ}, TruncatedInjectiveResolution X n → A
  | _, _, .base S _ _ _ => S.X₂
  | _, _, .step _ _ _ _ tail => tail.lastInjective

/-- The terminating object `J` of a truncated injective resolution of length `n + 1`. -/
def tailObj : ∀ {X : A} {n : ℕ}, TruncatedInjectiveResolution X n → A
  | _, _, .base S _ _ _ => S.X₃
  | _, _, .step _ _ _ _ tail => tail.tailObj

/-- The final morphism `Iⁿ ⟶ J` of a truncated injective resolution of length `n + 1`. -/
def lastMap : ∀ {X : A} {n : ℕ} (R : TruncatedInjectiveResolution X n),
    R.lastInjective ⟶ R.tailObj
  | _, _, .base S _ _ _ => S.g
  | _, _, .step _ _ _ _ tail => tail.lastMap

/-- The last object `Iⁿ` of a truncated injective resolution is injective. -/
theorem injective_lastInjective :
    ∀ {X : A} {n : ℕ} (R : TruncatedInjectiveResolution X n), Injective R.lastInjective
  | _, _, .base _ _ _ hI => hI
  | _, _, .step _ _ _ _ tail => tail.injective_lastInjective

/-- The augmentation map `X ⟶ I⁰` of an injective resolution, typed directly with domain `X`. -/
def headMap {X : A} (I : InjectiveResolution X) : X ⟶ I.cocomplex.X 0 :=
  I.ι.f 0

/-- Extract the short exact sequence `0 ⟶ X ⟶ I⁰ ⟶ cycles₁(I•) ⟶ 0` at degree `0` of any
Mathlib `InjectiveResolution X`. -/
abbrev headShortComplex {X : A} (I : InjectiveResolution X) : ShortComplex A :=
  ShortComplex.mk (headMap I) (I.cocomplex.toCycles 0 1) <| by
    rw [← cancel_mono (I.cocomplex.iCycles 1), Category.assoc, HomologicalComplex.toCycles_i,
      zero_comp]
    exact I.ι_f_zero_comp_complex_d

theorem shortExact_headShortComplex {X : A} (I : InjectiveResolution X) :
    (headShortComplex I).ShortExact := by
  have hker : IsLimit (KernelFork.ofι (headMap I) (headShortComplex I).zero) := by
    refine KernelFork.IsLimit.ofι _ _ (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs m hm ↦ ?_)
    · refine I.isLimitKernelFork.lift (KernelFork.ofι s ?_)
      rw [← HomologicalComplex.toCycles_i (K := I.cocomplex) 0 1, ← Category.assoc]
      change (s ≫ (headShortComplex I).g) ≫ I.cocomplex.iCycles 1 = 0
      rw [hs, zero_comp]
    · exact I.isLimitKernelFork.fac _ WalkingParallelPair.zero
    · refine Fork.IsLimit.hom_ext I.isLimitKernelFork ?_
      change m ≫ headMap I = I.isLimitKernelFork.lift (KernelFork.ofι s _) ≫ headMap I
      exact hm.trans (I.isLimitKernelFork.fac (KernelFork.ofι s _) WalkingParallelPair.zero).symm
  have hepi : Epi (I.cocomplex.toCycles 0 1) := by
    have hsc : (I.cocomplex.sc' 0 1 2).Exact := I.exact_succ 0
    have : Epi (I.cocomplex.sc' 0 1 2).toCycles := hsc.epi_toCycles
    let e := I.cocomplex.cyclesIsoSc' 0 1 2 (by simp) (by simp)
    have hcomp : I.cocomplex.toCycles 0 1 ≫ e.hom = (I.cocomplex.sc' 0 1 2).toCycles :=
      I.cocomplex.toCycles_cyclesIsoSc'_hom 0 1 2 (by simp) (by simp)
    have : Epi (I.cocomplex.toCycles 0 1 ≫ e.hom) := by
      rw [hcomp]; infer_instance
    have h2 : Epi ((I.cocomplex.toCycles 0 1 ≫ e.hom) ≫ e.inv) := inferInstance
    rw [Category.assoc, Iso.hom_inv_id, comp_id] at h2
    exact h2
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ hker
      mono_f := mono_of_isLimit_fork hker
      epi_g := hepi }

/-- Extract the short exact sequence `0 ⟶ cyclesₖ₊₁(I•) ⟶ Iᵏ⁺¹ ⟶ cyclesₖ₊₂(I•) ⟶ 0` at degree
`k + 1` of any Mathlib `InjectiveResolution X`. -/
abbrev stepShortComplex {X : A} (I : InjectiveResolution X) (k : ℕ) : ShortComplex A :=
  ShortComplex.mk (I.cocomplex.iCycles (k + 1)) (I.cocomplex.toCycles (k + 1) (k + 2)) <| by
    rw [← cancel_mono (I.cocomplex.iCycles (k + 2)), Category.assoc, HomologicalComplex.toCycles_i,
      HomologicalComplex.iCycles_d, zero_comp]

theorem shortExact_stepShortComplex {X : A} (I : InjectiveResolution X) (k : ℕ) :
    (stepShortComplex I k).ShortExact := by
  have hcyc : IsLimit (KernelFork.ofι (I.cocomplex.iCycles (k + 1))
      (I.cocomplex.iCycles_d (k + 1) (k + 2))) :=
    I.cocomplex.cyclesIsKernel (k + 1) (k + 2) (by simp)
  have hker : IsLimit (KernelFork.ofι (I.cocomplex.iCycles (k + 1))
      (stepShortComplex I k).zero) := by
    refine KernelFork.IsLimit.ofι _ _ (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs m hm ↦ ?_)
    · refine hcyc.lift (KernelFork.ofι s ?_)
      rw [← HomologicalComplex.toCycles_i (K := I.cocomplex) (k + 1) (k + 2), ← Category.assoc]
      change (s ≫ (stepShortComplex I k).g) ≫ I.cocomplex.iCycles (k + 2) = 0
      rw [hs, zero_comp]
    · exact hcyc.fac _ WalkingParallelPair.zero
    · refine Fork.IsLimit.hom_ext hcyc ?_
      change m ≫ I.cocomplex.iCycles (k + 1) =
        hcyc.lift (KernelFork.ofι s _) ≫ I.cocomplex.iCycles (k + 1)
      exact hm.trans (hcyc.fac (KernelFork.ofι s _) WalkingParallelPair.zero).symm
  have hepi : Epi (I.cocomplex.toCycles (k + 1) (k + 2)) := by
    have hsc : (I.cocomplex.sc' (k + 1) (k + 2) (k + 3)).Exact := I.exact_succ (k + 1)
    have : Epi (I.cocomplex.sc' (k + 1) (k + 2) (k + 3)).toCycles := hsc.epi_toCycles
    let e := I.cocomplex.cyclesIsoSc' (k + 1) (k + 2) (k + 3) (by simp) (by simp)
    have hcomp : I.cocomplex.toCycles (k + 1) (k + 2) ≫ e.hom =
        (I.cocomplex.sc' (k + 1) (k + 2) (k + 3)).toCycles :=
      I.cocomplex.toCycles_cyclesIsoSc'_hom (k + 1) (k + 2) (k + 3) (by simp) (by simp)
    have : Epi (I.cocomplex.toCycles (k + 1) (k + 2) ≫ e.hom) := by
      rw [hcomp]; infer_instance
    have h2 : Epi ((I.cocomplex.toCycles (k + 1) (k + 2) ≫ e.hom) ≫ e.inv) := inferInstance
    rw [Category.assoc, Iso.hom_inv_id, comp_id] at h2
    exact h2
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ hker
      mono_f := mono_of_isLimit_fork hker
      epi_g := hepi }

/-- Tail truncated resolution starting at `cycles_{k+1}(I•)` of remaining length `m + 1`. -/
def ofInjectiveResolutionTail {X : A} (I : InjectiveResolution X) :
    ∀ (k m : ℕ), TruncatedInjectiveResolution (I.cocomplex.cycles (k + 1)) m
  | k, 0 =>
    .base (stepShortComplex I k) (shortExact_stepShortComplex I k) rfl (I.injective (k + 1))
  | k, m + 1 =>
    .step (stepShortComplex I k) (shortExact_stepShortComplex I k) rfl (I.injective (k + 1))
      (ofInjectiveResolutionTail I (k + 1) m)

/-- Extract a truncated injective resolution `0 ⟶ X ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ Zⁿ⁺¹ ⟶ 0` of length `n + 1`
from any Mathlib `InjectiveResolution X`, with `J = cycles_{n+1}(I•)`. -/
def ofInjectiveResolution {X : A} (I : InjectiveResolution X) :
    ∀ (n : ℕ), TruncatedInjectiveResolution X n
  | 0 => .base (headShortComplex I) (shortExact_headShortComplex I) rfl (I.injective 0)
  | n + 1 =>
    .step (headShortComplex I) (shortExact_headShortComplex I) rfl (I.injective 0)
      (ofInjectiveResolutionTail I 0 n)

theorem ofInjectiveResolutionTail_lastInjective {X : A} (I : InjectiveResolution X) (k m : ℕ) :
    (ofInjectiveResolutionTail I k m).lastInjective = I.cocomplex.X (k + m + 1) := by
  induction m generalizing k with
  | zero => simp [ofInjectiveResolutionTail, lastInjective]
  | succ m ih =>
    simpa [ofInjectiveResolutionTail, lastInjective, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using ih (k + 1)

theorem ofInjectiveResolutionTail_tailObj {X : A} (I : InjectiveResolution X) (k m : ℕ) :
    (ofInjectiveResolutionTail I k m).tailObj = I.cocomplex.cycles (k + m + 2) := by
  induction m generalizing k with
  | zero => simp [ofInjectiveResolutionTail, tailObj]
  | succ m ih =>
    simpa [ofInjectiveResolutionTail, tailObj, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using ih (k + 1)

end TruncatedInjectiveResolution

/-- **HTT Remark 7.2.2.17 (3) (algebraic core).** For any injective-vanishing `δ`-functor `T` and
any truncated injective resolution `0 ⟶ X ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J ⟶ 0`, there is a canonical
isomorphism `Tⁿ⁺¹(X) ≅ cokernel (T⁰(Iⁿ ⟶ J))`. -/
def DeltaFunctor.isoCokernelOfTruncatedResolution {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) :
    ∀ {X : A} {n : ℕ} (R : TruncatedInjectiveResolution X n),
      (T.obj (n + 1)).obj X ≅ cokernel ((T.obj 0).map R.lastMap)
  | _, 0, .base _ hS hX hI =>
    letI := hI
    (T.obj 1).mapIso (eqToIso hX.symm) ≪≫ DeltaFunctor.isoCokernelOfShortExact hT hS
  | _, n + 1, .step _ hS hX hI tail =>
    letI := hI
    (T.obj (n + 2)).mapIso (eqToIso hX.symm) ≪≫
      (DeltaFunctor.δIsoOfInjective hT n hS).symm ≪≫
      DeltaFunctor.isoCokernelOfTruncatedResolution hT tail

/-! ### Section 4: Full injective-resolution cohomology and `Functor.rightDerived` comparison -/

section RightDerivedComparison

/-- For a left exact functor `F : A ⥤ B` and a cochain complex `K` in `A`, `F(K.cycles i)` is
canonically isomorphic to `(F(K)).cycles i`. -/
def mapCyclesIso (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex A ℕ) (i : ℕ) :
    F.obj (K.cycles i) ≅ ((F.mapHomologicalComplex _).obj K).cycles i :=
  IsLimit.conePointUniqueUpToIso
    (KernelFork.mapIsLimit _ (K.cyclesIsKernel i (i + 1) (by simp)) F)
    (((F.mapHomologicalComplex _).obj K).cyclesIsKernel i (i + 1) (by simp))

@[reassoc (attr := simp)]
theorem mapCyclesIso_hom_iCycles (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex A ℕ) (i : ℕ) :
    (mapCyclesIso F K i).hom ≫ ((F.mapHomologicalComplex _).obj K).iCycles i =
      F.map (K.iCycles i) := by
  simpa [mapCyclesIso] using
    IsLimit.conePointUniqueUpToIso_hom_comp
      (KernelFork.mapIsLimit _ (K.cyclesIsKernel i (i + 1) (by simp)) F)
      (((F.mapHomologicalComplex _).obj K).cyclesIsKernel i (i + 1) (by simp))
      WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem map_toCycles_comp_mapCyclesIso_hom (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (K : CochainComplex A ℕ) (i j : ℕ) :
    F.map (K.toCycles i j) ≫ (mapCyclesIso F K j).hom =
      ((F.mapHomologicalComplex _).obj K).toCycles i j := by
  rw [← cancel_mono (((F.mapHomologicalComplex _).obj K).iCycles j), Category.assoc,
    mapCyclesIso_hom_iCycles, ← F.map_comp, HomologicalComplex.toCycles_i,
    HomologicalComplex.toCycles_i]
  rfl

@[reassoc]
theorem mapCyclesIso_naturality (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    {K L : CochainComplex A ℕ} (φ : K ⟶ L) (i : ℕ) :
    F.map (HomologicalComplex.cyclesMap φ i) ≫ (mapCyclesIso F L i).hom =
      (mapCyclesIso F K i).hom ≫
        HomologicalComplex.cyclesMap ((F.mapHomologicalComplex _).map φ) i := by
  rw [← cancel_mono (((F.mapHomologicalComplex _).obj L).iCycles i), Category.assoc,
    Category.assoc, mapCyclesIso_hom_iCycles, ← F.map_comp, HomologicalComplex.cyclesMap_i,
    F.map_comp, HomologicalComplex.cyclesMap_i, mapCyclesIso_hom_iCycles_assoc]
  rfl

/-- Natural comparison isomorphism `(T.obj 0).obj X ≅ H⁰(T⁰(I•))` in degree `0`. -/
def DeltaFunctor.isoHomologyZeroOfInjectiveResolution (T : DeltaFunctor A B)
    {X : A} (I : InjectiveResolution X) :
    letI := T.additive 0
    (T.obj 0).obj X ≅
      ((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ) |>.obj I.cocomplex).homology 0 := by
  letI := T.additive 0
  haveI := T.preservesFiniteLimits_obj_zero
  exact asIso (I.toRightDerivedZero' (T.obj 0)) ≪≫ CochainComplex.isoHomologyπ₀ _

@[reassoc]
theorem DeltaFunctor.isoHomologyZeroOfInjectiveResolution_naturality (T : DeltaFunctor A B)
    {X Y : A} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    letI := T.additive 0
    (T.obj 0).map f ≫ (T.isoHomologyZeroOfInjectiveResolution J).hom =
      (T.isoHomologyZeroOfInjectiveResolution I).hom ≫
        HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) 0 := by
  let _ := T.additive 0
  have _ := T.preservesFiniteLimits_obj_zero
  dsimp only [DeltaFunctor.isoHomologyZeroOfInjectiveResolution, Iso.trans_hom, asIso_hom]
  rw [InjectiveResolution.toRightDerivedZero'_naturality_assoc f I J φ comm (T.obj 0),
    Category.assoc]
  exact congrArg (I.toRightDerivedZero' (T.obj 0) ≫ ·)
    (HomologicalComplex.homologyπ_naturality (((T.obj 0).mapHomologicalComplex _).map φ) 0).symm

/-- Helper: transporting a cokernel colimit of `f'` along an isomorphism `e` satisfying
`f ≫ e.hom = f'`. -/
def isColimitCokernelOfIso {X Y Y' Z : B} {f : X ⟶ Y} {f' : X ⟶ Y'} (e : Y ≅ Y')
    (hf : f ≫ e.hom = f') {π : Y' ⟶ Z} {w : f' ≫ π = 0}
    (hπ : IsColimit (CokernelCofork.ofπ π w)) :
    IsColimit (CokernelCofork.ofπ (f := f) (e.hom ≫ π) (by rw [← Category.assoc, hf, w])) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun s hs ↦
      let cs : CokernelCofork f' := CokernelCofork.ofπ (e.inv ≫ s) (by
        rw [← hf, Category.assoc, Iso.hom_inv_id_assoc]
        exact hs)
      hπ.desc cs)
    (fun s hs ↦ by
      let cs : CokernelCofork f' := CokernelCofork.ofπ (e.inv ≫ s) (by
        rw [← hf, Category.assoc, Iso.hom_inv_id_assoc]
        exact hs)
      have hfac : π ≫ hπ.desc cs = e.inv ≫ s := hπ.fac cs WalkingParallelPair.one
      rw [Category.assoc, hfac, Iso.hom_inv_id_assoc])
    (fun s hs m hm ↦ Cofork.IsColimit.hom_ext hπ (by
      let cs : CokernelCofork f' := CokernelCofork.ofπ (e.inv ≫ s) (by
        rw [← hf, Category.assoc, Iso.hom_inv_id_assoc]
        exact hs)
      have hfac : π ≫ hπ.desc cs = e.inv ≫ s := hπ.fac cs WalkingParallelPair.one
      change π ≫ m = π ≫ hπ.desc cs
      rw [hfac, ← cancel_epi e.hom, ← Category.assoc, hm, Iso.hom_inv_id_assoc]))

/-- For `n ≥ 1`, canonical isomorphism from `T^{m+1}(Z^{k+1}(I•))` to `H^{k+m+2}(T⁰(I•))` built by
dimension shifting along the short exact sequences `0 ⟶ Z^j ⟶ I^j ⟶ Z^{j+1} ⟶ 0`. -/
def shiftTailIsoHomology {T : DeltaFunctor A B} (hT : T.VanishesOnInjectives)
    {X : A} (I : InjectiveResolution X) :
    ∀ (k m : ℕ),
      letI := T.additive 0
      (T.obj (m + 1)).obj (I.cocomplex.cycles (k + 1)) ≅
        ((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ) |>.obj I.cocomplex).homology
          (k + m + 2)
  | k, 0 => by
    letI := T.additive 0
    haveI := T.preservesFiniteLimits_obj_zero
    haveI : Injective (TruncatedInjectiveResolution.stepShortComplex I k).X₂ := I.injective (k + 1)
    let FK := ((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    have hδ := DeltaFunctor.isCokernel_δ_zero_of_injective hT
      (TruncatedInjectiveResolution.shortExact_stepShortComplex I k)
    let eCyc := mapCyclesIso (T.obj 0) I.cocomplex (k + 2)
    have hH' := isColimitCokernelOfIso eCyc
      (map_toCycles_comp_mapCyclesIso_hom (T.obj 0) I.cocomplex (k + 1) (k + 2))
      (FK.homologyIsCokernel (k + 1) (k + 2) (by simp))
    exact IsColimit.coconePointUniqueUpToIso hδ hH'
  | k, m + 1 => by
    letI := T.additive 0
    haveI : Injective (TruncatedInjectiveResolution.stepShortComplex I k).X₂ := I.injective (k + 1)
    exact (DeltaFunctor.δIsoOfInjective hT m
        (TruncatedInjectiveResolution.shortExact_stepShortComplex I k)).symm ≪≫
      shiftTailIsoHomology hT I (k + 1) m ≪≫
      eqToIso (by congr 1; omega)

private theorem δ_zero_comp_shiftTailIsoHomology_zero {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) {X : A} (I : InjectiveResolution X) (k : ℕ) :
    letI := T.additive 0
    haveI := T.preservesFiniteLimits_obj_zero
    T.δ 0 (TruncatedInjectiveResolution.shortExact_stepShortComplex I k) ≫
      (shiftTailIsoHomology hT I k 0).hom =
      (mapCyclesIso (T.obj 0) I.cocomplex (k + 2)).hom ≫
        (((T.obj 0).mapHomologicalComplex _).obj I.cocomplex).homologyπ (k + 2) := by
  let _ := T.additive 0
  have _ := T.preservesFiniteLimits_obj_zero
  have : Injective (TruncatedInjectiveResolution.stepShortComplex I k).X₂ := I.injective (k + 1)
  simpa [shiftTailIsoHomology] using
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (DeltaFunctor.isCokernel_δ_zero_of_injective hT
        (TruncatedInjectiveResolution.shortExact_stepShortComplex I k))
      (isColimitCokernelOfIso (mapCyclesIso (T.obj 0) I.cocomplex (k + 2))
        (map_toCycles_comp_mapCyclesIso_hom (T.obj 0) I.cocomplex (k + 1) (k + 2))
        ((((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyIsCokernel
          (k + 1) (k + 2) (by simp)))
      WalkingParallelPair.one

/-- Morphism between `stepShortComplex I k` and `stepShortComplex J k` induced by a cochain map
`φ : I.cocomplex ⟶ J.cocomplex`. -/
private def stepShortComplexHom {X Y : A} {I : InjectiveResolution X} {J : InjectiveResolution Y}
    (φ : I.cocomplex ⟶ J.cocomplex) (k : ℕ) :
    TruncatedInjectiveResolution.stepShortComplex I k ⟶
      TruncatedInjectiveResolution.stepShortComplex J k where
  τ₁ := HomologicalComplex.cyclesMap φ (k + 1)
  τ₂ := φ.f (k + 1)
  τ₃ := HomologicalComplex.cyclesMap φ (k + 2)
  comm₁₂ := HomologicalComplex.cyclesMap_i φ (k + 1)
  comm₂₃ := by
    change φ.f (k + 1) ≫ J.cocomplex.toCycles (k + 1) (k + 2) =
      I.cocomplex.toCycles (k + 1) (k + 2) ≫ HomologicalComplex.cyclesMap φ (k + 2)
    rw [← cancel_mono (J.cocomplex.iCycles (k + 2)), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i_assoc,
      HomologicalComplex.toCycles_i]
    exact φ.comm (k + 1) (k + 2)

/-- Morphism between `headShortComplex I` and `headShortComplex J` induced by `f : X ⟶ Y` and a
cochain lift `φ : I.cocomplex ⟶ J.cocomplex`. -/
private def headShortComplexHom {X Y : A} (f : X ⟶ Y)
    {I : InjectiveResolution X} {J : InjectiveResolution Y}
    (φ : I.cocomplex ⟶ J.cocomplex) (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    TruncatedInjectiveResolution.headShortComplex I ⟶
      TruncatedInjectiveResolution.headShortComplex J where
  τ₁ := f
  τ₂ := φ.f 0
  τ₃ := HomologicalComplex.cyclesMap φ 1
  comm₁₂ := comm.symm
  comm₂₃ := by
    change φ.f 0 ≫ J.cocomplex.toCycles 0 1 =
      I.cocomplex.toCycles 0 1 ≫ HomologicalComplex.cyclesMap φ 1
    rw [← cancel_mono (J.cocomplex.iCycles 1), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i_assoc,
      HomologicalComplex.toCycles_i]
    exact φ.comm 0 1

private theorem shiftTailIsoHomology_naturality {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) {X Y : A}
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) :
    ∀ (k m : ℕ),
      letI := T.additive 0
      (T.obj (m + 1)).map (HomologicalComplex.cyclesMap φ (k + 1)) ≫
        (shiftTailIsoHomology hT J k m).hom =
      (shiftTailIsoHomology hT I k m).hom ≫
        HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) (k + m + 2)
  | k, 0 => by
    let _ := T.additive 0
    have _ := T.preservesFiniteLimits_obj_zero
    have : Injective (TruncatedInjectiveResolution.stepShortComplex I k).X₂ := I.injective (k + 1)
    have hE₁ := TruncatedInjectiveResolution.shortExact_stepShortComplex I k
    have hE₂ := TruncatedInjectiveResolution.shortExact_stepShortComplex J k
    have : Epi (T.δ 0 hE₁) := T.epi_δ_of_map_eq_zero 0 hE₁ ((hT 0 _).eq_of_tgt _ _)
    rw [← cancel_epi (T.δ 0 hE₁)]
    calc
      T.δ 0 hE₁ ≫ (T.obj 1).map (HomologicalComplex.cyclesMap φ (k + 1)) ≫
          (shiftTailIsoHomology hT J k 0).hom
        = (T.δ 0 hE₁ ≫ (T.obj 1).map (stepShortComplexHom φ k).τ₁) ≫
            (shiftTailIsoHomology hT J k 0).hom := (Category.assoc _ _ _).symm
      _ = ((T.obj 0).map (HomologicalComplex.cyclesMap φ (k + 2)) ≫ T.δ 0 hE₂) ≫
            (shiftTailIsoHomology hT J k 0).hom := by
              rw [← T.δ_naturality 0 hE₁ hE₂ (stepShortComplexHom φ k)]
              rfl
      _ = (T.obj 0).map (HomologicalComplex.cyclesMap φ (k + 2)) ≫
            (T.δ 0 hE₂ ≫ (shiftTailIsoHomology hT J k 0).hom) := Category.assoc _ _ _
      _ = (T.obj 0).map (HomologicalComplex.cyclesMap φ (k + 2)) ≫
            (mapCyclesIso (T.obj 0) J.cocomplex (k + 2)).hom ≫
              (((T.obj 0).mapHomologicalComplex _).obj J.cocomplex).homologyπ (k + 2) := by
                rw [δ_zero_comp_shiftTailIsoHomology_zero hT J k]
      _ = (mapCyclesIso (T.obj 0) I.cocomplex (k + 2)).hom ≫
            HomologicalComplex.cyclesMap (((T.obj 0).mapHomologicalComplex _).map φ) (k + 2) ≫
              (((T.obj 0).mapHomologicalComplex _).obj J.cocomplex).homologyπ (k + 2) := by
                rw [mapCyclesIso_naturality_assoc]
      _ = (mapCyclesIso (T.obj 0) I.cocomplex (k + 2)).hom ≫
            (((T.obj 0).mapHomologicalComplex _).obj I.cocomplex).homologyπ (k + 2) ≫
              HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) (k + 2) := by
                rw [HomologicalComplex.homologyπ_naturality]
      _ = (T.δ 0 hE₁ ≫ (shiftTailIsoHomology hT I k 0).hom) ≫
            HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) (k + 2) := by
              rw [← Category.assoc, ← δ_zero_comp_shiftTailIsoHomology_zero hT I k]
      _ = T.δ 0 hE₁ ≫ (shiftTailIsoHomology hT I k 0).hom ≫
            HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) (k + 2) :=
              Category.assoc _ _ _
  | k, m + 1 => by
    let _ := T.additive 0
    have : Injective (TruncatedInjectiveResolution.stepShortComplex I k).X₂ := I.injective (k + 1)
    have : Injective (TruncatedInjectiveResolution.stepShortComplex J k).X₂ := J.injective (k + 1)
    have hE₁ := TruncatedInjectiveResolution.shortExact_stepShortComplex I k
    have hE₂ := TruncatedInjectiveResolution.shortExact_stepShortComplex J k
    have : IsIso (T.δ (m + 1) hE₁) := DeltaFunctor.isIso_δ_of_injective hT m hE₁
    have : IsIso (T.δ (m + 1) hE₂) := DeltaFunctor.isIso_δ_of_injective hT m hE₂
    have hih := shiftTailIsoHomology_naturality hT I J φ (k + 1) m
    have hδnat : (T.obj (m + 1)).map (HomologicalComplex.cyclesMap φ (k + 2)) ≫ T.δ (m + 1) hE₂ =
        T.δ (m + 1) hE₁ ≫ (T.obj (m + 2)).map (HomologicalComplex.cyclesMap φ (k + 1)) :=
      T.δ_naturality (m + 1) hE₁ hE₂ (stepShortComplexHom φ k)
    have hδinv : (T.obj (m + 2)).map (HomologicalComplex.cyclesMap φ (k + 1)) ≫
        (DeltaFunctor.δIsoOfInjective hT m hE₂).inv =
        (DeltaFunctor.δIsoOfInjective hT m hE₁).inv ≫
          (T.obj (m + 1)).map (HomologicalComplex.cyclesMap φ (k + 2)) := by
      rw [← cancel_epi (DeltaFunctor.δIsoOfInjective hT m hE₁).hom, Iso.hom_inv_id_assoc]
      rw [← cancel_mono (DeltaFunctor.δIsoOfInjective hT m hE₂).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, comp_id]
      exact hδnat.symm
    have heqHom : ∀ {a b : ℕ} (hab : a = b),
        HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) a ≫
          eqToHom (by rw [hab]) =
        eqToHom (by rw [hab]) ≫
          HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) b := by
      rintro a _ rfl; simp
    dsimp only [shiftTailIsoHomology, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
    rw [reassoc_of% hδinv, reassoc_of% hih, Category.assoc, Category.assoc,
      heqHom (a := k + 1 + m + 2) (b := k + (m + 1) + 2) (by omega)]

/-- **Full injective-resolution comparison (HTT Remark 7.2.2.17).** For any injective-vanishing
cohomological `δ`-functor `T : DeltaFunctor A B`, any object `X : A`, any Mathlib injective
resolution `I : InjectiveResolution X`, and any degree `n : ℕ`, there is a canonical isomorphism
`Tⁿ(X) ≅ Hⁿ(T⁰(I•))`. -/
def DeltaFunctor.isoHomologyOfInjectiveResolution {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) {X : A} (I : InjectiveResolution X) :
    ∀ (n : ℕ),
      letI := T.additive 0
      (T.obj n).obj X ≅
        ((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ) |>.obj I.cocomplex).homology n
  | 0 => T.isoHomologyZeroOfInjectiveResolution I
  | 1 => by
    letI := T.additive 0
    haveI := T.preservesFiniteLimits_obj_zero
    haveI : Injective (TruncatedInjectiveResolution.headShortComplex I).X₂ := I.injective 0
    let FK := ((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    have hδ := DeltaFunctor.isCokernel_δ_zero_of_injective hT
      (TruncatedInjectiveResolution.shortExact_headShortComplex I)
    let eCyc := mapCyclesIso (T.obj 0) I.cocomplex 1
    have hH' := isColimitCokernelOfIso eCyc
      (map_toCycles_comp_mapCyclesIso_hom (T.obj 0) I.cocomplex 0 1)
      (FK.homologyIsCokernel 0 1 (by simp))
    exact IsColimit.coconePointUniqueUpToIso hδ hH'
  | n + 2 => by
    letI := T.additive 0
    haveI : Injective (TruncatedInjectiveResolution.headShortComplex I).X₂ := I.injective 0
    exact (DeltaFunctor.δIsoOfInjective hT n
        (TruncatedInjectiveResolution.shortExact_headShortComplex I)).symm ≪≫
      shiftTailIsoHomology hT I 0 n ≪≫
      eqToIso (by congr 1; omega)

/-- Naturality of `isoHomologyOfInjectiveResolution` with respect to any morphism `f : X ⟶ Y`
and any cochain lift `φ : I.cocomplex ⟶ J.cocomplex` of `f`. -/
@[reassoc]
theorem DeltaFunctor.isoHomologyOfInjectiveResolution_naturality {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) {X Y : A} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    letI := T.additive 0
    (T.obj n).map f ≫ (T.isoHomologyOfInjectiveResolution hT J n).hom =
      (T.isoHomologyOfInjectiveResolution hT I n).hom ≫
        HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) n := by
  let _ := T.additive 0
  match n with
  | 0 => exact T.isoHomologyZeroOfInjectiveResolution_naturality f I J φ comm
  | 1 =>
    have _ := T.preservesFiniteLimits_obj_zero
    have : Injective (TruncatedInjectiveResolution.headShortComplex I).X₂ := I.injective 0
    have : Injective (TruncatedInjectiveResolution.headShortComplex J).X₂ := J.injective 0
    have hE₁ := TruncatedInjectiveResolution.shortExact_headShortComplex I
    have hE₂ := TruncatedInjectiveResolution.shortExact_headShortComplex J
    have : Epi (T.δ 0 hE₁) := T.epi_δ_of_map_eq_zero 0 hE₁ ((hT 0 _).eq_of_tgt _ _)
    have hfac₁ : T.δ 0 hE₁ ≫ (T.isoHomologyOfInjectiveResolution hT I 1).hom =
        (mapCyclesIso (T.obj 0) I.cocomplex 1).hom ≫
          (((T.obj 0).mapHomologicalComplex _).obj I.cocomplex).homologyπ 1 := by
      simpa [DeltaFunctor.isoHomologyOfInjectiveResolution] using
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (DeltaFunctor.isCokernel_δ_zero_of_injective hT hE₁)
          (isColimitCokernelOfIso (mapCyclesIso (T.obj 0) I.cocomplex 1)
            (map_toCycles_comp_mapCyclesIso_hom (T.obj 0) I.cocomplex 0 1)
            ((((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyIsCokernel
              0 1 (by simp)))
          WalkingParallelPair.one
    have hfac₂ : T.δ 0 hE₂ ≫ (T.isoHomologyOfInjectiveResolution hT J 1).hom =
        (mapCyclesIso (T.obj 0) J.cocomplex 1).hom ≫
          (((T.obj 0).mapHomologicalComplex _).obj J.cocomplex).homologyπ 1 := by
      simpa [DeltaFunctor.isoHomologyOfInjectiveResolution] using
        IsColimit.comp_coconePointUniqueUpToIso_hom
          (DeltaFunctor.isCokernel_δ_zero_of_injective hT hE₂)
          (isColimitCokernelOfIso (mapCyclesIso (T.obj 0) J.cocomplex 1)
            (map_toCycles_comp_mapCyclesIso_hom (T.obj 0) J.cocomplex 0 1)
            ((((T.obj 0).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).homologyIsCokernel
              0 1 (by simp)))
          WalkingParallelPair.one
    rw [← cancel_epi (T.δ 0 hE₁)]
    calc
      T.δ 0 hE₁ ≫ (T.obj 1).map f ≫ (T.isoHomologyOfInjectiveResolution hT J 1).hom
        = (T.δ 0 hE₁ ≫ (T.obj 1).map (headShortComplexHom f φ comm).τ₁) ≫
            (T.isoHomologyOfInjectiveResolution hT J 1).hom := (Category.assoc _ _ _).symm
      _ = ((T.obj 0).map (HomologicalComplex.cyclesMap φ 1) ≫ T.δ 0 hE₂) ≫
            (T.isoHomologyOfInjectiveResolution hT J 1).hom := by
              rw [← T.δ_naturality 0 hE₁ hE₂ (headShortComplexHom f φ comm)]
              rfl
      _ = (T.obj 0).map (HomologicalComplex.cyclesMap φ 1) ≫
            (T.δ 0 hE₂ ≫ (T.isoHomologyOfInjectiveResolution hT J 1).hom) := Category.assoc _ _ _
      _ = (T.obj 0).map (HomologicalComplex.cyclesMap φ 1) ≫
            (mapCyclesIso (T.obj 0) J.cocomplex 1).hom ≫
              (((T.obj 0).mapHomologicalComplex _).obj J.cocomplex).homologyπ 1 := by
                rw [hfac₂]
      _ = (mapCyclesIso (T.obj 0) I.cocomplex 1).hom ≫
            HomologicalComplex.cyclesMap (((T.obj 0).mapHomologicalComplex _).map φ) 1 ≫
              (((T.obj 0).mapHomologicalComplex _).obj J.cocomplex).homologyπ 1 := by
                rw [mapCyclesIso_naturality_assoc]
      _ = (mapCyclesIso (T.obj 0) I.cocomplex 1).hom ≫
            (((T.obj 0).mapHomologicalComplex _).obj I.cocomplex).homologyπ 1 ≫
              HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) 1 := by
                rw [HomologicalComplex.homologyπ_naturality]
      _ = (T.δ 0 hE₁ ≫ (T.isoHomologyOfInjectiveResolution hT I 1).hom) ≫
            HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) 1 := by
              rw [← Category.assoc, ← hfac₁]
      _ = T.δ 0 hE₁ ≫ (T.isoHomologyOfInjectiveResolution hT I 1).hom ≫
            HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) 1 :=
              Category.assoc _ _ _
  | n + 2 =>
    have : Injective (TruncatedInjectiveResolution.headShortComplex I).X₂ := I.injective 0
    have : Injective (TruncatedInjectiveResolution.headShortComplex J).X₂ := J.injective 0
    have hE₁ := TruncatedInjectiveResolution.shortExact_headShortComplex I
    have hE₂ := TruncatedInjectiveResolution.shortExact_headShortComplex J
    have : IsIso (T.δ (n + 1) hE₁) := DeltaFunctor.isIso_δ_of_injective hT n hE₁
    have : IsIso (T.δ (n + 1) hE₂) := DeltaFunctor.isIso_δ_of_injective hT n hE₂
    have hδnat : (T.obj (n + 1)).map (HomologicalComplex.cyclesMap φ 1) ≫ T.δ (n + 1) hE₂ =
        T.δ (n + 1) hE₁ ≫ (T.obj (n + 2)).map f :=
      T.δ_naturality (n + 1) hE₁ hE₂ (headShortComplexHom f φ comm)
    have hδinv : (T.obj (n + 2)).map f ≫
        (DeltaFunctor.δIsoOfInjective hT n hE₂).inv =
        (DeltaFunctor.δIsoOfInjective hT n hE₁).inv ≫
          (T.obj (n + 1)).map (HomologicalComplex.cyclesMap φ 1) := by
      rw [← cancel_epi (DeltaFunctor.δIsoOfInjective hT n hE₁).hom, Iso.hom_inv_id_assoc]
      rw [← cancel_mono (DeltaFunctor.δIsoOfInjective hT n hE₂).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, comp_id]
      exact hδnat.symm
    have htail := shiftTailIsoHomology_naturality hT I J φ 0 n
    have heqHom : ∀ {a b : ℕ} (hab : a = b),
        HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) a ≫
          eqToHom (by rw [hab]) =
        eqToHom (by rw [hab]) ≫
          HomologicalComplex.homologyMap (((T.obj 0).mapHomologicalComplex _).map φ) b := by
      rintro a _ rfl; simp
    dsimp only [DeltaFunctor.isoHomologyOfInjectiveResolution, Iso.trans_hom, Iso.symm_hom,
      eqToIso.hom]
    rw [reassoc_of% hδinv, reassoc_of% htail, Category.assoc, Category.assoc,
      heqHom (a := 0 + n + 2) (b := n + 2) (by omega)]

/-- Natural isomorphism `Tⁿ ≅ (T⁰).rightDerived n` for any injective-vanishing cohomological
`δ`-functor `T` on an abelian category with injective resolutions. -/
def DeltaFunctor.isoRightDerived [HasInjectiveResolutions A] {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) (n : ℕ) :
    letI := T.additive 0
    T.obj n ≅ (T.obj 0).rightDerived n := by
  letI := T.additive 0
  refine NatIso.ofComponents
    (fun X ↦ T.isoHomologyOfInjectiveResolution hT (injectiveResolution X) n ≪≫
      ((injectiveResolution X).isoRightDerivedObj (T.obj 0) n).symm)
    (fun {X Y} f ↦ ?_)
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [T.isoHomologyOfInjectiveResolution_naturality_assoc hT f
    (injectiveResolution X) (injectiveResolution Y)
    (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X))
    (InjectiveResolution.desc_commutes_zero f _ _) n, Category.assoc]
  exact congrArg ((T.isoHomologyOfInjectiveResolution hT (injectiveResolution X) n).hom ≫ ·)
    (InjectiveResolution.isoRightDerivedObj_inv_naturality f
      (injectiveResolution X) (injectiveResolution Y)
      (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X))
      (InjectiveResolution.desc_commutes_zero f _ _) (T.obj 0) n).symm

/-- Natural isomorphism `Tⁿ ≅ Γ.rightDerived n` for any injective-vanishing `δ`-functor `T`
equipped with a degree-`0` natural isomorphism `e₀ : T⁰ ≅ Γ` to an additive functor `Γ`. -/
def DeltaFunctor.isoRightDerivedOfIsoZero [HasInjectiveResolutions A] {T : DeltaFunctor A B}
    (hT : T.VanishesOnInjectives) (Γ : A ⥤ B) [Γ.Additive] (e₀ : T.obj 0 ≅ Γ) (n : ℕ) :
    T.obj n ≅ Γ.rightDerived n :=
  letI := T.additive 0
  T.isoRightDerived hT n ≪≫
    { hom := NatTrans.rightDerived e₀.hom n
      inv := NatTrans.rightDerived e₀.inv n
      hom_inv_id := by rw [← NatTrans.rightDerived_comp, e₀.hom_inv_id, NatTrans.rightDerived_id]
      inv_hom_id := by rw [← NatTrans.rightDerived_comp, e₀.inv_hom_id, NatTrans.rightDerived_id] }

end RightDerivedComparison

end DeltaFunctors

/-! ### Section 5: Sheaf cohomology on a small site and HTT Remark 7.2.2.17 comparison -/

section SheafSiteComparison

universe v

variable {C : Type v} [SmallCategory.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}]

/-- The global sections functor `Γ(C; -) : Sheaf J AddCommGrpCat ⥤ AddCommGrpCat` evaluated at a
terminal object `T` of the site `C`. -/
def globalSectionsFunctor {T : C} (_hT : IsTerminal T) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op T)

omit [HasSheafify J AddCommGrpCat.{v}] in
/-- `globalSectionsFunctor J hT` is an additive functor. -/
theorem globalSectionsFunctor_additive {T : C} (hT : IsTerminal T) :
    (globalSectionsFunctor J hT).Additive := by
  dsimp [globalSectionsFunctor]
  infer_instance

/-- Classical sheaf cohomology `Sheaf.functorH J` packaged as a cohomological `δ`-functor on
`Sheaf J AddCommGrpCat`. -/
def sheafCohomologyDeltaFunctor :
    DeltaFunctor (Sheaf J AddCommGrpCat.{v}) AddCommGrpCat.{v} where
  obj := Sheaf.functorH J
  additive _ := inferInstance
  δ n _ hS := AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl)
  δ_naturality n _ _ h₁ h₂ φ := by
    ext x
    exact Sheaf.H.δ_naturality n (n + 1) rfl h₁ h₂ φ x
  mono_zero {S} hS := by
    have : Mono S.f := hS.mono_f
    rw [AddCommGrpCat.mono_iff_injective]
    intro x y hxy
    apply Abelian.Ext.addEquiv₀.injective
    apply (cancel_mono S.f).1
    have hx := Sheaf.H.addEquiv₀_map S.f x
    have hy := Sheaf.H.addEquiv₀_map S.f y
    change Sheaf.H.map S.f 0 x = Sheaf.H.map S.f 0 y at hxy
    rw [← hx, ← hy, hxy]
  g_comp_δ n _ hS :=
    (Sheaf.H.longSequence_exact hS n (n + 1) rfl).zero 1
  δ_comp_f n _ hS :=
    (Sheaf.H.longSequence_exact hS n (n + 1) rfl).zero 2
  exact_f_g n _ hS :=
    Sheaf.H.longSequence_exact₂' hS n
  exact_g_δ n _ hS :=
    Sheaf.H.longSequence_exact₃' hS n (n + 1) rfl
  exact_δ_f n _ hS :=
    Sheaf.H.longSequence_exact₁' hS n (n + 1) rfl

/-- Classical sheaf cohomology vanishes on injective abelian sheaves in all positive degrees. -/
theorem sheafCohomologyDeltaFunctor_vanishesOnInjectives :
    (sheafCohomologyDeltaFunctor J).VanishesOnInjectives := by
  intro n I _
  dsimp [sheafCohomologyDeltaFunctor, Sheaf.functorH]
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Classical sheaf cohomology is a universal cohomological `δ`-functor on
`Sheaf J AddCommGrpCat`. -/
theorem sheafCohomologyDeltaFunctor_isUniversal :
    (sheafCohomologyDeltaFunctor J).IsUniversal :=
  DeltaFunctor.isUniversal_of_vanishesOnInjectives
    (sheafCohomologyDeltaFunctor_vanishesOnInjectives J)

/-- Canonical natural isomorphism `H⁰(C; -) ≅ Γ(C; -)` between degree-`0` sheaf cohomology and
evaluation at a terminal object `T` of `C`. -/
def sheafCohomologyZeroIsoGlobalSections {T : C} (hT : IsTerminal T) :
    (sheafCohomologyDeltaFunctor J).obj 0 ≅ globalSectionsFunctor J hT :=
  NatIso.ofComponents
    (fun F ↦ (Sheaf.H.equiv₀ F hT).toAddCommGrpIso)
    (fun {F G} f ↦ by
      ext x
      exact (Sheaf.H.equiv₀_naturality hT f x).symm)

/-- Classical sheaf cohomology `Sheaf.functorH J n` is naturally isomorphic to the `n`-th right
derived functor `(globalSectionsFunctor J hT).rightDerived n` of global sections. -/
def sheafCohomologyIsoRightDerived {T : C} (hT : IsTerminal T) (n : ℕ) :
    letI := globalSectionsFunctor_additive J hT
    Sheaf.functorH J n ≅ (globalSectionsFunctor J hT).rightDerived n := by
  letI := globalSectionsFunctor_additive J hT
  exact (sheafCohomologyDeltaFunctor J).isoRightDerivedOfIsoZero
    (sheafCohomologyDeltaFunctor_vanishesOnInjectives J)
    (globalSectionsFunctor J hT)
    (sheafCohomologyZeroIsoGlobalSections J hT) n

/-- **HTT Remark 7.2.2.17 (3) for abelian sheaves.** For any abelian sheaf `A` on `(C, J)` and any
truncated injective resolution `0 ⟶ A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J' ⟶ 0`, `H^{n+1}(A)` is canonically
isomorphic to `cokernel (Γ(Iⁿ) ⟶ Γ(J'))`. -/
def sheafCohomologyIsoCokernelOfTruncatedResolution {T : C} (hT : IsTerminal T)
    {A : Sheaf J AddCommGrpCat.{v}} {n : ℕ} (R : TruncatedInjectiveResolution A n) :
    AddCommGrpCat.of (Sheaf.H A (n + 1)) ≅
      cokernel ((globalSectionsFunctor J hT).map R.lastMap) :=
  (sheafCohomologyDeltaFunctor J).isoCokernelOfTruncatedResolution
    (sheafCohomologyDeltaFunctor_vanishesOnInjectives J) R ≪≫
    cokernel.mapIso _ _
      ((sheafCohomologyZeroIsoGlobalSections J hT).app R.lastInjective)
      ((sheafCohomologyZeroIsoGlobalSections J hT).app R.tailObj)
      ((sheafCohomologyZeroIsoGlobalSections J hT).hom.naturality R.lastMap)

/-- **HTT Remark 7.2.2.17 (algebraic comparison theorem).** Let `H_topos` be any cohomological
`δ`-functor on `Sheaf J AddCommGrpCat` (for instance `A ↦ π₀ Map_𝒳(1_𝒳, K(A, n))` once the
`∞`-topos fiber sequences and injective vanishing are supplied) that vanishes on injective sheaves
in positive degrees and is equipped with a degree-`0` isomorphism `e₀ : H_topos⁰ ≅ Γ(C; -)`.
Then `H_topos` is uniquely isomorphic as a `δ`-functor to classical sheaf cohomology
`sheafCohomologyDeltaFunctor J` compatibly with `e₀`. -/
def toposSheafCohomologyComparisonIso {T : C} (hT : IsTerminal T)
    (H_topos : DeltaFunctor (Sheaf J AddCommGrpCat.{v}) AddCommGrpCat.{v})
    (hVanish : H_topos.VanishesOnInjectives)
    (e₀ : H_topos.obj 0 ≅ globalSectionsFunctor J hT) :
    DeltaFunctorIso H_topos (sheafCohomologyDeltaFunctor J) :=
  DeltaFunctor.uniqueIso_of_isUniversal
    (DeltaFunctor.isUniversal_of_vanishesOnInjectives hVanish)
    (sheafCohomologyDeltaFunctor_isUniversal J)
    (e₀ ≪≫ (sheafCohomologyZeroIsoGlobalSections J hT).symm)

/-- Uniqueness of the comparison morphism in `toposSheafCohomologyComparisonIso`. -/
theorem eq_toposSheafCohomologyComparisonIso_hom {T : C} (hT : IsTerminal T)
    (H_topos : DeltaFunctor (Sheaf J AddCommGrpCat.{v}) AddCommGrpCat.{v})
    (hVanish : H_topos.VanishesOnInjectives)
    (e₀ : H_topos.obj 0 ≅ globalSectionsFunctor J hT)
    (α : DeltaFunctorHom H_topos (sheafCohomologyDeltaFunctor J))
    (hα : α.app 0 ≫ (sheafCohomologyZeroIsoGlobalSections J hT).hom = e₀.hom) :
    α = (toposSheafCohomologyComparisonIso J hT H_topos hVanish e₀).hom := by
  apply DeltaFunctor.eq_uniqueIso_of_isUniversal_hom
  rw [← cancel_mono (sheafCohomologyZeroIsoGlobalSections J hT).hom]
  simpa using hα

/-- Under the hypotheses of `toposSheafCohomologyComparisonIso`, `H_topos.obj n` is naturally
isomorphic to the `n`-th right derived functor `(globalSectionsFunctor J hT).rightDerived n`. -/
def toposSheafCohomologyIsoRightDerived {T : C} (hT : IsTerminal T)
    (H_topos : DeltaFunctor (Sheaf J AddCommGrpCat.{v}) AddCommGrpCat.{v})
    (hVanish : H_topos.VanishesOnInjectives)
    (e₀ : H_topos.obj 0 ≅ globalSectionsFunctor J hT) (n : ℕ) :
    letI := globalSectionsFunctor_additive J hT
    H_topos.obj n ≅ (globalSectionsFunctor J hT).rightDerived n := by
  letI := globalSectionsFunctor_additive J hT
  exact H_topos.isoRightDerivedOfIsoZero hVanish (globalSectionsFunctor J hT) e₀ n

/-- Under the hypotheses of `toposSheafCohomologyComparisonIso`, for every truncated injective
resolution `0 ⟶ A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J' ⟶ 0`, `H_topos^{n+1}(A)` is canonically isomorphic to
`cokernel (Γ(Iⁿ) ⟶ Γ(J'))`. -/
def toposSheafCohomologyIsoCokernelOfTruncatedResolution {T : C} (hT : IsTerminal T)
    (H_topos : DeltaFunctor (Sheaf J AddCommGrpCat.{v}) AddCommGrpCat.{v})
    (hVanish : H_topos.VanishesOnInjectives)
    (e₀ : H_topos.obj 0 ≅ globalSectionsFunctor J hT)
    {A : Sheaf J AddCommGrpCat.{v}} {n : ℕ} (R : TruncatedInjectiveResolution A n) :
    (H_topos.obj (n + 1)).obj A ≅ cokernel ((globalSectionsFunctor J hT).map R.lastMap) :=
  H_topos.isoCokernelOfTruncatedResolution hVanish R ≪≫
    cokernel.mapIso _ _ (e₀.app R.lastInjective) (e₀.app R.tailObj)
      (e₀.hom.naturality R.lastMap)

end SheafSiteComparison

/-! ### Section 6: Concrete site instantiations (`PUnit` and the two-object poset `Fin 2`) -/

section ConcreteSites

/-- The unique object `PUnit.unit` is terminal in the point site `PUnit.{1}`. -/
def pointSiteTerminal : IsTerminal (PUnit.unit : PUnit.{1}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ 𝟙 _) (fun _ _ ↦ Subsingleton.elim _ _)

/-- Equivalence `Sheaf (⊥ : GrothendieckTopology PUnit.{1}) AddCommGrpCat.{0} ≌ AddCommGrpCat.{0}`
identifying abelian sheaves on the point site with abelian groups. -/
def pointSiteSheafEquiv :
    Sheaf (⊥ : GrothendieckTopology PUnit.{1}) AddCommGrpCat.{0} ≌ AddCommGrpCat.{0} :=
  (sheafBotEquivalence AddCommGrpCat.{0}).trans
    { functor := (evaluation PUnit.{1}ᵒᵖ AddCommGrpCat.{0}).obj (op PUnit.unit)
      inverse := Functor.const PUnit.{1}ᵒᵖ
      unitIso := NatIso.ofComponents
        (fun F ↦ NatIso.ofComponents
          (fun X ↦ F.mapIso (eqToIso (by cases X with | op u => cases u; rfl)))
          (fun {X Y} f ↦ by
            cases X with | op u =>
            cases Y with | op v =>
            cases u; cases v
            have hf : f = 𝟙 (op PUnit.unit) := Subsingleton.elim _ _
            subst hf
            simp))
        (fun f ↦ by ext X; cases X with | op u => cases u; simp)
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp) }

/-- On the point site `PUnit.{1}`, `H⁰` of any abelian sheaf `F` is isomorphic to its underlying
abelian group `F.obj.obj (op PUnit.unit)`. -/
def pointSiteHZeroIso (F : Sheaf (⊥ : GrothendieckTopology PUnit.{1}) AddCommGrpCat.{0}) :
    AddCommGrpCat.of (Sheaf.H F 0) ≅ F.obj.obj (op PUnit.unit) :=
  (sheafCohomologyZeroIsoGlobalSections (⊥ : GrothendieckTopology PUnit.{1})
    pointSiteTerminal).app F

/-- On the point site `PUnit.{1}`, every positive sheaf cohomology group `H^{n+1}(I)` vanishes on
injective sheaves. -/
theorem pointSite_vanishesOnInjectives (n : ℕ)
    (I : Sheaf (⊥ : GrothendieckTopology PUnit.{1}) AddCommGrpCat.{0}) [Injective I] :
    IsZero (AddCommGrpCat.of (Sheaf.H I (n + 1))) :=
  sheafCohomologyDeltaFunctor_vanishesOnInjectives (⊥ : GrothendieckTopology PUnit.{1}) n I

/-- The top element `1 : Fin 2` is terminal in the finite two-object poset category `Fin 2`. -/
def twoPosetTerminal : IsTerminal (1 : Fin 2) :=
  IsTerminal.ofUniqueHom (fun x ↦ homOfLE (Fin.le_last x)) (fun _ _ ↦ Subsingleton.elim _ _)

/-- On the finite two-object poset site `(Fin 2, ⊥)`, degree-`0` sheaf cohomology is canonically
isomorphic to global sections `F(1)`. -/
def twoPosetHZeroIso (F : Sheaf (⊥ : GrothendieckTopology (Fin 2)) AddCommGrpCat.{0}) :
    AddCommGrpCat.of (Sheaf.H F 0) ≅ F.obj.obj (op (1 : Fin 2)) :=
  (sheafCohomologyZeroIsoGlobalSections (⊥ : GrothendieckTopology (Fin 2))
    twoPosetTerminal).app F

/-- On the finite two-object poset site `(Fin 2, ⊥)`, higher sheaf cohomology `H^{n+1}(I)`
vanishes on every injective sheaf `I`. -/
theorem twoPoset_vanishesOnInjectives (n : ℕ)
    (I : Sheaf (⊥ : GrothendieckTopology (Fin 2)) AddCommGrpCat.{0}) [Injective I] :
    IsZero (AddCommGrpCat.of (Sheaf.H I (n + 1))) :=
  sheafCohomologyDeltaFunctor_vanishesOnInjectives (⊥ : GrothendieckTopology (Fin 2)) n I

/-- On the finite two-object poset site `(Fin 2, ⊥)`, classical sheaf cohomology `Sheaf.functorH ⊥`
agrees naturally with the right derived functors of global sections `F ↦ F(1)`. -/
def twoPosetSheafCohomologyIsoRightDerived (n : ℕ) :
    letI := globalSectionsFunctor_additive (⊥ : GrothendieckTopology (Fin 2)) twoPosetTerminal
    Sheaf.functorH (⊥ : GrothendieckTopology (Fin 2)) n ≅
      (globalSectionsFunctor (⊥ : GrothendieckTopology (Fin 2)) twoPosetTerminal).rightDerived n :=
  sheafCohomologyIsoRightDerived (⊥ : GrothendieckTopology (Fin 2)) twoPosetTerminal n

end ConcreteSites

end

end HigherToposTheory.SheafCohomologyInjectiveComparison
