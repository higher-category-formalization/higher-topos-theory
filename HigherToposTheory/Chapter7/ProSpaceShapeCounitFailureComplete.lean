module

public import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailure
public import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Topology.Category.Profinite.Extend
public import Mathlib.Topology.Sets.Opens

import Mathlib.Basic.Countable.Defs
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Category.TopCat.Limits.Konig
import all HigherToposTheory.Chapter7.ProSpaceShapeCounitFailure

/-!
# Nondegenerate, noncompact, and pro-finite boundaries for Pro-space shape counits (HTT Warning 7.1.6.16)

Continuation of `HigherToposTheory.Chapter7.ProSpaceShapeCounitFailure` toward
[HTT Warning 7.1.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
(April 9, 2017, printed p. 716; Hub `#3913` and `#4150`).

## Scope and main results

1. **Canonical `ToposShape.proSpaces` (`7.1.6.1`) bridge**: lifts `tailGermSpaces` and
   `tailShapeCounit` into the mounted `HigherToposTheory.ToposShape.proSpaces` ∞-category
   (`isProSpace_tailGermSpaces_toposShape`, `tailGermProVertex`, `tailShapeCounitProEdge`,
   `not_isIso_tailShapeCounitProEdge`), and constructs `DiscreteTower.toSpaces τ` in
   `ToposShape.proSpaces` for any countable discrete inverse tower `τ`
   (`DiscreteTower.isProSpace_toSpaces`, `DiscreteTower.proVertex`).
2. **Nondegenerate pointed-tail counit failure** (`D_n = ULift (Option {k // n ≤ k})`):
   - The categorical inverse limit `limit pointedTailTower.towerFunctor` is a single point (NOT
     empty), so the source ∞-topos is nondegenerate `𝒮` with shape `id_𝒮`.
   - On `Type u`, the canonical stage comparison `pointedTailRealization T` is surjective for
     every `T` yet fails injectivity at `ULift Bool` (with a transient spike at index `0` dying
     at stage `1`).
   - On `spaces.{u}`, `pointedTailSpaces` is a genuine `ToposShape.IsProSpace`, and the canonical
     evaluation-at-`none` counit edge `pointedTailShapeCounitProEdge` in `ToposShape.proSpaces`
     from `Sh(𝒮) = id_𝒮` to `pointedTailProVertex` is surjective on `π₀` at every space `K`
     yet fails to be an isomorphism (`not_isIso_pointedTailShapeCounitProEdge`).
3. **Exact noncompact boundary for surjective countable discrete towers & Baire counterexample**:
   - For any countable inverse tower `τ` with surjective bonding maps, the topological inverse
     limit `SurjectiveTower.LimitSpace τ` has surjective continuous projections `proj τ n` and
     clopen basis cylinders `cylinder τ n d`.
   - Without compactness, any compatible family of disjoint stage partitions in an arbitrary frame
     `L` extends uniquely to a `FrameHom (Opens (LimitSpace τ)) L`
     (`CompatibleFramePartitions.existsUnique_frameHom`), and every open cover of an open
     `W ⊆ LimitSpace τ` admits a pairwise disjoint open cylinder refinement
     (`exists_disjoint_cylinder_refinement`).
   - The canonical stage-to-continuous comparison `stageComparison τ T` is always injective and is
     bijective for all discrete `T` iff every continuous map to a discrete space factors through
     a single stage (`forall_stageComparison_bijective_iff`).
   - For the Baire tower `baireTower` (`D_n = Fin n → ULift ℕ`), every bond and projection is
     surjective, `stageComparison` is injective for every `T`, and surjectivity fails at
     `ULift Bool` via `baireDiagonal` (`s(x) = decide (x (x 0 + 1) = 0)`). The corresponding
     `baireProSpace` is a `ToposShape.IsProSpace` whose `π₀`-comparison at `ULift Bool` is
     injective yet not surjective.
4. **Unconditional positive pro-finite-set boundary (no `Epi` projection assumption)**:
   - For any small nonempty cofiltered diagram `F : I ⥤ FintypeCat` with limiting cone `c` in
     `Profinite`, topological Kőnig's lemma gives a stable-image transition
     `exists_map_range_eq_proj_range`, yielding unconditional `Functor.Initial (Profinite.Extend.functor c)`
     and `Functor.Final (Profinite.Extend.functorOp c)` (removing Mathlib's `[∀ i, Epi (c.π.app i)]`
     assumption) and bijectivity of `profiniteStageComparison c T` for every discrete `T`
     (including empty `T`).
   - Verified on the non-surjective `finiteDeadStageFintype` moving fixture (`Option Bool` with
     idempotent `deadStageCollapse`, where every strict bond and projection fails surjectivity).

## Scope honesty

`docs/ledger.csv` row `7.1.6.16` remains `planned`: constructing the general local-systems
∞-topos `𝒮_{/X̂}` (Theorem `6.3.3.1`) and general adjunction counit `Sh(𝒮_{/X̂}) ⟶ X̂`
(Remark `7.1.6.15`) for arbitrary Pro-spaces `X̂` remain open upstream on `main`.

## Attribution

- Formalizes and lifts into `ToposShape.proSpaces` the routes and stock fixtures contributed by
  Keima Akasaka (`@Yonoha`) on Hub `#3913`:
  - Pointed-tail nondegenerate control:
    `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3913#issuecomment-8020218682`
    and
    `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3913#issuecomment-8026571637`.
  - Positive pro-finite comparison and unconditional `Epi`-removal (plus `FiniteDeadStage` fixture):
    `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3913#issuecomment-8028709513`
    and
    `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3913#issuecomment-8045143144`.
  - Surjective countable discrete towers, well-founded tree frame universal property, disjoint
    cylinder refinement, and Baire-space counterexample:
    `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3913#issuecomment-8030295327`.
- `profinite_extend_functor_initial_unconditional` and
  `profinite_extend_functorOp_final_unconditional` adapt the outer equivalence/initiality wrapper of
  `Profinite.Extend.functor_initial` and `Profinite.Extend.functorOp_final` by Dagur Asgeirsson from
  pinned Mathlib
  `https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/Profinite/Extend.lean`
  (Apache-2.0; license text at `LICENSES/Mathlib-Apache-2.0.txt`), replacing the
  `[∀ i, Epi (c.π.app i)]` step with `exists_map_range_eq_proj_range`.
-/

public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory EnrichedCategory
  EnrichedOrdinaryCategory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.ProSpaceShapeCounitFailure
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod Cardinal Topology

universe u v w

namespace HigherToposTheory

namespace ProSpaceShapeCounitFailureComplete

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev UL := SSet.uliftFunctor.{u + 1, u}

/-! ### Section 1: Bridge to mounted `ToposShape.proSpaces` (`7.1.6.1`) -/

/-- `tailGermSpaces` is a genuine Pro-space in the canonical `ToposShape.IsProSpace` predicate
of HTT Definition 7.1.6.1. -/
theorem isProSpace_tailGermSpaces_toposShape : ToposShape.IsProSpace tailGermSpaces.{u} :=
  ⟨isLeftExact_tailGermSpaces, Order.succ Cardinal.aleph0.{u},
    isKappaContinuousOfSize_tailGermSpaces⟩

/-- `tailGermSpaces` as an object of the canonical `ToposShape.proSpaces` ∞-category. -/
@[expose] def tailGermProVertex : ToposShape.proSpaces.{u} _⦋0⦌ :=
  ToposShape.proVertex tailGermSpaces.{u} isProSpace_tailGermSpaces_toposShape

/-- The shape of the trivial ∞-topos `Δ[0]` satisfies `ToposShape.IsProSpace`. -/
theorem isProSpace_trivialToposShape_toposShape :
    ToposShape.IsProSpace (shapeFunctor trivialToposTerminalMorphism.{u}) :=
  ⟨isProSpace_shapeFunctor_trivialTopos.1, isProSpace_shapeFunctor_trivialTopos.2⟩

/-- The trivial-topos shape `Sh(Δ[0])` as an object of `ToposShape.proSpaces`. -/
@[expose] def trivialToposShapeProVertex : ToposShape.proSpaces.{u} _⦋0⦌ :=
  ToposShape.proVertex (shapeFunctor trivialToposTerminalMorphism.{u})
    isProSpace_trivialToposShape_toposShape

/-- The counit morphism `Sh(Δ[0]) ⟶ X̂_tail` realized as an actual edge in
`ToposShape.proSpaces`. -/
@[expose] def tailShapeCounitProEdge :
    Edge (X := ToposShape.proSpaces.{u})
      trivialToposShapeProVertex.{u} tailGermProVertex.{u} :=
  opEdge (ToposShape.proSpaceEdge isProSpace_tailGermSpaces_toposShape
    isProSpace_trivialToposShape_toposShape tailShapeCounit.{u})

/-- `tailShapeCounitProEdge` is NOT an isomorphism in `h(ToposShape.proSpaces)`. -/
theorem not_isIso_tailShapeCounitProEdge : ¬ IsIso (homMk tailShapeCounitProEdge.{u}) := by
  intro hIso
  have hEq : ToposShape.proHomEquiv isProSpace_tailGermSpaces_toposShape
      isProSpace_trivialToposShape_toposShape (homMk tailShapeCounit.{u}) =
      homMk tailShapeCounitProEdge.{u} :=
    ToposShape.proHomEquiv_homMk isProSpace_tailGermSpaces_toposShape
      isProSpace_trivialToposShape_toposShape tailShapeCounit.{u}
  have hIsoFun : IsIso (homMk tailShapeCounit.{u}) := by
    have hIso' : IsIso (ToposShape.proHomEquiv isProSpace_tailGermSpaces_toposShape
        isProSpace_trivialToposShape_toposShape (homMk tailShapeCounit.{u})) := hEq ▸ hIso
    obtain ⟨inv, hL, hR⟩ := hIso'
    let inv0 := (ToposShape.proHomEquiv isProSpace_trivialToposShape_toposShape
      isProSpace_tailGermSpaces_toposShape).symm inv
    have hinv : ToposShape.proHomEquiv isProSpace_trivialToposShape_toposShape
        isProSpace_tailGermSpaces_toposShape inv0 = inv :=
      Equiv.apply_symm_apply _ inv
    refine ⟨⟨inv0, ?_, ?_⟩⟩
    · apply (ToposShape.proHomEquiv isProSpace_tailGermSpaces_toposShape
        isProSpace_tailGermSpaces_toposShape).injective
      rw [ToposShape.proHomEquiv_comp isProSpace_tailGermSpaces_toposShape
          isProSpace_trivialToposShape_toposShape isProSpace_tailGermSpaces_toposShape,
        ToposShape.proHomEquiv_id, hinv]
      exact hR
    · apply (ToposShape.proHomEquiv isProSpace_trivialToposShape_toposShape
        isProSpace_trivialToposShape_toposShape).injective
      rw [ToposShape.proHomEquiv_comp isProSpace_trivialToposShape_toposShape
          isProSpace_tailGermSpaces_toposShape isProSpace_trivialToposShape_toposShape,
        ToposShape.proHomEquiv_id, hinv]
      exact hL
  exact not_isEquivalence_tailShapeCounit hIsoFun

/-! ### Section 2: General countable discrete inverse towers and their Pro-spaces -/

/-- An `ℕ`-indexed inverse tower of types `D_0 ← D_1 ← D_2 ← ⋯` in `Type u`. -/
structure DiscreteTower : Type (u + 1) where
  /-- Stage `n` of the inverse tower. -/
  obj : ℕ → Type u
  /-- Bonding map `D_{n + 1} → D_n`. -/
  bond : ∀ n : ℕ, obj (n + 1) → obj n

namespace DiscreteTower

/-- Step-by-step iterated bonding map `D_{n + d} → D_n`. -/
@[expose] def iterBondSteps (τ : DiscreteTower.{u}) (n : ℕ) (d : ℕ) : τ.obj (n + d) → τ.obj n :=
  Nat.rec (motive := fun d ↦ τ.obj (n + d) → τ.obj n) id (fun d ih x ↦ ih (τ.bond (n + d) x)) d

/-- Iterated bonding map `D_m → D_n` for `n ≤ m`. -/
@[expose] def iterBond (τ : DiscreteTower.{u}) {n m : ℕ} (h : n ≤ m) (x : τ.obj m) : τ.obj n :=
  τ.iterBondSteps n (m - n) ((Nat.add_sub_of_le h).symm ▸ x)

private theorem cast_bond (τ : DiscreteTower.{u}) {a b : ℕ} (hab : a = b) (x : τ.obj (a + 1)) :
    τ.bond b ((congrArg (· + 1) hab) ▸ x) = hab ▸ (τ.bond a x) := by
  subst hab; rfl

theorem iterBond_refl (τ : DiscreteTower.{u}) (n : ℕ) (x : τ.obj n) :
    τ.iterBond (le_refl n) x = x := by
  dsimp [iterBond]
  have h1 : ∀ (d : ℕ) (hd : d = 0) (hm : n + d = n) (y : τ.obj n),
      τ.iterBondSteps n d (hm.symm ▸ y) = y := by
    rintro _ rfl hm y; rfl
  exact h1 (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (le_refl n)) x

theorem iterBond_succ_right (τ : DiscreteTower.{u}) {n m : ℕ} (h : n ≤ m) (x : τ.obj (m + 1)) :
    τ.iterBond (Nat.le_succ_of_le h) x = τ.iterBond h (τ.bond m x) := by
  dsimp [iterBond]
  have heq : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂ + 1) (h1 : n + d₁ = m + 1) (h2 : n + d₂ = m)
      (y : τ.obj (m + 1)),
      τ.iterBondSteps n d₁ (h1.symm ▸ y) = τ.iterBondSteps n d₂ (h2.symm ▸ τ.bond m y) := by
    rintro _ d₂ rfl h1 h2 y
    dsimp [iterBondSteps]
    have hstep : (h1.symm ▸ y : τ.obj (n + d₂ + 1)) = (congrArg (· + 1) h2.symm) ▸ y := rfl
    rw [hstep, τ.cast_bond h2.symm y]
  exact heq (m + 1 - n) (m - n) (by omega) (Nat.add_sub_of_le (Nat.le_succ_of_le h))
    (Nat.add_sub_of_le h) x

theorem iterBond_step (τ : DiscreteTower.{u}) (n : ℕ) (x : τ.obj (n + 1)) :
    τ.iterBond (Nat.le_succ n) x = τ.bond n x := by
  rw [τ.iterBond_succ_right (le_refl n) x, τ.iterBond_refl]

theorem iterBond_comp (τ : DiscreteTower.{u}) {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k)
    (x : τ.obj k) :
    τ.iterBond (le_trans h₁ h₂) x = τ.iterBond h₁ (τ.iterBond h₂ x) := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h₂
    obtain rfl : n = 0 := Nat.le_zero.mp h₁
    rw [τ.iterBond_refl, τ.iterBond_refl]
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      rw [τ.iterBond_refl]
    · have h₂' : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hmk)
      rw [τ.iterBond_succ_right (le_trans h₁ h₂') x, τ.iterBond_succ_right h₂' x,
        ih h₂' (τ.bond k x)]

/-- The inverse diagram `ℕᵒᵖ ⥤ Type u` associated to `τ`. -/
@[expose] def towerFunctor (τ : DiscreteTower.{u}) : ℕᵒᵖ ⥤ Type u where
  obj n := τ.obj n.unop
  map {m n} f := ↾τ.iterBond (leOfHom f.unop)
  map_id n := by ext x; exact τ.iterBond_refl n.unop x
  map_comp {l m n} f g := by ext x; exact τ.iterBond_comp (leOfHom g.unop) (leOfHom f.unop) x

/-- The covariant stage-power diagram `n ↦ (τ.obj n → T)` in `ℕ ⥤ Type u`. -/
@[expose] def powersFunctor (τ : DiscreteTower.{u}) (T : Type u) : ℕ ⥤ Type u where
  obj n := τ.obj n → T
  map {n m} f := ↾fun g x ↦ g (τ.iterBond (leOfHom f) x)
  map_id n := by ext g x; exact congrArg g (τ.iterBond_refl n x)
  map_comp {n m k} f g := by
    ext h x
    exact congrArg h (τ.iterBond_comp (leOfHom f) (leOfHom g) x)

/-- Eventual equivalence on `Σ n : ℕ, τ.obj n → T`. -/
@[expose] def germSetoid (τ : DiscreteTower.{u}) (T : Type u) :
    Setoid (Σ n : ℕ, τ.obj n → T) where
  r a b := ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k),
    ∀ x : τ.obj k, a.2 (τ.iterBond ha x) = b.2 (τ.iterBond hb x)
  iseqv :=
    ⟨fun a ↦ ⟨a.1, le_refl _, le_refl _, fun _ ↦ rfl⟩,
     fun ⟨k, ha, hb, h⟩ ↦ ⟨k, hb, ha, fun x ↦ (h x).symm⟩,
     fun {a b c} ⟨k₁, ha₁, hb₁, h₁⟩ ⟨k₂, hb₂, hc₂, h₂⟩ ↦ by
      refine ⟨max k₁ k₂, le_trans ha₁ (le_max_left _ _), le_trans hc₂ (le_max_right _ _), fun x ↦ ?_⟩
      have he₁ := h₁ (τ.iterBond (le_max_left k₁ k₂) x)
      have he₂ := h₂ (τ.iterBond (le_max_right k₁ k₂) x)
      rw [← τ.iterBond_comp ha₁ (le_max_left k₁ k₂) x,
        ← τ.iterBond_comp hb₁ (le_max_left k₁ k₂) x] at he₁
      rw [← τ.iterBond_comp hb₂ (le_max_right k₁ k₂) x,
        ← τ.iterBond_comp hc₂ (le_max_right k₁ k₂) x] at he₂
      exact he₁.trans he₂⟩

/-- Explicit germ quotient `colim_n (τ.obj n → T)`. -/
abbrev GermQuot (τ : DiscreteTower.{u}) (T : Type u) : Type u :=
  Quotient (τ.germSetoid T)

/-- Functorial postcomposition on `GermQuot`. -/
@[expose] def germQuotMap (τ : DiscreteTower.{u}) {T₁ T₂ : Type u} (φ : T₁ → T₂) :
    τ.GermQuot T₁ → τ.GermQuot T₂ :=
  Quotient.lift (fun a ↦ Quotient.mk (τ.germSetoid T₂) ⟨a.1, φ ∘ a.2⟩) fun _ _ ⟨k, ha, hb, h⟩ ↦
    Quotient.sound ⟨k, ha, hb, fun x ↦ congrArg φ (h x)⟩

private def germQuotCocone (τ : DiscreteTower.{u}) (T : Type u) : Cocone (τ.powersFunctor T) where
  pt := τ.GermQuot T
  ι :=
    { app n := ↾fun f ↦ Quotient.mk (τ.germSetoid T) ⟨n, f⟩
      naturality {n m} h := by
        ext f
        exact (Quotient.sound (s := τ.germSetoid T)
          ⟨m, leOfHom h, le_refl m, fun x ↦ by
            change f (τ.iterBond (leOfHom h) x) = f (τ.iterBond (leOfHom h) (τ.iterBond (le_refl m) x))
            rw [τ.iterBond_refl]⟩).symm }

set_option backward.isDefEq.respectTransparency false in
/-- Canonical equivalence between the categorical `colimit (τ.powersFunctor T)` and `τ.GermQuot T`. -/
def colimitPowersEquivGerm (τ : DiscreteTower.{u}) (T : Type u) :
    colimit (τ.powersFunctor T) ≃ τ.GermQuot T := by
  let toQuot : colimit (τ.powersFunctor T) ⟶ τ.GermQuot T :=
    colimit.desc (τ.powersFunctor T) (τ.germQuotCocone T)
  let fromQuot : τ.GermQuot T → colimit (τ.powersFunctor T) :=
    Quotient.lift (fun a ↦ colimit.ι (τ.powersFunctor T) a.1 a.2) fun a b ⟨k, ha, hb, h⟩ ↦ by
      refine (Types.FilteredColimit.colimit_eq_iff (τ.powersFunctor T)).2
        ⟨k, homOfLE ha, homOfLE hb, ?_⟩
      funext x
      exact h x
  refine ⟨toQuot, fromQuot, ?_, ?_⟩
  · intro x
    obtain ⟨n, f, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) x
    have h1 : toQuot (colimit.ι (τ.powersFunctor T) n f) = Quotient.mk (τ.germSetoid T) ⟨n, f⟩ :=
      colimit.ι_desc_apply (τ.germQuotCocone T) n f
    change fromQuot (toQuot (colimit.ι (τ.powersFunctor T) n f)) = _
    rw [h1]
    rfl
  · refine Quotient.ind fun ⟨n, f⟩ ↦ ?_
    change toQuot (colimit.ι (τ.powersFunctor T) n f) = Quotient.mk (τ.germSetoid T) ⟨n, f⟩
    exact colimit.ι_desc_apply (τ.germQuotCocone T) n f

set_option backward.isDefEq.respectTransparency false in
theorem colimitPowersEquivGerm_ι (τ : DiscreteTower.{u}) (T : Type u) (n : ℕ)
    (f : (τ.powersFunctor T).obj n) :
    τ.colimitPowersEquivGerm T (colimit.ι (τ.powersFunctor T) n f) =
      Quotient.mk (τ.germSetoid T) ⟨n, f⟩ :=
  colimit.ι_desc_apply (τ.germQuotCocone T) n f

/-! #### Associated `SSet` and `spaces.{u}` Pro-space functor for any countable tower -/

/-- The simplicial set `colim_n Y^{τ.obj n}` for `Y : SSet.{u}`. -/
@[expose] def germSSet (τ : DiscreteTower.{u}) (Y : SSet.{u}) : SSet.{u} where
  obj d := τ.GermQuot (Y.obj d)
  map θ := ↾τ.germQuotMap (Y.map θ)
  map_id d := by
    apply ConcreteCategory.hom_ext
    refine Quotient.ind fun a ↦ ?_
    exact Quotient.sound (s := τ.germSetoid (Y.obj d))
      ⟨a.1, le_refl _, le_refl _, fun x ↦ ConcreteCategory.congr_hom (Y.map_id d) (a.2 _)⟩
  map_comp {d e c} θ₁ θ₂ := by
    apply ConcreteCategory.hom_ext
    refine Quotient.ind fun a ↦ ?_
    exact Quotient.sound (s := τ.germSetoid (Y.obj c))
      ⟨a.1, le_refl _, le_refl _, fun x ↦ ConcreteCategory.congr_hom (Y.map_comp θ₁ θ₂) (a.2 _)⟩

/-- Stage inclusion `powerSSet (τ.obj n) Y ⟶ τ.germSSet Y`. -/
@[expose] def germIn (τ : DiscreteTower.{u}) (n : ℕ) (Y : SSet.{u}) :
    powerSSet (τ.obj n) Y ⟶ τ.germSSet Y where
  app d := ↾fun f ↦ Quotient.mk (τ.germSetoid (Y.obj d)) ⟨n, f⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦
    Quotient.sound (s := τ.germSetoid _) ⟨n, le_refl n, le_refl n, fun _ ↦ rfl⟩

private theorem powerReindex_comp_germIn (τ : DiscreteTower.{u}) {m n : ℕ} (h : m ≤ n)
    (Y : SSet.{u}) :
    powerReindex (τ.iterBond h) Y ≫ τ.germIn n Y = τ.germIn m Y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  exact Quotient.sound (s := τ.germSetoid _)
    ⟨n, le_refl n, h, fun x ↦ by rw [τ.iterBond_refl]; rfl⟩

private def powerDiagram (τ : DiscreteTower.{u}) (Y : SSet.{u}) : ULift.{u} ℕ ⥤ SSet.{u} where
  obj n := powerSSet (τ.obj n.down) Y
  map h := powerReindex (τ.iterBond h.down.down) Y
  map_id n := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f
    funext x; exact congrArg f (τ.iterBond_refl n.down x)
  map_comp {l m n} f g := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro h
    funext x; exact congrArg h (τ.iterBond_comp f.down.down g.down.down x)

private def germCocone (τ : DiscreteTower.{u}) (Y : SSet.{u}) : Cocone (τ.powerDiagram Y) where
  pt := τ.germSSet Y
  ι :=
    { app n := τ.germIn n.down Y
      naturality _ _ h := (τ.powerReindex_comp_germIn h.down.down Y).trans (Category.comp_id _).symm }

private def isColimit_germCocone (τ : DiscreteTower.{u}) (Y : SSet.{u}) :
    IsColimit (τ.germCocone Y) where
  desc s :=
    { app d := ↾Quotient.lift (fun a ↦ (s.ι.app ⟨a.1⟩).app d a.2) fun a b ⟨k, ha, hb, h⟩ ↦ by
        have hw₁ := ConcreteCategory.congr_hom
          (congr_app (s.w (homOfLE (show (⟨a.1⟩ : ULift.{u} ℕ) ≤ ⟨k⟩ from ha))) d) a.2
        have hw₂ := ConcreteCategory.congr_hom
          (congr_app (s.w (homOfLE (show (⟨b.1⟩ : ULift.{u} ℕ) ≤ ⟨k⟩ from hb))) d) b.2
        refine hw₁.symm.trans (Eq.trans ?_ hw₂)
        change (s.ι.app ⟨k⟩).app d (fun x ↦ a.2 (τ.iterBond ha x)) =
          (s.ι.app ⟨k⟩).app d (fun x ↦ b.2 (τ.iterBond hb x))
        congr 1; funext x; exact h x
      naturality {d e} θ := ConcreteCategory.hom_ext _ _ <| Quotient.ind fun a ↦
        ConcreteCategory.congr_hom ((s.ι.app ⟨a.1⟩).naturality θ) a.2 }
  fac s n := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro f; rfl
  uniq s m hm := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    refine Quotient.ind fun a ↦ ConcreteCategory.congr_hom (congr_app (hm ⟨a.1⟩) d) a.2

/-- `τ.germSSet Y` is a Kan complex whenever `Y` is a Kan complex. -/
theorem kanComplex_germSSet (τ : DiscreteTower.{u}) (Y : SSet.{u}) [Y.KanComplex] :
    (τ.germSSet Y).KanComplex := by
  have hKan : ∀ n : ULift.{u} ℕ, ((τ.powerDiagram Y).obj n).KanComplex :=
    fun n ↦ kanComplex_powerSSet (τ.obj n.down) Y
  have : (colimit (τ.powerDiagram Y)).KanComplex :=
    kanComplex_colimit_of_filtered (τ.powerDiagram Y) hKan
  let e : colimit (τ.powerDiagram Y) ≅ τ.germSSet Y :=
    colimit.isoColimitCocone ⟨τ.germCocone Y, τ.isColimit_germCocone Y⟩
  apply (kanComplex_iff_hornFilling (τ.germSSet Y)).2
  intro n i g
  obtain ⟨σ, hσ⟩ := (kanComplex_iff_hornFilling (colimit (τ.powerDiagram Y))).1 inferInstance
    n i (g ≫ e.inv)
  refine ⟨σ ≫ e.hom, ?_⟩
  rw [← Category.assoc, hσ, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- `τ.germSSet Y` as an object of `KanCat.{u}`. -/
abbrev germKan (τ : DiscreteTower.{u}) (Y : KanCat.{u}) : KanCat.{u} :=
  have : Y.obj.KanComplex := Y.property
  have : (τ.germSSet Y.obj).KanComplex := τ.kanComplex_germSSet Y.obj
  KanCat.of (τ.germSSet Y.obj)

set_option backward.isDefEq.respectTransparency false in
/-- Coordinatewise evaluation action of `(ihom X).obj Y` on `τ.germSSet X`. -/
@[expose] def germEvalMap (τ : DiscreteTower.{u}) (X Y : KanCat.{u}) :
    τ.germSSet X.obj ⊗ (ihom X.obj).obj Y.obj ⟶ τ.germSSet Y.obj where
  app d := ↾fun ⟨q, m⟩ ↦
    Quotient.lift
      (fun a : Σ n : ℕ, τ.obj n → X.obj.obj d ↦
        Quotient.mk (τ.germSetoid (Y.obj.obj d))
          ⟨a.1, fun k ↦ ((ihom.ev X.obj).app Y.obj).app d (a.2 k, m)⟩)
      (fun a b hab ↦ by
        obtain ⟨k, ha, hb, h⟩ := hab
        exact Quotient.sound (s := τ.germSetoid (Y.obj.obj d))
          ⟨k, ha, hb, fun x ↦ congrArg (fun u ↦ ((ihom.ev X.obj).app Y.obj).app d (u, m)) (h x)⟩) q
  naturality {d e} θ := ConcreteCategory.hom_ext _ _ fun ⟨q, m⟩ ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := τ.germSetoid (X.obj.obj d)) q
    refine Quotient.sound (s := τ.germSetoid _) ⟨a.1, le_refl _, le_refl _, fun x ↦ ?_⟩
    rw [τ.iterBond_refl]
    exact congrArg (fun φ : (X.obj ⊗ (ihom X.obj).obj Y.obj).obj d ⟶ Y.obj.obj e ↦ φ (a.2 x, m))
      (((ihom.ev X.obj).app Y.obj).naturality θ)

set_option backward.isDefEq.respectTransparency false in
/-- The enriched endofunctor `Y ↦ colim_n Y^{τ.obj n}` on `KanCat.{u}`. -/
@[expose] def germEnriched (τ : DiscreteTower.{u}) : EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u} where
  obj := τ.germKan
  map X Y := curry (A := (τ.germKan X).obj) (τ.germEvalMap X Y)
  map_id X := by
    apply uncurry_injective (A := (τ.germKan X).obj)
    rw [uncurry_natural_left, uncurry_curry, uncurry_kanEId]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨q, u⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := τ.germSetoid (X.obj.obj d)) q
    refine Quotient.sound (s := τ.germSetoid _) ⟨a.1, le_refl _, le_refl _, fun x ↦ ?_⟩
    rw [τ.iterBond_refl]
    exact congrArg (fun φ : (X.obj ⊗ 𝟙_ SSet.{u}).obj d ⟶ X.obj.obj d ↦ φ (a.2 x, u))
      (congr_app (uncurry_kanEId X) d)
  map_comp X Y Z := by
    apply uncurry_injective (A := (τ.germKan X).obj)
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_kanEComp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨q, ⟨f, g⟩⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := τ.germSetoid (X.obj.obj d)) q
    have h1 : ((τ.germKan X).obj ◁ curry (A := (τ.germKan X).obj) (τ.germEvalMap X Y)) ≫
        (ihom.ev (τ.germKan X).obj).app (τ.germKan Y).obj = τ.germEvalMap X Y :=
      uncurry_curry (A := (τ.germKan X).obj) (τ.germEvalMap X Y)
    have h2 : ((τ.germKan Y).obj ◁ curry (A := (τ.germKan Y).obj) (τ.germEvalMap Y Z)) ≫
        (ihom.ev (τ.germKan Y).obj).app (τ.germKan Z).obj = τ.germEvalMap Y Z :=
      uncurry_curry (A := (τ.germKan Y).obj) (τ.germEvalMap Y Z)
    have hm1 : (τ.germSSet X.obj ◁
        (curry (A := (τ.germKan X).obj) (τ.germEvalMap X Y) ⊗ₘ
          curry (A := (τ.germKan Y).obj) (τ.germEvalMap Y Z))) ≫
        (α_ _ _ _).inv =
        (α_ _ _ _).inv ≫
          (((τ.germSSet X.obj ◁ curry (A := (τ.germKan X).obj) (τ.germEvalMap X Y)) ▷ _) ≫
            (_ ◁ curry (A := (τ.germKan Y).obj) (τ.germEvalMap Y Z))) := by
      simp [tensorHom_def]
    have hm : ((τ.germKan X).obj ◁
        (curry (A := (τ.germKan X).obj) (τ.germEvalMap X Y) ⊗ₘ
          curry (A := (τ.germKan Y).obj) (τ.germEvalMap Y Z))) ≫
        (α_ _ _ _).inv ≫ ((ihom.ev _).app _ ▷ _) ≫ (ihom.ev _).app _ =
        (α_ _ _ _).inv ≫ (τ.germEvalMap X Y ▷ _) ≫ τ.germEvalMap Y Z := by
      rw [← Category.assoc, hm1, Category.assoc, Category.assoc,
        ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, h1, whisker_exchange_assoc]
      congr 2
    let pt : ((τ.germKan X).obj ⊗ ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj)).obj d :=
      (Quotient.mk (τ.germSetoid (X.obj.obj d)) a, (f, g))
    have hR := ConcreteCategory.congr_hom (congr_app hm d) pt
    refine Eq.trans ?_ hR.symm
    refine Quotient.sound (s := τ.germSetoid _) ⟨a.1, le_refl _, le_refl _, fun x ↦ ?_⟩
    rw [τ.iterBond_refl]
    exact congrArg (fun φ : (X.obj ⊗ ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj)).obj d ⟶
        Z.obj.obj d ↦ φ (a.2 x, (f, g))) (congr_app (uncurry_kanEComp X Y Z) d)

/-- The endofunctor `Y ↦ colim_n Y^{τ.obj n}` on `spaces.{u}`. -/
@[expose] def toSpaces (τ : DiscreteTower.{u}) : spaces.{u} ⟶ spaces.{u} :=
  SimplicialNerve.map τ.germEnriched

theorem toSpaces_vertex (τ : DiscreteTower.{u}) (K : KanCat.{u}) :
    τ.toSpaces.app (op ⦋0⦌) (spaces.ofKan K) = spaces.ofKan (τ.germKan K) :=
  spaces.vertexEquiv.injective rfl

set_option backward.isDefEq.respectTransparency false in
private theorem germIn_enrichedNatural (τ : DiscreteTower.{u}) (n : ℕ) (X Y : KanCat.{u}) :
    (powerEnriched (τ.obj n)).map X Y ≫
        eHomWhiskerLeft SSet.{u} (powerKan (τ.obj n) X)
          (ObjectProperty.homMk (X := powerKan (τ.obj n) Y) (Y := τ.germKan Y)
            (τ.germIn n Y.obj)) =
      τ.germEnriched.map X Y ≫
        eHomWhiskerRight SSet.{u}
          (ObjectProperty.homMk (X := powerKan (τ.obj n) X) (Y := τ.germKan X)
            (τ.germIn n X.obj)) (τ.germKan Y) := by
  apply uncurry_injective (A := (powerKan (τ.obj n) X).obj)
  rw [uncurry_natural_left, uncurry_natural_left]
  change ((powerKan (τ.obj n) X).obj ◁ (powerEnriched (τ.obj n)).map X Y) ≫
      uncurry (A := (powerKan (τ.obj n) X).obj)
        ((ihom (powerKan (τ.obj n) X).obj).map (τ.germIn n Y.obj)) =
    ((powerKan (τ.obj n) X).obj ◁ τ.germEnriched.map X Y) ≫
      uncurry (A := (powerKan (τ.obj n) X).obj)
        ((pre (τ.germIn n X.obj)).app (τ.germKan Y).obj)
  rw [uncurry_ihom_map, ← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_id_eq_ev]
  have hL : ((powerKan (τ.obj n) X).obj ◁ (powerEnriched (τ.obj n)).map X Y) ≫
      (ihom.ev (powerKan (τ.obj n) X).obj).app ((powerEnriched (τ.obj n)).obj Y).obj =
      powerLift fun i ↦ ((powerEval (τ.obj n) X.obj i) ▷ _) ≫ (ihom.ev X.obj).app Y.obj :=
    uncurry_curry (A := (powerKan (τ.obj n) X).obj) _
  have hR : ((τ.germKan X).obj ◁ τ.germEnriched.map X Y) ≫
      (ihom.ev (τ.germKan X).obj).app (τ.germKan Y).obj = τ.germEvalMap X Y := by
    dsimp only [germEnriched]
    exact uncurry_curry (A := (τ.germKan X).obj) _
  change (((powerKan (τ.obj n) X).obj ◁ (powerEnriched (τ.obj n)).map X Y) ≫
      (ihom.ev (powerKan (τ.obj n) X).obj).app ((powerEnriched (τ.obj n)).obj Y).obj) ≫
      τ.germIn n Y.obj =
    ((powerKan (τ.obj n) X).obj ◁ τ.germEnriched.map X Y) ≫
      (τ.germIn n X.obj ▷ _) ≫ (ihom.ev (τ.germKan X).obj).app (τ.germKan Y).obj
  rw [hL, whisker_exchange_assoc, hR]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨f, m⟩
  rfl

private def coconeDiagram (τ : DiscreteTower.{u}) :
    KanEnrichedDiagram (OrdinaryRightCone (ULift.{u} ℕ)) where
  obj
    | .left n => powerEnriched (τ.obj n.down)
    | .right _ => τ.germEnriched
  nat {p q} f X :=
    match p, q, f with
    | .left m, .left n, f => ObjectProperty.homMk (powerReindex (τ.iterBond f.down.down.down) X.obj)
    | .left n, .right _, _ => ObjectProperty.homMk (τ.germIn n.down X.obj)
    | .right _, .right _, _ => 𝟙 _
  nat_id p X := by
    cases p with
    | left n =>
      apply ObjectProperty.hom_ext; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      intro f; funext x; exact congrArg f (τ.iterBond_refl n.down x)
    | right _ => rfl
  nat_comp {p q r} f g X := by
    match p, q, r, f, g with
    | .left _, .left _, .left _, f, g =>
      apply ObjectProperty.hom_ext; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
      intro h; funext x
      exact congrArg h (τ.iterBond_comp f.down.down.down g.down.down.down x)
    | .left _, .left _, .right _, f, _ =>
      exact ObjectProperty.hom_ext _ (τ.powerReindex_comp_germIn f.down.down.down X.obj).symm
    | .left _, .right _, .right _, _, _ => exact (Category.comp_id _).symm
    | .right _, .right _, .right _, _, _ => exact (Category.comp_id _).symm
  natural {p q} f X Y := by
    match p, q, f with
    | .left _, .left _, f => exact powerReindex_enrichedNatural (τ.iterBond f.down.down.down) X Y
    | .left n, .right _, _ => exact τ.germIn_enrichedNatural n.down X Y
    | .right _, .right _, _ => simp

private def spacesCone (τ : DiscreteTower.{u}) :
    simplicialRightCone (UL.obj (nerve (ULift.{u} ℕ))) ⟶ (ihom spaces.{u}).obj spaces.{u} :=
  (liftedRightConeIso (ULift.{u} ℕ)).inv ≫ τ.coconeDiagram.toFunctorSpace

private theorem spacesCone_evalAtVertex (τ : DiscreteTower.{u}) (K : KanCat.{u}) :
    τ.spacesCone ≫ evalAtVertex (spaces.ofKan K) spaces.{u} =
      strictKanCoconeNerve (τ.germCocone K.obj)
        (fun n ↦ have : K.obj.KanComplex := K.property; kanComplex_powerSSet (τ.obj n.down) K.obj)
        (have : K.obj.KanComplex := K.property; τ.kanComplex_germSSet K.obj) := by
  rw [spacesCone, Category.assoc, KanEnrichedDiagram.toFunctorSpace_evalAtVertex]
  have hF : τ.coconeDiagram.evalFunctor K = coconeExtendToRightCone (τ.germCocone K.obj) := by
    refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y f ↦ ?_
    match x, y, f with
    | .left _, .left _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | .left _, .right _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    | .right _, .right _, _ => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg ((liftedRightConeIso (ULift.{u} ℕ)).inv ≫ ·)
    (strictKanDiagramNerve_congr hF _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_spacesCone_eval (τ : DiscreteTower.{u}) (K : KanCat.{u}) :
    IsColimitDiagram (τ.spacesCone ≫ evalAtVertex (spaces.ofKan K) spaces.{u}) := by
  rw [spacesCone_evalAtVertex]
  have : K.obj.KanComplex := K.property
  refine isColimitDiagram_strictKanCoconeNerve_of_geometric (τ.germCocone K.obj)
    (fun n ↦ kanComplex_powerSSet (τ.obj n.down) K.obj) (τ.kanComplex_germSSet K.obj) ?_
  have : IsIso (Limits.colimit.desc (τ.powerDiagram K.obj) (τ.germCocone K.obj)) := by
    have hEq : Limits.colimit.desc (τ.powerDiagram K.obj) (τ.germCocone K.obj) =
        (colimit.isoColimitCocone ⟨τ.germCocone K.obj, τ.isColimit_germCocone K.obj⟩).hom := rfl
    rw [hEq]
    infer_instance
  exact simplicialGeometricWeakEquivalences.of_isIso _

set_option backward.isDefEq.respectTransparency false in
private theorem spacesCone_baseVertex (τ : DiscreteTower.{u})
    (k : (UL.obj (nerve (ULift.{u} ℕ))) _⦋0⦌) :
    (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
      ((simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫ τ.spacesCone).app
        (op ⦋0⦌) k) =
    powerSpaces (τ.obj (nerveEquiv k.down).down) := by
  let n : ULift.{u} ℕ := nerveEquiv k.down
  have hk : k = ULift.up (nerveEquiv.symm n) := by
    apply ULift.ext; exact (nerveEquiv.symm_apply_apply k.down).symm
  have hbase : simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) ≫ τ.spacesCone =
      UL.map (nerveMap (OrdinaryRightCone.incl (ULift.{u} ℕ))) ≫ τ.coconeDiagram.toFunctorSpace := by
    have h1 : UL.map (nerveMap (OrdinaryRightCone.incl (ULift.{u} ℕ))) ≫
        (liftedRightConeIso (ULift.{u} ℕ)).hom =
        simplicialRightConeDiagram.app (UL.obj (nerve (ULift.{u} ℕ))) := by
      rw [liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
        ← Functor.map_comp, OrdinaryRightCone.nerveIso_hom_base]
      exact uliftJoinStdIso_inl _ _
    rw [spacesCone, ← h1, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hbase, hk]
  exact KanEnrichedDiagram.toFunctorSpace_vertex τ.coconeDiagram (.left n)

set_option backward.isDefEq.respectTransparency false in
private theorem spacesCone_apex (τ : DiscreteTower.{u}) :
    (functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm (colimitConeApex τ.spacesCone) =
      τ.toSpaces := by
  have h1 : UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) ≫
      (liftedRightConeIso (ULift.{u} ℕ)).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
        simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) := by
    rw [liftedRightConeIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
      ← Functor.map_comp, nervePoint_eq_const]
    have h2 : SSet.const (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1)) :
        OrdinaryRightCone (ULift.{u} ℕ))) ≫ (OrdinaryRightCone.nerveIso (ULift.{u} ℕ)).hom =
        simplicialRightConePoint.app (nerve (ULift.{u} ℕ)) :=
      OrdinaryRightCone.nerveIso_hom_apex (ULift.{u} ℕ)
    rw [h2, uliftJoinStdIso, Iso.trans_hom, ← Category.assoc]
    have h3 : UL.map (simplicialRightConePoint.app (nerve (ULift.{u} ℕ))) ≫
        (uliftJoinIso.{u, u + 1} (nerve (ULift.{u} ℕ)) (Δ[0] : SSet.{u})).hom =
        simplicialJoinInr (UL.obj (nerve (ULift.{u} ℕ))) (UL.obj (Δ[0] : SSet.{u})) :=
      uliftJoinIso_inr _ _
    rw [h3]
    exact simplicialJoinInr_naturality (𝟙 _) (uliftStdIso.{u, u + 1} ⦋0⦌).hom
  have h2 : simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      (liftedRightConeIso (ULift.{u} ℕ)).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) := by
    rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc]
  have hpt : simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫ τ.spacesCone =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        UL.map (nervePoint (Join.right (ULift.up (0 : Fin 1)) : OrdinaryRightCone (ULift.{u} ℕ))) ≫
          τ.coconeDiagram.toFunctorSpace := by
    rw [spacesCone, ← Category.assoc, h2, Category.assoc]
  have hv : colimitConeApex τ.spacesCone =
      τ.coconeDiagram.toFunctorSpace.app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1))))) := by
    unfold colimitConeApex
    change SSet.yonedaEquiv (simplicialRightConePoint.app (UL.obj (nerve (ULift.{u} ℕ))) ≫
      τ.spacesCone) = _
    rw [hpt]
    rfl
  rw [hv, KanEnrichedDiagram.toFunctorSpace_vertex]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every discrete inverse tower induces a left exact endofunctor `τ.toSpaces : spaces ⟶ spaces`. -/
theorem isLeftExact_toSpaces (τ : DiscreteTower.{u}) : IsLeftExact τ.toSpaces := by
  have : FunctorToTypes.Small.{u} (UL.obj (nerve (ULift.{u} ℕ))) := fun _ ↦
    small_of_injective (f := fun x : (UL.obj (nerve (ULift.{u} ℕ))).obj _ ↦ x.down)
      ULift.down_injective
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_spaces _).2
    fun K _ c hc ↦ ?_
  rw [← τ.spacesCone_apex]
  refine isKappaFiltered_uliftNerveNat.isLimitDiagram_comp_of_pointwise_colimitDiagram
    (hasCardinalLT_of_finite _ _ le_rfl) c τ.spacesCone
    (fun x ↦ by
      have hx := τ.isColimitDiagram_spacesCone_eval (spaces.vertexEquiv (c.app (op ⦋0⦌) x))
      rwa [spaces.ofKan_vertexEquiv] at hx)
    (fun k ↦ by
      rw [τ.spacesCone_baseVertex k]
      exact (isLeftExact_iff_preservesFiniteLimitDiagrams admitsFiniteColimits_op_spaces _).1
        (isLeftExact_powerSpaces (τ.obj (nerveEquiv k.down).down)) K c hc)

set_option backward.isDefEq.respectTransparency false in
/-- Every discrete inverse tower with bounded stage cardinality `< κ` (for a regular cardinal `κ`)
induces a `κ`-continuous endofunctor `τ.toSpaces : spaces ⟶ spaces`. -/
theorem isKappaContinuousOfSize_toSpaces (τ : DiscreteTower.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hcard : ∀ n : ℕ, HasCardinalLT (τ.obj n) κ) :
    IsKappaContinuousOfSize τ.toSpaces κ := by
  refine ⟨inferInstance, inferInstance, hκ,
    fun _ d ↦ exists_colimitDiagram_spaces d, fun {K} _ hK c hc ↦ ?_⟩
  rw [← τ.spacesCone_apex]
  refine isColimitDiagram_comp_of_pointwise c τ.spacesCone
    (fun x ↦ by
      have hx := τ.isColimitDiagram_spacesCone_eval (spaces.vertexEquiv (c.app (op ⦋0⦌) x))
      rwa [spaces.ofKan_vertexEquiv] at hx)
    (fun k ↦ by
      rw [τ.spacesCone_baseVertex k]
      exact (isKappaContinuousOfSize_powerSpaces _ hκ (hcard _)).preserves_colimit hK c hc)

/-- Every discrete inverse tower whose stages are countable induces a genuine Pro-space
(`ToposShape.IsProSpace`) in `ToposShape.proSpaces`. -/
theorem isProSpace_toSpaces (τ : DiscreteTower.{u}) [∀ n, Countable (τ.obj n)] :
    ToposShape.IsProSpace τ.toSpaces := by
  have hκ : (Order.succ Cardinal.aleph0.{u}).IsRegular := Cardinal.isRegular_succ le_rfl
  refine ⟨τ.isLeftExact_toSpaces, Order.succ Cardinal.aleph0.{u},
    τ.isKappaContinuousOfSize_toSpaces hκ fun n ↦ ?_⟩
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact lt_of_le_of_lt (Cardinal.mk_le_aleph0) (Order.lt_succ _)

/-- The Pro-space vertex `ToposShape.proVertex τ.toSpaces` in `ToposShape.proSpaces`. -/
@[expose] def proVertex (τ : DiscreteTower.{u}) [∀ n, Countable (τ.obj n)] :
    ToposShape.proSpaces.{u} _⦋0⦌ :=
  ToposShape.proVertex τ.toSpaces τ.isProSpace_toSpaces

/-- On any discrete space `discreteKan T`, `π₀(τ.toSpaces (discreteKan T))` is canonically
equivalent to `colimit (τ.powersFunctor T)`. -/
def pi0DiscreteEquiv (τ : DiscreteTower.{u}) (T : Type u) :
    π₀ (spaces.vertexEquiv (τ.toSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan T)))).obj ≃
      colimit (τ.powersFunctor T) := by
  have hpi : π₀ (spaces.vertexEquiv (τ.toSpaces.app (op ⦋0⦌)
        (spaces.ofKan (discreteKan T)))).obj ≃ τ.GermQuot T := by
    rw [τ.toSpaces_vertex, spaces.vertexEquiv_ofKan]
    refine (Equiv.ofBijective (π₀.mk (X := τ.germSSet (discreteKan T).obj)) ⟨?_, π₀.mk_surjective⟩).symm
    intro a b hab
    rw [π₀.mk_eq_mk_iff] at hab
    induction hab with
    | rel x y hxy =>
      obtain ⟨e⟩ := hxy
      obtain ⟨r, hr⟩ := Quotient.exists_rep (s := τ.germSetoid T) e.edge
      calc x = (τ.germSSet (discreteKan T).obj).δ 1 e.edge := e.src_eq.symm
        _ = (τ.germSSet (discreteKan T).obj).δ 0 e.edge := by rw [← hr]; rfl
        _ = y := e.tgt_eq
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hpi.trans (τ.colimitPowersEquivGerm T).symm

end DiscreteTower

/-! ### Section 3: Nondegenerate pointed-tail counit failure (`D_n = ULift (Option {k // n ≤ k})`) -/

/-- The pointed-tail inverse tower `D_n = {⋆} ⊔ {k ∈ ℕ | n ≤ k}`
(`@Yonoha`, `#3913#issuecomment-8026571637`). -/
@[expose] def pointedTailTower : DiscreteTower.{u} where
  obj n := ULift.{u} (Option {k : ℕ // n ≤ k})
  bond _ x := ULift.up (x.down.map fun k ↦ ⟨k.val, Nat.le_of_succ_le k.property⟩)

instance (n : ℕ) : Countable (pointedTailTower.{u}.obj n) :=
  inferInstanceAs (Countable (ULift.{u} (Option {k : ℕ // n ≤ k})))

theorem pointedTailTower_iterBond {n m : ℕ} (h : n ≤ m)
    (x : pointedTailTower.{u}.obj m) :
    pointedTailTower.{u}.iterBond h x =
      ULift.up (x.down.map fun k ↦ ⟨k.val, le_trans h k.property⟩) := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    rw [DiscreteTower.iterBond_refl]
    rcases x with ⟨_ | ⟨k, hk⟩⟩ <;> rfl
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      rw [DiscreteTower.iterBond_refl]
      rcases x with ⟨_ | ⟨k, hk⟩⟩ <;> rfl
    · have h' : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hnm)
      rw [DiscreteTower.iterBond_succ_right pointedTailTower h' x, ih h']
      rcases x with ⟨_ | ⟨k, hk⟩⟩ <;> rfl

/-- The sole compatible element of `limit pointedTailTower.towerFunctor` has value `none` at
every stage. -/
theorem pointedTailLimit_π_eq_none (x : limit pointedTailTower.{u}.towerFunctor) (n : ℕ) :
    limit.π pointedTailTower.{u}.towerFunctor (op n) x = (ULift.up none : pointedTailTower.{u}.obj n) := by
  cases hx : (limit.π pointedTailTower.{u}.towerFunctor (op n) x : pointedTailTower.{u}.obj n).down with
  | none => exact ULift.ext hx
  | some k =>
    exfalso
    have hle : n ≤ k.val + 1 := Nat.le_succ_of_le k.property
    have hw := congrArg ULift.down
      (ConcreteCategory.congr_hom (limit.w pointedTailTower.{u}.towerFunctor (homOfLE hle).op) x)
    change (pointedTailTower.iterBond hle
      (limit.π pointedTailTower.{u}.towerFunctor (op (k.val + 1)) x)).down =
      (limit.π pointedTailTower.{u}.towerFunctor (op n) x : pointedTailTower.{u}.obj n).down at hw
    rw [pointedTailTower_iterBond, hx] at hw
    cases hy : (limit.π pointedTailTower.{u}.towerFunctor (op (k.val + 1)) x :
        pointedTailTower.{u}.obj (k.val + 1)).down with
    | none => simp [hy] at hw
    | some j =>
      simp only [hy, Option.map_some, Option.some.injEq] at hw
      have hjk : j.val = k.val := congrArg Subtype.val hw
      have hj : k.val + 1 ≤ j.val := j.property
      omega

private def pointedTailStarCone : Cone pointedTailTower.{u}.towerFunctor where
  pt := PUnit.{u + 1}
  π :=
    { app n := ↾fun _ ↦ (ULift.up none : pointedTailTower.{u}.obj n.unop)
      naturality {m n} f := by
        apply ConcreteCategory.hom_ext
        intro _
        change (ULift.up none : pointedTailTower.{u}.obj n.unop) =
          pointedTailTower.iterBond (leOfHom f.unop) (ULift.up none : pointedTailTower.{u}.obj m.unop)
        rw [pointedTailTower_iterBond]; rfl }

/-- The inverse limit `limit pointedTailTower.towerFunctor` is canonically a singleton (`PUnit`),
so the local-systems ∞-topos is nondegenerate `𝒮` rather than the empty topos `Δ[0]`. -/
def pointedTailLimitEquivPUnit :
    limit pointedTailTower.{u}.towerFunctor ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := (limit.isLimit pointedTailTower.{u}.towerFunctor).lift pointedTailStarCone PUnit.unit
  left_inv x := by
    apply Types.limit_ext
    intro n
    have h1 := pointedTailLimit_π_eq_none x n.unop
    have h2 : limit.π pointedTailTower.{u}.towerFunctor n
        ((limit.isLimit pointedTailTower.{u}.towerFunctor).lift pointedTailStarCone PUnit.unit) =
        (ULift.up none : pointedTailTower.{u}.obj n.unop) :=
      ConcreteCategory.congr_hom
        ((limit.isLimit pointedTailTower.{u}.towerFunctor).fac pointedTailStarCone n) PUnit.unit
    exact h2.trans h1.symm
  right_inv _ := rfl

private def pointedTailRealizationCocone (T : Type u) :
    Cocone (pointedTailTower.{u}.powersFunctor T) where
  pt := limit pointedTailTower.{u}.towerFunctor → T
  ι :=
    { app n := ↾fun g x ↦ g (limit.π pointedTailTower.{u}.towerFunctor (op n) x)
      naturality {n m} f := by
        apply ConcreteCategory.hom_ext
        intro g
        funext x
        change g (pointedTailTower.iterBond (leOfHom f)
          (limit.π pointedTailTower.{u}.towerFunctor (op m) x)) =
          g (limit.π pointedTailTower.{u}.towerFunctor (op n) x)
        have hw := ConcreteCategory.congr_hom (limit.w pointedTailTower.{u}.towerFunctor f.op) x
        exact congrArg g hw }

/-- The canonical stage-to-limit comparison map
`colim_n (D_n → T) → (lim_n D_n → T)` for the pointed-tail tower. -/
def pointedTailRealization (T : Type u) :
    colimit (pointedTailTower.{u}.powersFunctor T) ⟶
      (limit pointedTailTower.{u}.towerFunctor → T) :=
  colimit.desc (pointedTailTower.{u}.powersFunctor T) (pointedTailRealizationCocone T)

set_option backward.isDefEq.respectTransparency false in
theorem pointedTailRealization_stage (T : Type u) (n : ℕ)
    (g : pointedTailTower.{u}.obj n → T) (x : limit pointedTailTower.{u}.towerFunctor) :
    pointedTailRealization T (colimit.ι (pointedTailTower.{u}.powersFunctor T) n g) x =
      g (ULift.up none : pointedTailTower.{u}.obj n) := by
  have h1 : pointedTailRealization T (colimit.ι (pointedTailTower.{u}.powersFunctor T) n g) x =
      g (limit.π pointedTailTower.{u}.towerFunctor (op n) x) :=
    congrFun (colimit.ι_desc_apply (pointedTailRealizationCocone T) n g) x
  rw [h1, pointedTailLimit_π_eq_none]

/-- `pointedTailRealization T` is surjective for EVERY type `T` (including `PEmpty`). -/
theorem pointedTailRealization_surjective (T : Type u) :
    Function.Surjective (pointedTailRealization.{u} T) := by
  intro φ
  let pt : limit pointedTailTower.{u}.towerFunctor := pointedTailLimitEquivPUnit.symm PUnit.unit
  refine ⟨colimit.ι (pointedTailTower.{u}.powersFunctor T) 0 (fun _ ↦ φ pt), ?_⟩
  funext x
  rw [pointedTailRealization_stage]
  congr 1
  exact pointedTailLimitEquivPUnit.injective rfl

/-- Stage-0 constant `false` map on `pointedTailTower`. -/
@[expose] def pointedTailConstFalse : pointedTailTower.{u}.obj 0 → ULift.{u} Bool :=
  fun _ ↦ ULift.up false

/-- Stage-0 map equal to `false` at `none` and `true` on every tail index. -/
@[expose] def pointedTailTrueOnTail : pointedTailTower.{u}.obj 0 → ULift.{u} Bool :=
  fun x ↦ Option.elim x.down (ULift.up false) (fun _ ↦ ULift.up true)

/-- Stage-0 map equal to `true` only at tail index `0` (a transient spike dying at stage `1`). -/
@[expose] def pointedTailSpikeZero : pointedTailTower.{u}.obj 0 → ULift.{u} Bool :=
  fun x ↦ Option.elim x.down (ULift.up false) (fun k ↦ ULift.up (decide (k.val = 0)))

set_option backward.isDefEq.respectTransparency false in
/-- The transient spike `pointedTailSpikeZero` differs from `pointedTailConstFalse` at stage `0`,
yet becomes equal at stage `1` (hence in the colimit). -/
theorem pointedTailSpikeZero_eq_constFalse_colimit :
    pointedTailSpikeZero.{u} ≠ pointedTailConstFalse.{u} ∧
    colimit.ι (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool)) 0 pointedTailSpikeZero.{u} =
      colimit.ι (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool)) 0 pointedTailConstFalse.{u} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrArg ULift.down
      (congrFun h (ULift.up (some ⟨0, le_refl 0⟩) : pointedTailTower.{u}.obj 0))
    exact Bool.noConfusion h0
  · refine (Types.FilteredColimit.colimit_eq_iff
      (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool))).2
      ⟨1, homOfLE (Nat.zero_le 1), homOfLE (Nat.zero_le 1), ?_⟩
    funext x
    change pointedTailSpikeZero (pointedTailTower.iterBond (Nat.zero_le 1) x) =
      pointedTailConstFalse (pointedTailTower.iterBond (Nat.zero_le 1) x)
    rw [pointedTailTower_iterBond]
    rcases x with ⟨_ | ⟨k, hk⟩⟩
    · rfl
    · change ULift.up (decide (k = 0)) = ULift.up false
      have : k ≠ 0 := by omega
      simp [this]

set_option backward.isDefEq.respectTransparency false in
/-- **Nondegenerate injectivity failure at `Bool`**: `pointedTailRealization (ULift Bool)` is
surjective yet NOT injective (`pointedTailConstFalse` and `pointedTailTrueOnTail` give distinct
colimit germs with equal image). -/
theorem not_injective_pointedTailRealization_bool :
    ¬ Function.Injective (pointedTailRealization.{u} (ULift.{u} Bool)) := by
  intro hinj
  have heq : pointedTailRealization (ULift.{u} Bool)
        (colimit.ι (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool)) 0 pointedTailConstFalse) =
      pointedTailRealization (ULift.{u} Bool)
        (colimit.ι (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool)) 0 pointedTailTrueOnTail) := by
    funext x
    rw [pointedTailRealization_stage, pointedTailRealization_stage]
    rfl
  have hcol := (Types.FilteredColimit.colimit_eq_iff
    (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool))).1 (hinj heq)
  obtain ⟨k, f, g, hfg⟩ := hcol
  have hk := congrArg ULift.down
    (congrFun hfg (ULift.up (some ⟨k, le_refl k⟩) : pointedTailTower.{u}.obj k))
  change (pointedTailConstFalse
      (pointedTailTower.iterBond (leOfHom f) (ULift.up (some ⟨k, le_refl k⟩)))).down =
    (pointedTailTrueOnTail
      (pointedTailTower.iterBond (leOfHom g) (ULift.up (some ⟨k, le_refl k⟩)))).down at hk
  rw [pointedTailTower_iterBond] at hk
  exact Bool.noConfusion hk

/-! #### `spaces.{u}`-level nondegenerate pointed-tail Pro-space and counit in `ToposShape.proSpaces` -/

/-- The pointed-tail Pro-space endofunctor `pointedTailSpaces : spaces.{u} ⟶ spaces.{u}`. -/
@[expose] def pointedTailSpaces : spaces.{u} ⟶ spaces.{u} :=
  pointedTailTower.{u}.toSpaces

/-- `pointedTailSpaces` is a genuine Pro-space (`ToposShape.IsProSpace`). -/
theorem isProSpace_pointedTailSpaces : ToposShape.IsProSpace pointedTailSpaces.{u} :=
  pointedTailTower.{u}.isProSpace_toSpaces

/-- `pointedTailSpaces` as an object of `ToposShape.proSpaces`. -/
@[expose] def pointedTailProVertex : ToposShape.proSpaces.{u} _⦋0⦌ :=
  pointedTailTower.{u}.proVertex

/-- Evaluation at the surviving point `none`: `pointedTailTower.germSSet Y ⟶ Y`. -/
@[expose] def pointedTailEvalAtStar (Y : SSet.{u}) :
    pointedTailTower.{u}.germSSet Y ⟶ Y where
  app d := ↾Quotient.lift (fun a ↦ a.2 (ULift.up none)) fun a b hab ↦ by
    obtain ⟨k, ha, hb, h⟩ := hab
    have hk := h (ULift.up none)
    rwa [pointedTailTower_iterBond, pointedTailTower_iterBond] at hk
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ <| Quotient.ind fun _ ↦ rfl

/-- Constant-germ section `Y ⟶ pointedTailTower.germSSet Y`, splitting `pointedTailEvalAtStar`. -/
@[expose] def pointedTailConstSection (Y : SSet.{u}) :
    Y ⟶ pointedTailTower.{u}.germSSet Y where
  app d := ↾fun y ↦ Quotient.mk (pointedTailTower.{u}.germSetoid (Y.obj d)) ⟨0, fun _ ↦ y⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem pointedTailConstSection_comp_evalAtStar (Y : SSet.{u}) :
    pointedTailConstSection Y ≫ pointedTailEvalAtStar Y = 𝟙 Y := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
  dsimp [pointedTailConstSection, pointedTailEvalAtStar]

set_option backward.isDefEq.respectTransparency false in
private def pointedTailCounitDiagram : KanEnrichedDiagram (ULift.{u} (Fin 2)) where
  obj p := match p.down with
    | 0 => pointedTailTower.{u}.germEnriched
    | 1 => EnrichedFunctor.id SSet.{u} KanCat.{u}
  nat {p q} f X :=
    match p, q, f with
    | ⟨0⟩, ⟨0⟩, _ => 𝟙 _
    | ⟨0⟩, ⟨1⟩, _ => ObjectProperty.homMk (X := pointedTailTower.{u}.germKan X) (Y := X)
        (pointedTailEvalAtStar X.obj)
    | ⟨1⟩, ⟨0⟩, f => (by have hle : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd hle (by decide))
    | ⟨1⟩, ⟨1⟩, _ => 𝟙 _
  nat_id p X := by
    obtain ⟨p⟩ := p; fin_cases p <;> rfl
  nat_comp {p q r} f g X := by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; obtain ⟨r⟩ := r
    fin_cases p <;> fin_cases q <;> fin_cases r
    · exact (Category.comp_id _).symm
    · exact (Category.id_comp _).symm
    · have : (1 : Fin 2) ≤ 0 := g.down.down; exact absurd this (by decide)
    · exact (Category.comp_id _).symm
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · have : (1 : Fin 2) ≤ 0 := g.down.down; exact absurd this (by decide)
    · exact (Category.comp_id _).symm
  natural {p q} f X Y := by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
    fin_cases p <;> fin_cases q
    · simp
    · apply uncurry_injective (A := (pointedTailTower.{u}.germKan X).obj)
      rw [uncurry_natural_left, uncurry_natural_left]
      change ((pointedTailTower.{u}.germKan X).obj ◁ pointedTailTower.{u}.germEnriched.map X Y) ≫
          uncurry (A := (pointedTailTower.{u}.germKan X).obj)
            ((ihom (pointedTailTower.{u}.germKan X).obj).map (pointedTailEvalAtStar Y.obj)) =
        ((pointedTailTower.{u}.germKan X).obj ◁ 𝟙 ((ihom X.obj).obj Y.obj)) ≫
          uncurry (A := (pointedTailTower.{u}.germKan X).obj)
            ((pre (pointedTailEvalAtStar X.obj)).app Y.obj)
      rw [uncurry_ihom_map, ← Category.id_comp ((pre _).app _), uncurry_pre_app, uncurry_id_eq_ev]
      have hL : ((pointedTailTower.{u}.germKan X).obj ◁
            pointedTailTower.{u}.germEnriched.map X Y) ≫
          (ihom.ev (pointedTailTower.{u}.germKan X).obj).app
            (pointedTailTower.{u}.germKan Y).obj =
          pointedTailTower.{u}.germEvalMap X Y :=
        uncurry_curry (A := (pointedTailTower.{u}.germKan X).obj) _
      change (((pointedTailTower.{u}.germKan X).obj ◁
            pointedTailTower.{u}.germEnriched.map X Y) ≫
          (ihom.ev (pointedTailTower.{u}.germKan X).obj).app
            (pointedTailTower.{u}.germKan Y).obj) ≫
          pointedTailEvalAtStar Y.obj =
        ((pointedTailTower.{u}.germKan X).obj ◁ 𝟙 _) ≫
          (pointedTailEvalAtStar X.obj ▷ _) ≫ (ihom.ev X.obj).app Y.obj
      rw [hL, whiskerLeft_id, Category.id_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨q, m⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep (s := pointedTailTower.{u}.germSetoid (X.obj.obj d)) q
      dsimp [pointedTailEvalAtStar, DiscreteTower.germEvalMap]
      rfl
    · have : (1 : Fin 2) ≤ 0 := f.down.down; exact absurd this (by decide)
    · simp

/-- The natural transformation `pointedTailSpaces ⟶ 𝟙 spaces` in `Fun(spaces, spaces)` given by
evaluation at the surviving point `none`. -/
def pointedTailCounitFunEdge :
    Edge (X := (ihom spaces.{u}).obj spaces.{u})
      (functionSpaceVertexEquiv spaces.{u} spaces.{u} pointedTailSpaces.{u})
      (functionSpaceVertexEquiv spaces.{u} spaces.{u} (𝟙 spaces.{u})) :=
  let arr : (UL.obj (nerve (ULift.{u} (Fin 2)))) _⦋1⦌ :=
    ULift.up (ComposableArrows.mk₁ (homOfLE (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le 1)))
  let s : ((ihom spaces.{u}).obj spaces.{u}) _⦋1⦌ :=
    pointedTailCounitDiagram.toFunctorSpace.app (op ⦋1⦌) arr
  Edge.mk s
    (by
      have h0 : ((ihom spaces.{u}).obj spaces.{u}).δ 1 s =
          pointedTailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)
            ((UL.obj (nerve (ULift.{u} (Fin 2)))).δ 1 arr) :=
        (SSet.δ_naturality_apply pointedTailCounitDiagram.toFunctorSpace 1 arr).symm
      have hδ : (UL.obj (nerve (ULift.{u} (Fin 2)))).δ 1 arr =
          ULift.up (nerveEquiv.symm (⟨0⟩ : ULift.{u} (Fin 2))) :=
        congrArg ULift.up (ComposableArrows.ext₀ rfl)
      have hv := congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u})
        (KanEnrichedDiagram.toFunctorSpace_vertex pointedTailCounitDiagram ⟨0⟩)
      rw [Equiv.apply_symm_apply] at hv
      exact h0.trans ((congrArg (pointedTailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)) hδ).trans hv))
    (by
      have h1 : ((ihom spaces.{u}).obj spaces.{u}).δ 0 s =
          pointedTailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)
            ((UL.obj (nerve (ULift.{u} (Fin 2)))).δ 0 arr) :=
        (SSet.δ_naturality_apply pointedTailCounitDiagram.toFunctorSpace 0 arr).symm
      have hδ : (UL.obj (nerve (ULift.{u} (Fin 2)))).δ 0 arr =
          ULift.up (nerveEquiv.symm (⟨1⟩ : ULift.{u} (Fin 2))) :=
        congrArg ULift.up (ComposableArrows.ext₀ rfl)
      have hv := congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u})
        (KanEnrichedDiagram.toFunctorSpace_vertex pointedTailCounitDiagram ⟨1⟩)
      rw [Equiv.apply_symm_apply] at hv
      have hId : SimplicialNerve.map (EnrichedFunctor.id SSet.{u} KanCat.{u}) = 𝟙 spaces.{u} := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
        refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ ?_
        exact Category.comp_id _
      exact h1.trans ((congrArg (pointedTailCounitDiagram.toFunctorSpace.app (op ⦋0⦌)) hδ).trans
        (hv.trans (congrArg (functionSpaceVertexEquiv spaces.{u} spaces.{u}) hId))))

/-- **Nondegenerate counit morphism in `ToposShape.proSpaces`**: from the nondegenerate shape
`Sh(𝒮) = id_𝒮 = ToposShape.proVertex (𝟙 spaces) isProSpace_id` to `pointedTailProVertex`. -/
@[expose] def pointedTailShapeCounitProEdge :
    Edge (X := ToposShape.proSpaces.{u})
      (ToposShape.proVertex (𝟙 spaces.{u}) ToposShape.isProSpace_id)
      pointedTailProVertex.{u} :=
  opEdge (ToposShape.proSpaceEdge isProSpace_pointedTailSpaces ToposShape.isProSpace_id
    pointedTailCounitFunEdge.{u})

/-- At every Kan complex `K`, the underlying evaluation map `pointedTailEvalAtStar K.obj` is
surjective on `π₀` (in fact split surjective). -/
theorem surjective_pi0_pointedTailEvalAtStar (K : KanCat.{u}) :
    Function.Surjective (mapπ₀ (pointedTailEvalAtStar K.obj)) := by
  intro c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  refine ⟨π₀.mk ((pointedTailConstSection K.obj).app (op ⦋0⦌) x), ?_⟩
  rw [mapπ₀_mk]
  have h := ConcreteCategory.congr_hom (congr_app (pointedTailConstSection_comp_evalAtStar K.obj) (op ⦋0⦌)) x
  exact congrArg π₀.mk h

set_option backward.isDefEq.respectTransparency false in
/-- `π₀(pointedTailSpaces (ULift Bool))` is infinite (so it cannot be bijective with `Bool`). -/
theorem pointedTailSpaces_bool_pi0_infinite :
    Infinite (π₀ (spaces.vertexEquiv
      (pointedTailSpaces.{u}.app (op ⦋0⦌) (spaces.ofKan (discreteKan (ULift.{u} Bool))))).obj) := by
  have hEquiv := pointedTailTower.{u}.pi0DiscreteEquiv (ULift.{u} Bool)
  let witness (m : ℕ) : pointedTailTower.{u}.obj 0 → ULift.{u} Bool := fun x ↦
    Option.elim x.down (ULift.up false) (fun k ↦ ULift.up (decide (k.val % (m + 1) = 0)))
  refine Infinite.of_injective (fun m : ℕ ↦ hEquiv.symm
    (colimit.ι (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool)) 0 (witness m))) ?_
  intro m₁ m₂ h
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h.symm (Ne.symm hne) (by omega)
  have hcol := (Types.FilteredColimit.colimit_eq_iff
    (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool))).1 (hEquiv.symm.injective h)
  obtain ⟨N, f, g, hfg⟩ := hcol
  let k := (N + 1) * (m₁ + 1) * (m₂ + 1) + (m₁ + 1)
  have hkN : N ≤ k := by
    have h1 : 1 ≤ (m₁ + 1) * (m₂ + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2 : N + 1 ≤ (N + 1) * ((m₁ + 1) * (m₂ + 1)) := Nat.le_mul_of_pos_right _ h1
    have h3 : (N + 1) * (m₁ + 1) * (m₂ + 1) = (N + 1) * ((m₁ + 1) * (m₂ + 1)) := Nat.mul_assoc _ _ _
    omega
  have hm₁ : k % (m₁ + 1) = 0 := by
    have hk : k = ((N + 1) * (m₂ + 1) + 1) * (m₁ + 1) := by ring
    rw [hk, Nat.mul_mod_left]
  have hm₂ : k % (m₂ + 1) ≠ 0 := by
    have hk : k = ((N + 1) * (m₁ + 1)) * (m₂ + 1) + (m₁ + 1) := by ring
    rw [hk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have heq := congrArg ULift.down
    (congrFun hfg (ULift.up (some ⟨k, hkN⟩) : pointedTailTower.{u}.obj N))
  change (witness m₁ (pointedTailTower.iterBond (leOfHom f) (ULift.up (some ⟨k, hkN⟩)))).down =
    (witness m₂ (pointedTailTower.iterBond (leOfHom g) (ULift.up (some ⟨k, hkN⟩)))).down at heq
  rw [pointedTailTower_iterBond] at heq
  simp [witness, hm₁, hm₂] at heq

/-- **Nondegenerate counit failure in `ToposShape.proSpaces`**: the nondegenerate final pro-space
`Sh(𝒮) = id_𝒮` is NOT equivalent to `pointedTailProVertex` in `ToposShape.proSpaces`. -/
theorem not_nonempty_iso_id_pointedTailProVertex :
    ¬ Nonempty (HomotopyCategory.mk (ToposShape.proVertex (𝟙 spaces.{u}) ToposShape.isProSpace_id) ≅
      HomotopyCategory.mk pointedTailProVertex.{u}) := by
  intro ⟨e⟩
  have hHom : AreHomotopic pointedTailSpaces.{u} (𝟙 spaces.{u}) :=
    (ToposShape.nonempty_proVertex_iso_iff isProSpace_pointedTailSpaces ToposShape.isProSpace_id).1
      ⟨e⟩
  obtain ⟨eπ⟩ := nonempty_equiv_pi0_of_isEquivProSpace hHom
    (spaces.ofKan (discreteKan (ULift.{u} Bool)))
  have hFinId : Finite (π₀ (spaces.vertexEquiv
      ((𝟙 spaces.{u} : spaces.{u} ⟶ spaces.{u}).app (op ⦋0⦌)
        (spaces.ofKan (discreteKan (ULift.{u} Bool))))).obj) := by
    change Finite (π₀ (spaces.vertexEquiv (spaces.ofKan (discreteKan (ULift.{u} Bool)))).obj)
    rw [spaces.vertexEquiv_ofKan]
    exact Finite.of_equiv (ULift.{u} Bool) (π₀DiscreteKanEquiv (ULift.{u} Bool)).symm
  have hFin : Finite (π₀ (spaces.vertexEquiv
      (pointedTailSpaces.{u}.app (op ⦋0⦌) (spaces.ofKan (discreteKan (ULift.{u} Bool))))).obj) :=
    @Finite.of_equiv _ _ hFinId eπ.symm
  exact not_finite_iff_infinite.mpr pointedTailSpaces_bool_pi0_infinite hFin

/-- The canonical counit edge `pointedTailShapeCounitProEdge : Sh(𝒮) ⟶ pointedTailProVertex`
in `ToposShape.proSpaces` is NOT an isomorphism. -/
theorem not_isIso_pointedTailShapeCounitProEdge :
    ¬ IsIso (homMk pointedTailShapeCounitProEdge.{u}) :=
  fun h ↦ not_nonempty_iso_id_pointedTailProVertex ⟨@asIso _ _ _ _ _ h⟩

/-! ### Section 4: Exact noncompact boundary for surjective countable discrete towers & Baire space -/

/-- A countable inverse tower whose bonding maps `D_{n + 1} → D_n` are all surjective
(`@Yonoha`, `#3913#issuecomment-8030295327`). -/
structure SurjectiveTower : Type (u + 1) extends DiscreteTower.{u} where
  /-- Every bonding map `D_{n + 1} → D_n` is surjective. -/
  surj : ∀ n : ℕ, Function.Surjective (bond n)

namespace SurjectiveTower

/-- The topological inverse limit `X = lim_n D_n` equipped with the subspace topology inherited
from `∀ n, D_n` (each `D_n` carrying the discrete topology). -/
@[expose] def LimitSpace (τ : SurjectiveTower.{u}) : Type u :=
  { x : ∀ n : ℕ, τ.obj n // ∀ n : ℕ, τ.bond n (x (n + 1)) = x n }

instance (τ : SurjectiveTower.{u}) : TopologicalSpace (LimitSpace τ) :=
  letI : ∀ n, TopologicalSpace (τ.obj n) := fun _ ↦ ⊥
  inferInstanceAs (TopologicalSpace { x : ∀ n : ℕ, τ.obj n // ∀ n : ℕ, τ.bond n (x (n + 1)) = x n })

theorem limitSpace_iterBond (τ : SurjectiveTower.{u}) (x : LimitSpace τ) {n m : ℕ} (h : n ≤ m) :
    τ.iterBond h (x.val m) = x.val n := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    exact τ.iterBond_refl 0 (x.val 0)
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm; exact τ.iterBond_refl (m + 1) (x.val (m + 1))
    · have h' : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hnm)
      rw [τ.iterBond_succ_right h', x.property m, ih h']

/-- The continuous `n`-th projection `π_n : LimitSpace τ → D_n` (with discrete `D_n`). -/
@[expose] def proj (τ : SurjectiveTower.{u}) (n : ℕ) :
    letI : TopologicalSpace (τ.obj n) := ⊥
    C(LimitSpace τ, τ.obj n) :=
  letI : ∀ k, TopologicalSpace (τ.obj k) := fun _ ↦ ⊥
  ⟨fun x ↦ x.val n, (continuous_apply n).comp continuous_subtype_val⟩

/-- Assemble a compatible point of `LimitSpace τ` from a forward branch starting at stage `n`. -/
private def mkLimitOfForward (τ : SurjectiveTower.{u}) (n : ℕ)
    (fwd : ∀ m : ℕ, τ.obj (n + m))
    (hfwd : ∀ m : ℕ, τ.bond (n + m) (fwd (m + 1)) = fwd m) : LimitSpace τ := by
  refine ⟨fun k ↦ if h : n ≤ k then (Nat.add_sub_of_le h) ▸ fwd (k - n)
      else τ.iterBond (by omega : k ≤ n) (fwd 0), fun k ↦ ?_⟩
  by_cases h : n ≤ k
  · have h1 : n ≤ k + 1 := Nat.le_succ_of_le h
    simp only [h, h1, ↓reduceDIte]
    have hstep : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂ + 1) (h1' : n + d₁ = k + 1) (h2' : n + d₂ = k),
        τ.bond k (h1' ▸ fwd d₁) = h2' ▸ fwd d₂ := by
      rintro _ d₂ rfl h1' h2'
      have hcast : ∀ (a b : ℕ) (hab : a = b) (y : τ.obj (a + 1)),
          τ.bond b ((congrArg (· + 1) hab) ▸ y) = hab ▸ (τ.bond a y) := by
        rintro a _ rfl y; rfl
      have h' : (h1' ▸ fwd (d₂ + 1) : τ.obj (k + 1)) = (congrArg (· + 1) h2') ▸ fwd (d₂ + 1) := rfl
      rw [h', hcast (n + d₂) k h2' (fwd (d₂ + 1)), hfwd d₂]
    exact hstep (k + 1 - n) (k - n) (by omega) (Nat.add_sub_of_le h1) (Nat.add_sub_of_le h)
  · by_cases h1 : n ≤ k + 1
    · have hkn : n = k + 1 := by omega
      subst hkn
      simp only [h, h1, ↓reduceDIte]
      have hzero : ∀ (d : ℕ) (hd : d = 0) (hm : k + 1 + d = k + 1),
          τ.bond k (hm ▸ fwd d) = τ.iterBond (by omega : k ≤ k + 1) (fwd 0) := by
        rintro _ rfl hm
        rw [τ.iterBond_step]
      exact hzero (k + 1 - (k + 1)) (Nat.sub_self _) (Nat.add_sub_of_le h1)
    · simp only [h, h1, ↓reduceDIte]
      have hk1 : k + 1 ≤ n := by omega
      have hstep : τ.iterBond (Nat.le_succ k) (τ.iterBond hk1 (fwd 0)) =
          τ.bond k (τ.iterBond hk1 (fwd 0)) := τ.iterBond_step k _
      rw [← hstep, ← τ.iterBond_comp (Nat.le_succ k) hk1 (fwd 0)]

private theorem mkLimitOfForward_apply_ge (τ : SurjectiveTower.{u}) (n : ℕ)
    (fwd : ∀ m : ℕ, τ.obj (n + m))
    (hfwd : ∀ m : ℕ, τ.bond (n + m) (fwd (m + 1)) = fwd m) {k : ℕ} (hk : n ≤ k) :
    (τ.mkLimitOfForward n fwd hfwd).val k = (Nat.add_sub_of_le hk) ▸ fwd (k - n) := by
  change (if h : n ≤ k then (Nat.add_sub_of_le h) ▸ fwd (k - n) else _) = _
  simp [hk]

/-- Forward extension of a stage element `d : τ.obj n` to a compatible point of `LimitSpace τ`
using dependent choice and surjectivity of the bonding maps. -/
def extendPoint (τ : SurjectiveTower.{u}) (n : ℕ) (d : τ.obj n) : LimitSpace τ :=
  let fwd : ∀ m : ℕ, τ.obj (n + m) :=
    Nat.rec d (fun m prev ↦ Classical.choose (τ.surj (n + m) prev))
  τ.mkLimitOfForward n fwd (fun m ↦ Classical.choose_spec (τ.surj (n + m) (fwd m)))

theorem proj_extendPoint (τ : SurjectiveTower.{u}) (n : ℕ) (d : τ.obj n) :
    (τ.extendPoint n d).val n = d := by
  dsimp [extendPoint]
  rw [τ.mkLimitOfForward_apply_ge n _ _ (le_refl n)]
  have hzero : ∀ (m : ℕ) (hm : m = 0) (heq : n + m = n) (fwd : ∀ k, τ.obj (n + k)),
      heq ▸ fwd m = fwd 0 := by rintro _ rfl heq fwd; rfl
  exact hzero (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (le_refl n)) _

/-- Every limiting projection `π_n : LimitSpace τ → D_n` is surjective. -/
theorem proj_surjective (τ : SurjectiveTower.{u}) (n : ℕ) :
    Function.Surjective (fun x : LimitSpace τ ↦ x.val n) :=
  fun d ↦ ⟨τ.extendPoint n d, τ.proj_extendPoint n d⟩

/-- The fiber cylinder `C(n, d) = { x ∈ LimitSpace τ | x_n = d }` as an open set. -/
@[expose] def cylinder (τ : SurjectiveTower.{u}) (n : ℕ) (d : τ.obj n) : Opens (LimitSpace τ) :=
  letI : TopologicalSpace (τ.obj n) := ⊥
  haveI : DiscreteTopology (τ.obj n) := ⟨rfl⟩
  ⟨Set.ofPred (fun x : LimitSpace τ ↦ x.val n = d),
    (isOpen_discrete {d}).preimage (τ.proj n).continuous⟩

@[simp]
theorem mem_cylinder (τ : SurjectiveTower.{u}) (n : ℕ) (d : τ.obj n) (x : LimitSpace τ) :
    x ∈ τ.cylinder n d ↔ x.val n = d :=
  Iff.rfl

theorem isClopen_cylinder (τ : SurjectiveTower.{u}) (n : ℕ) (d : τ.obj n) :
    IsClopen (τ.cylinder n d : Set (LimitSpace τ)) :=
  let : TopologicalSpace (τ.obj n) := ⊥
  have : DiscreteTopology (τ.obj n) := ⟨rfl⟩
  ⟨(isClosed_discrete {d}).preimage (τ.proj n).continuous, (τ.cylinder n d).isOpen⟩

theorem cylinder_nonempty (τ : SurjectiveTower.{u}) (n : ℕ) (d : τ.obj n) :
    (τ.cylinder n d : Set (LimitSpace τ)).Nonempty :=
  ⟨τ.extendPoint n d, τ.proj_extendPoint n d⟩

theorem cylinder_mono_of_le (τ : SurjectiveTower.{u}) {n m : ℕ} (h : n ≤ m) (e : τ.obj m) :
    τ.cylinder m e ≤ τ.cylinder n (τ.iterBond h e) := fun x hx ↦ by
  rw [mem_cylinder] at hx ⊢
  rw [← hx, τ.limitSpace_iterBond x h]

theorem cylinder_subset_iff (τ : SurjectiveTower.{u}) {n m : ℕ} (h : n ≤ m)
    (d : τ.obj n) (e : τ.obj m) :
    τ.cylinder m e ≤ τ.cylinder n d ↔ τ.iterBond h e = d := by
  constructor
  · intro hle
    have hmem : τ.extendPoint m e ∈ τ.cylinder n d := hle (τ.proj_extendPoint m e)
    rw [mem_cylinder, ← τ.limitSpace_iterBond (τ.extendPoint m e) h, τ.proj_extendPoint m e] at hmem
    exact hmem
  · rintro rfl
    exact τ.cylinder_mono_of_le h e

theorem cylinder_disjoint_of_ne (τ : SurjectiveTower.{u}) (n : ℕ) {d₁ d₂ : τ.obj n} (hne : d₁ ≠ d₂) :
    Disjoint (τ.cylinder n d₁) (τ.cylinder n d₂) := by
  rw [disjoint_iff]
  ext x
  simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro h1 h2
  exact hne (h1.symm.trans h2)

/-- The fiber cylinders form a topological basis of `LimitSpace τ`: every open neighborhood of `x`
contains `cylinder n (x_n)` for some stage `n`. -/
theorem exists_cylinder_subset_of_mem_open (τ : SurjectiveTower.{u}) {W : Opens (LimitSpace τ)}
    {x : LimitSpace τ} (hx : x ∈ W) :
    ∃ n : ℕ, τ.cylinder n (x.val n) ≤ W := by
  let _ : ∀ k, TopologicalSpace (τ.obj k) := fun _ ↦ ⊥
  obtain ⟨U, hUopen, hUW⟩ := isOpen_induced_iff.mp W.isOpen
  have hxU : x.val ∈ U := by
    have : x ∈ Subtype.val ⁻¹' U := hUW.symm ▸ hx
    exact this
  rw [isOpen_pi_iff] at hUopen
  obtain ⟨I, u, hu, hIsub⟩ := hUopen x.val hxU
  let N : ℕ := I.sup id
  refine ⟨N, fun y hy ↦ ?_⟩
  rw [mem_cylinder] at hy
  have hyU : y.val ∈ U := by
    apply hIsub
    intro k hk
    have hkN : k ≤ N := Finset.le_sup (f := id) hk
    have hyeq : y.val k = x.val k := by
      rw [← τ.limitSpace_iterBond y hkN, ← τ.limitSpace_iterBond x hkN, hy]
    rw [hyeq]
    exact (hu k hk).2
  have hypre : y ∈ (Subtype.val ⁻¹' U : Set (LimitSpace τ)) := hyU
  rw [hUW] at hypre
  exact hypre

/-- **Disjoint open cylinder refinement (`@Yonoha`, `#3913#issuecomment-8030295327` §2)**:
every open cover of an open set `W ⊆ LimitSpace τ` admits a pairwise disjoint refinement by basic
fiber cylinders, without any compactness assumption. -/
theorem exists_disjoint_cylinder_refinement (τ : SurjectiveTower.{u})
    {ι : Type v} (W : Opens (LimitSpace τ)) (O : ι → Opens (LimitSpace τ))
    (hcov : W ≤ ⨆ i, O i) :
    ∃ (P : Set (Σ n : ℕ, τ.obj n)),
      (∀ p ∈ P, ∃ i, τ.cylinder p.1 p.2 ≤ O i) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (τ.cylinder p.1 p.2) (τ.cylinder q.1 q.2)) ∧
      W = ⨆ p : P, τ.cylinder p.1.1 p.1.2 := by
  classical
  let cap (p : Σ n : ℕ, τ.obj n) : Prop := ∃ i, τ.cylinder p.1 p.2 ≤ O i
  let P : Set (Σ n : ℕ, τ.obj n) :=
    { p | τ.cylinder p.1 p.2 ≤ W ∧ cap p ∧
      ∀ (m : ℕ) (hm : m < p.1),
        ¬ (τ.cylinder m (τ.iterBond (Nat.le_of_lt hm) p.2) ≤ W ∧
          cap ⟨m, τ.iterBond (Nat.le_of_lt hm) p.2⟩) }
  refine ⟨P, fun p hp ↦ hp.2.1, fun p hp q hq hne ↦ ?_, ?_⟩
  · rw [disjoint_iff]
    ext x
    simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hxp hxq
    have hxp' : x.val p.1 = p.2 := hxp
    have hxq' : x.val q.1 = q.2 := hxq
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · have hbond : τ.iterBond (Nat.le_of_lt hlt) q.2 = p.2 := by
        rw [← hxq', τ.limitSpace_iterBond x (Nat.le_of_lt hlt), hxp']
      exact hq.2.2 p.1 hlt ⟨hbond.symm ▸ hp.1, hbond.symm ▸ hp.2.1⟩
    · apply hne
      cases p with | mk pn pd =>
      cases q with | mk qn qd =>
      dsimp at heq hxp' hxq'
      subst heq
      rw [← hxp', hxq']
    · have hbond : τ.iterBond (Nat.le_of_lt hgt) p.2 = q.2 := by
        rw [← hxp', τ.limitSpace_iterBond x (Nat.le_of_lt hgt), hxq']
      exact hp.2.2 q.1 hgt ⟨hbond.symm ▸ hq.1, hbond.symm ▸ hq.2.1⟩
  · apply le_antisymm
    · intro x hxW
      have hxO : x ∈ ⨆ i, O i := hcov hxW
      rw [Opens.mem_iSup] at hxO
      obtain ⟨i, hxi⟩ := hxO
      obtain ⟨n, hn⟩ := τ.exists_cylinder_subset_of_mem_open (W := W ⊓ O i) ⟨hxW, hxi⟩
      have hex : ∃ n : ℕ, τ.cylinder n (x.val n) ≤ W ∧ cap ⟨n, x.val n⟩ :=
        ⟨n, le_trans hn inf_le_left, i, le_trans hn inf_le_right⟩
      let n₀ := Nat.find hex
      have hn₀ := Nat.find_spec hex
      have hpP : (⟨n₀, x.val n₀⟩ : Σ n, τ.obj n) ∈ P := by
        refine ⟨hn₀.1, hn₀.2, fun m hm hbad ↦ ?_⟩
        rw [τ.limitSpace_iterBond x (Nat.le_of_lt hm)] at hbad
        exact Nat.find_min hex hm hbad
      rw [Opens.mem_iSup]
      exact ⟨⟨⟨n₀, x.val n₀⟩, hpP⟩, (τ.mem_cylinder n₀ (x.val n₀) x).2 rfl⟩
    · exact iSup_le fun p ↦ p.2.1

/-- Compatible disjoint stage partitions of `⊤` in an arbitrary frame `L`. -/
structure CompatibleFramePartitions (τ : SurjectiveTower.{u}) (L : Type v) [Order.Frame L] where
  /-- Subterminal / frame element assigned to `cylinder n d`. -/
  val : ∀ n : ℕ, τ.obj n → L
  /-- At every stage `n`, the assigned elements cover `⊤`. -/
  iSup_eq_top : ∀ n : ℕ, ⨆ d : τ.obj n, val n d = ⊤
  /-- At every stage `n`, distinct indices are disjoint. -/
  disjoint : ∀ (n : ℕ) {d₁ d₂ : τ.obj n}, d₁ ≠ d₂ → val n d₁ ⊓ val n d₂ = ⊥
  /-- Each cylinder value equals the join of its immediate successor cylinder values. -/
  refine_eq : ∀ (n : ℕ) (d : τ.obj n),
    val n d = ⨆ e : { e : τ.obj (n + 1) // τ.bond n e = d }, val (n + 1) e.val

namespace CompatibleFramePartitions

theorem iterBond_le {τ : SurjectiveTower.{u}} {L : Type v} [Order.Frame L]
    (U : CompatibleFramePartitions τ L) {n m : ℕ} (h : n ≤ m) (e : τ.obj m) :
    U.val m e ≤ U.val n (τ.iterBond h e) := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    rw [τ.iterBond_refl]
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm; rw [τ.iterBond_refl]
    · have h' : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hnm)
      rw [τ.iterBond_succ_right h']
      refine le_trans ?_ (ih h' (τ.bond m e))
      rw [U.refine_eq m (τ.bond m e)]
      exact le_iSup (fun s : { s : τ.obj (m + 1) // τ.bond m s = τ.bond m e } ↦ U.val (m + 1) s.val)
        ⟨e, rfl⟩

/-- **Well-founded tree frame universal property (`@Yonoha`, `#3913#issuecomment-8030295327` §1)**:
without any compactness or finite-branching assumption, compatible disjoint stage partitions in
any frame `L` extend **uniquely** to a `FrameHom (Opens (LimitSpace τ)) L` sending every basic
cylinder `cylinder n d` to `U.val n d`. -/
theorem existsUnique_frameHom {τ : SurjectiveTower.{u}} {L : Type v} [Order.Frame L]
    (U : CompatibleFramePartitions τ L) :
    ∃! φ : FrameHom (Opens (LimitSpace τ)) L,
      ∀ (n : ℕ) (d : τ.obj n), φ (τ.cylinder n d) = U.val n d := by
  let f (O : Opens (LimitSpace τ)) : L :=
    ⨆ p : { p : Σ n : ℕ, τ.obj n // τ.cylinder p.1 p.2 ≤ O }, U.val p.1.1 p.1.2
  have hf_mono : Monotone f := fun O₁ O₂ hle ↦
    iSup_le fun p ↦ le_iSup (fun q : { q : Σ n, τ.obj n // τ.cylinder q.1 q.2 ≤ O₂ } ↦
      U.val q.1.1 q.1.2) ⟨p.1, le_trans p.2 hle⟩
  have hf_cyl : ∀ (n : ℕ) (d : τ.obj n), f (τ.cylinder n d) = U.val n d := by
    intro n d
    apply le_antisymm
    · refine iSup_le fun ⟨⟨m, e⟩, hsub⟩ ↦ ?_
      by_cases hnm : n ≤ m
      · have hbe : τ.iterBond hnm e = d := (τ.cylinder_subset_iff hnm d e).1 hsub
        exact hbe ▸ U.iterBond_le hnm e
      · have hmn : m ≤ n := by omega
        have hinf : ∀ d' : τ.obj n, U.val m e ⊓ U.val n d' ≤ U.val n d := by
          intro d'
          by_cases hd' : d' = d
          · subst hd'; exact inf_le_right
          · by_cases hbe : τ.iterBond hmn d' = e
            · exfalso
              have hx : τ.extendPoint n d' ∈ τ.cylinder n d := hsub (by
                rw [mem_cylinder, ← τ.limitSpace_iterBond (τ.extendPoint n d') hmn,
                  τ.proj_extendPoint n d']
                exact hbe)
              rw [mem_cylinder, τ.proj_extendPoint n d'] at hx
              exact hd' hx
            · have hle1 : U.val n d' ≤ U.val m (τ.iterBond hmn d') := U.iterBond_le hmn d'
              have hbot : U.val m e ⊓ U.val n d' ≤ ⊥ := by
                calc U.val m e ⊓ U.val n d'
                    ≤ U.val m e ⊓ U.val m (τ.iterBond hmn d') := inf_le_inf_left _ hle1
                  _ = ⊥ := U.disjoint m (Ne.symm hbe)
              exact le_trans hbot bot_le
        calc U.val m e = U.val m e ⊓ ⊤ := (inf_top_eq _).symm
          _ = U.val m e ⊓ (⨆ d' : τ.obj n, U.val n d') := by rw [U.iSup_eq_top n]
          _ = ⨆ d' : τ.obj n, U.val m e ⊓ U.val n d' := inf_iSup_eq _ _
          _ ≤ U.val n d := iSup_le hinf
    · exact le_iSup (fun p : { p : Σ k, τ.obj k // τ.cylinder p.1 p.2 ≤ τ.cylinder n d } ↦
        U.val p.1.1 p.1.2) ⟨⟨n, d⟩, le_refl _⟩
  have hf_top : f ⊤ = ⊤ := by
    apply le_antisymm le_top
    rw [← U.iSup_eq_top 0]
    exact iSup_le fun d ↦
      le_iSup (fun p : { p : Σ k, τ.obj k // τ.cylinder p.1 p.2 ≤ ⊤ } ↦ U.val p.1.1 p.1.2)
        ⟨⟨0, d⟩, le_top⟩
  have hf_inf : ∀ O₁ O₂ : Opens (LimitSpace τ), f (O₁ ⊓ O₂) = f O₁ ⊓ f O₂ := by
    intro O₁ O₂
    apply le_antisymm (le_inf (hf_mono inf_le_left) (hf_mono inf_le_right))
    rw [show f O₁ ⊓ f O₂ =
      ⨆ (p : { p : Σ n, τ.obj n // τ.cylinder p.1 p.2 ≤ O₁ })
        (q : { q : Σ n, τ.obj n // τ.cylinder q.1 q.2 ≤ O₂ }),
        U.val p.1.1 p.1.2 ⊓ U.val q.1.1 q.1.2 by
      simp only [f, iSup_inf_eq, inf_iSup_eq]; exact iSup_comm]
    refine iSup₂_le fun ⟨⟨n₁, d₁⟩, h₁⟩ ⟨⟨n₂, d₂⟩, h₂⟩ ↦ ?_
    by_cases h12 : n₁ ≤ n₂
    · by_cases hbe : τ.iterBond h12 d₂ = d₁
      · have hsub : τ.cylinder n₂ d₂ ≤ O₁ ⊓ O₂ :=
          le_inf (le_trans ((τ.cylinder_subset_iff h12 d₁ d₂).2 hbe) h₁) h₂
        exact le_trans inf_le_right
          (le_iSup (fun r : { r : Σ k, τ.obj k // τ.cylinder r.1 r.2 ≤ O₁ ⊓ O₂ } ↦
            U.val r.1.1 r.1.2) ⟨⟨n₂, d₂⟩, hsub⟩)
      · calc U.val n₁ d₁ ⊓ U.val n₂ d₂
            ≤ U.val n₁ d₁ ⊓ U.val n₁ (τ.iterBond h12 d₂) := inf_le_inf_left _ (U.iterBond_le h12 d₂)
          _ = ⊥ := U.disjoint n₁ (Ne.symm hbe)
          _ ≤ f (O₁ ⊓ O₂) := bot_le
    · have h21 : n₂ ≤ n₁ := by omega
      by_cases hbe : τ.iterBond h21 d₁ = d₂
      · have hsub : τ.cylinder n₁ d₁ ≤ O₁ ⊓ O₂ :=
          le_inf h₁ (le_trans ((τ.cylinder_subset_iff h21 d₂ d₁).2 hbe) h₂)
        exact le_trans inf_le_left
          (le_iSup (fun r : { r : Σ k, τ.obj k // τ.cylinder r.1 r.2 ≤ O₁ ⊓ O₂ } ↦
            U.val r.1.1 r.1.2) ⟨⟨n₁, d₁⟩, hsub⟩)
      · calc U.val n₁ d₁ ⊓ U.val n₂ d₂
            ≤ U.val n₂ (τ.iterBond h21 d₁) ⊓ U.val n₂ d₂ := inf_le_inf_right _ (U.iterBond_le h21 d₁)
          _ = ⊥ := U.disjoint n₂ hbe
          _ ≤ f (O₁ ⊓ O₂) := bot_le
  have hf_sSup : ∀ S : Set (Opens (LimitSpace τ)), f (sSup S) = ⨆ O ∈ S, f O := by
    intro S
    apply le_antisymm
    · let V : L := ⨆ O ∈ S, f O
      refine iSup_le fun ⟨⟨n, d⟩, hsub⟩ ↦ ?_
      by_contra hnotle
      have hstep : ∀ (m : ℕ) (e : τ.obj m), ¬ U.val m e ≤ V →
          ∃ e' : τ.obj (m + 1), τ.bond m e' = e ∧ ¬ U.val (m + 1) e' ≤ V := by
        intro m e hne
        by_contra hall
        push Not at hall
        apply hne
        rw [U.refine_eq m e]
        exact iSup_le fun s ↦ hall s.val s.property
      let branch : ∀ k : ℕ, { e : τ.obj (n + k) // ¬ U.val (n + k) e ≤ V } :=
        Nat.rec ⟨d, hnotle⟩ fun k prev ↦
          let hex := hstep (n + k) prev.val prev.property
          ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
      have hbranch_bond : ∀ k : ℕ, τ.bond (n + k) (branch (k + 1)).val = (branch k).val :=
        fun k ↦ (Classical.choose_spec (hstep (n + k) (branch k).val (branch k).property)).1
      let x : LimitSpace τ := τ.mkLimitOfForward n (fun k ↦ (branch k).val) hbranch_bond
      have hxn : x.val n = d := by
        rw [τ.mkLimitOfForward_apply_ge n _ _ (le_refl n)]
        have hzero : ∀ (m : ℕ) (hm : m = 0) (heq : n + m = n),
            heq ▸ (branch m).val = (branch 0).val := by rintro _ rfl heq; rfl
        exact hzero (n - n) (Nat.sub_self n) (Nat.add_sub_of_le (le_refl n))
      have hxS : x ∈ sSup S := hsub hxn
      rw [Opens.mem_sSup] at hxS
      obtain ⟨O, hOS, hxO⟩ := hxS
      obtain ⟨M, hM⟩ := τ.exists_cylinder_subset_of_mem_open hxO
      let K := max n M
      have hnK : n ≤ K := le_max_left n M
      have hMK : M ≤ K := le_max_right n M
      have hKsub : τ.cylinder K (x.val K) ≤ O :=
        le_trans (by
          have := τ.cylinder_mono_of_le hMK (x.val K)
          rwa [τ.limitSpace_iterBond x hMK] at this) hM
      have hKle : U.val K (x.val K) ≤ V := by
        refine le_trans ?_ (le_iSup₂ (f := fun O (_ : O ∈ S) ↦ f O) O hOS)
        exact le_iSup (fun p : { p : Σ j, τ.obj j // τ.cylinder p.1 p.2 ≤ O } ↦ U.val p.1.1 p.1.2)
          ⟨⟨K, x.val K⟩, hKsub⟩
      have hxK : x.val K = (Nat.add_sub_of_le hnK) ▸ (branch (K - n)).val :=
        τ.mkLimitOfForward_apply_ge n _ _ hnK
      have hbad : ¬ U.val K (x.val K) ≤ V := by
        rw [hxK]
        have hcastU : ∀ (a b : ℕ) (hab : a = b) (e : τ.obj a),
            U.val b (hab ▸ e) = U.val a e := by rintro a _ rfl e; rfl
        rw [hcastU (n + (K - n)) K (Nat.add_sub_of_le hnK) (branch (K - n)).val]
        exact (branch (K - n)).property
      exact hbad hKle
    · exact iSup₂_le fun O hOS ↦ hf_mono (le_sSup hOS)
  let φ : FrameHom (Opens (LimitSpace τ)) L :=
    { toFun := f
      map_inf' := hf_inf
      map_top' := hf_top
      map_sSup' := fun S ↦ by
        rw [hf_sSup S, sSup_image] }
  refine ⟨φ, hf_cyl, fun ψ hψ ↦ ?_⟩
  apply FrameHom.ext
  intro O
  have hOeq : O = sSup (Set.ofPred fun C : Opens (LimitSpace τ) ↦
      ∃ p : Σ n, τ.obj n, τ.cylinder p.1 p.2 ≤ O ∧ C = τ.cylinder p.1 p.2) := by
    apply le_antisymm
    · intro x hxO
      obtain ⟨n, hn⟩ := τ.exists_cylinder_subset_of_mem_open hxO
      rw [Opens.mem_sSup]
      exact ⟨τ.cylinder n (x.val n), ⟨⟨n, x.val n⟩, hn, rfl⟩, (τ.mem_cylinder n _ x).2 rfl⟩
    · exact sSup_le fun C ⟨_, hsub, hC⟩ ↦ hC ▸ hsub
  conv_lhs => rw [hOeq]
  conv_rhs => rw [hOeq]
  rw [map_sSup ψ, map_sSup φ]
  congr 1
  ext l
  simp only [Set.mem_image]
  constructor
  · rintro ⟨C, ⟨⟨n, d⟩, hsub, rfl⟩, rfl⟩
    exact ⟨τ.cylinder n d, ⟨⟨n, d⟩, hsub, rfl⟩, (hf_cyl n d).trans (hψ n d).symm⟩
  · rintro ⟨C, ⟨⟨n, d⟩, hsub, rfl⟩, rfl⟩
    exact ⟨τ.cylinder n d, ⟨⟨n, d⟩, hsub, rfl⟩, (hψ n d).trans (hf_cyl n d).symm⟩

end CompatibleFramePartitions

private def stageComparisonCocone (τ : SurjectiveTower.{u}) (T : Type u)
    [TopologicalSpace T] [DiscreteTopology T] :
    Cocone (τ.powersFunctor T) where
  pt := C(LimitSpace τ, T)
  ι :=
    { app n := ↾fun g ↦
        letI : TopologicalSpace (τ.obj n) := ⊥
        haveI : DiscreteTopology (τ.obj n) := ⟨rfl⟩
        ⟨g ∘ τ.proj n, continuous_of_discreteTopology.comp (τ.proj n).continuous⟩
      naturality {n m} f := by
        apply ConcreteCategory.hom_ext
        intro g
        apply ContinuousMap.ext
        intro x
        change g (τ.iterBond (leOfHom f) (x.val m)) = g (x.val n)
        rw [τ.limitSpace_iterBond x (leOfHom f)] }

/-- Canonical stage-to-continuous comparison `colim_n (D_n → T) → C(LimitSpace τ, T)`
for any discrete space `T`. -/
def stageComparison (τ : SurjectiveTower.{u}) (T : Type u)
    [TopologicalSpace T] [DiscreteTopology T] :
    colimit (τ.powersFunctor T) → C(LimitSpace τ, T) :=
  colimit.desc (τ.powersFunctor T) (τ.stageComparisonCocone T)

set_option backward.isDefEq.respectTransparency false in
theorem stageComparison_stage (τ : SurjectiveTower.{u}) (T : Type u)
    [TopologicalSpace T] [DiscreteTopology T] (n : ℕ)
    (g : τ.obj n → T) (x : LimitSpace τ) :
    τ.stageComparison T (colimit.ι (τ.powersFunctor T) n g) x = g (x.val n) := by
  have h : τ.stageComparison T (colimit.ι (τ.powersFunctor T) n g) =
      (τ.stageComparisonCocone T).ι.app n g :=
    colimit.ι_desc_apply (τ.stageComparisonCocone T) n g
  exact congrArg (fun φ : C(LimitSpace τ, T) ↦ φ x) h

set_option backward.isDefEq.respectTransparency false in
/-- When all bonding maps are surjective, `stageComparison τ T` is **always injective** for every
discrete space `T`. -/
theorem stageComparison_injective (τ : SurjectiveTower.{u}) (T : Type u)
    [TopologicalSpace T] [DiscreteTopology T] :
    Function.Injective (τ.stageComparison T) := by
  intro a b hab
  obtain ⟨n, f, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) a
  obtain ⟨m, g, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) b
  change τ.stageComparison T (colimit.ι (τ.powersFunctor T) n f) =
    τ.stageComparison T (colimit.ι (τ.powersFunctor T) m g) at hab
  change colimit.ι (τ.powersFunctor T) n f = colimit.ι (τ.powersFunctor T) m g
  refine (Types.FilteredColimit.colimit_eq_iff (τ.powersFunctor T)).2
    ⟨max n m, homOfLE (le_max_left n m), homOfLE (le_max_right n m), ?_⟩
  funext d
  let x := τ.extendPoint (max n m) d
  have hEq := congrArg (fun φ : C(LimitSpace τ, T) ↦ φ x) hab
  rw [τ.stageComparison_stage, τ.stageComparison_stage] at hEq
  change f (τ.iterBond (le_max_left n m) d) = g (τ.iterBond (le_max_right n m) d)
  rw [← τ.proj_extendPoint (max n m) d,
    τ.limitSpace_iterBond x (le_max_left n m), τ.limitSpace_iterBond x (le_max_right n m)]
  exact hEq

/-- **Exact noncompact boundary criterion (`@Yonoha`, `#3913#issuecomment-8030295327`)**:
for a surjective countable discrete tower `τ`, `stageComparison τ T` is bijective for every
discrete space `T : Type u` if and only if every continuous map `LimitSpace τ → T` factors through
some stage projection `π_n`. -/
theorem forall_stageComparison_bijective_iff (τ : SurjectiveTower.{u}) :
    (∀ (T : Type u) [TopologicalSpace T] [DiscreteTopology T],
      Function.Bijective (τ.stageComparison T)) ↔
    (∀ (T : Type u) [TopologicalSpace T] [DiscreteTopology T] (f : C(LimitSpace τ, T)),
      ∃ (n : ℕ) (g : τ.obj n → T), ∀ x, f x = g (x.val n)) := by
  constructor
  · intro hbij T _ _ f
    obtain ⟨c, hc⟩ := (hbij T).2 f
    obtain ⟨n, g, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) c
    change τ.stageComparison T (colimit.ι (τ.powersFunctor T) n g) = f at hc
    refine ⟨n, g, fun x ↦ ?_⟩
    have hx := congrArg (fun φ : C(LimitSpace τ, T) ↦ φ x) hc
    rw [τ.stageComparison_stage] at hx
    exact hx.symm
  · intro hfac T _ _
    refine ⟨τ.stageComparison_injective T, fun f ↦ ?_⟩
    obtain ⟨n, g, hg⟩ := hfac T f
    refine ⟨colimit.ι (τ.powersFunctor T) n g, ?_⟩
    apply ContinuousMap.ext
    intro x
    rw [τ.stageComparison_stage, hg x]

end SurjectiveTower

/-! #### Concrete Baire-space counterexample (`D_n = Fin n → ULift ℕ`) -/

/-- The Baire inverse tower `D_n = Fin n → ULift.{u} ℕ` with prefix projections
(`@Yonoha`, `#3913#issuecomment-8030295327` §4). -/
@[expose] def baireTower : SurjectiveTower.{u} where
  obj n := Fin n → ULift.{u} ℕ
  bond _ f i := f i.castSucc
  surj _ f := ⟨Fin.snoc f (ULift.up 0), by ext i; simp [Fin.snoc_castSucc]⟩

instance (n : ℕ) : Countable (baireTower.{u}.obj n) :=
  inferInstanceAs (Countable (Fin n → ULift.{u} ℕ))

theorem baireTower_iterBond {n m : ℕ} (h : n ≤ m) (f : baireTower.{u}.obj m) (i : Fin n) :
    baireTower.{u}.iterBond h f i = f ⟨i.val, lt_of_lt_of_le i.isLt h⟩ := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    exact Fin.elim0 i
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      rw [DiscreteTower.iterBond_refl]
    · have h' : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hnm)
      rw [DiscreteTower.iterBond_succ_right baireTower.toDiscreteTower h' f, ih h']
      rfl

/-- The explicit continuous Baire diagonal `s(x) = decide (x_{x_0 + 1} = 0)` on
`LimitSpace baireTower`, with discrete `ULift Bool`. -/
@[expose] def baireDiagonal [TopologicalSpace (ULift.{u} Bool)] [DiscreteTopology (ULift.{u} Bool)] :
    C(baireTower.{u}.LimitSpace, ULift.{u} Bool) :=
  ⟨fun x ↦
      let n₀ := (x.val 1 ⟨0, Nat.zero_lt_one⟩).down
      ULift.up (decide ((x.val (n₀ + 2) ⟨n₀ + 1, by omega⟩).down = 0)), by
    rw [continuous_def]
    intro S _
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    let n₀ := (x.val 1 ⟨0, Nat.zero_lt_one⟩).down
    refine ⟨(baireTower.{u}.cylinder (n₀ + 2) (x.val (n₀ + 2)) : Set baireTower.{u}.LimitSpace),
      fun y hy ↦ ?_, (baireTower.{u}.cylinder _ _).isOpen,
      (baireTower.{u}.mem_cylinder (n₀ + 2) _ x).2 rfl⟩
    have hy' : y.val (n₀ + 2) = x.val (n₀ + 2) := hy
    have h1 : y.val 1 = x.val 1 := by
      rw [← baireTower.limitSpace_iterBond y (show 1 ≤ n₀ + 2 by omega),
        ← baireTower.limitSpace_iterBond x (show 1 ≤ n₀ + 2 by omega), hy']
    have hn0 : (y.val 1 ⟨0, Nat.zero_lt_one⟩).down = n₀ := by rw [h1]
    have hval : (let m₀ := (y.val 1 ⟨0, Nat.zero_lt_one⟩).down
        (y.val (m₀ + 2) ⟨m₀ + 1, by omega⟩).down) =
        (x.val (n₀ + 2) ⟨n₀ + 1, by omega⟩).down := by
      have hcast : ∀ (a b : ℕ) (hab : a = b) (heq : y.val (b + 2) = x.val (b + 2)),
          (y.val (a + 2) ⟨a + 1, by omega⟩).down = (x.val (b + 2) ⟨b + 1, by omega⟩).down := by
        rintro a _ rfl heq; rw [heq]
      exact hcast ((y.val 1 ⟨0, Nat.zero_lt_one⟩).down) n₀ hn0 hy'
    change ULift.up (decide ((let m₀ := (y.val 1 ⟨0, Nat.zero_lt_one⟩).down
      (y.val (m₀ + 2) ⟨m₀ + 1, by omega⟩).down) = 0)) ∈ S
    rw [hval]
    exact hx⟩

/-- Construct a Baire point from an arbitrary sequence `seq : ℕ → ℕ`. -/
@[expose] def bairePointOfSeq (seq : ℕ → ℕ) : baireTower.{u}.LimitSpace :=
  ⟨fun _ i ↦ ULift.up (seq i.val), fun _ ↦ rfl⟩

/-- **Surjectivity failure on Baire space (`@Yonoha`, `#3913#issuecomment-8030295327` §4)**:
for `baireTower` (`D_n = Fin n → ℕ`), every bonding map and limiting projection is surjective,
`stageComparison` is injective for every discrete `T`, yet `stageComparison baireTower (ULift Bool)`
is NOT surjective (`baireDiagonal` does not lie in its image). -/
theorem not_surjective_baireStageComparison_bool
    [TopologicalSpace (ULift.{u} Bool)] [DiscreteTopology (ULift.{u} Bool)] :
    ¬ Function.Surjective (baireTower.{u}.stageComparison (ULift.{u} Bool)) := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj baireDiagonal.{u}
  obtain ⟨n, g, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) c
  change baireTower.{u}.stageComparison (ULift.{u} Bool)
    (colimit.ι (baireTower.{u}.powersFunctor (ULift.{u} Bool)) n g) = baireDiagonal.{u} at hc
  let seq₀ : ℕ → ℕ := fun k ↦ if k = 0 then n else 0
  let seq₁ : ℕ → ℕ := fun k ↦ if k = 0 then n else if k = n + 1 then 1 else 0
  let x₀ := bairePointOfSeq.{u} seq₀
  let x₁ := bairePointOfSeq.{u} seq₁
  have hprefix : x₀.val n = x₁.val n := by
    funext i
    change ULift.up (seq₀ i.val) = ULift.up (seq₁ i.val)
    have hlt : i.val < n := i.isLt
    have hne : i.val ≠ n + 1 := by omega
    simp [seq₀, seq₁, hne]
  have hx₀ := congrArg (fun φ : C(baireTower.{u}.LimitSpace, ULift.{u} Bool) ↦ φ x₀) hc
  have hx₁ := congrArg (fun φ : C(baireTower.{u}.LimitSpace, ULift.{u} Bool) ↦ φ x₁) hc
  rw [baireTower.stageComparison_stage] at hx₀ hx₁
  have heq : baireDiagonal.{u} x₀ = baireDiagonal.{u} x₁ := by
    rw [← hx₀, ← hx₁, hprefix]
  have hval0 : (baireDiagonal.{u} x₀).down = true := by
    change decide (seq₀ (seq₀ 0 + 1) = 0) = true
    simp [seq₀]
  have hval1 : (baireDiagonal.{u} x₁).down = false := by
    change decide (seq₁ (seq₁ 0 + 1) = 0) = false
    simp [seq₁]
  have hcontra := congrArg ULift.down heq
  rw [hval0, hval1] at hcontra
  exact Bool.noConfusion hcontra

/-- The Baire Pro-space `Y ↦ colim_n Y^{Fin n → ULift ℕ}` in `ToposShape.proSpaces`. -/
@[expose] def baireProSpace : spaces.{u} ⟶ spaces.{u} :=
  baireTower.{u}.toDiscreteTower.toSpaces

/-- `baireProSpace` is a genuine Pro-space (`ToposShape.IsProSpace`). -/
theorem isProSpace_baireProSpace : ToposShape.IsProSpace baireProSpace.{u} :=
  baireTower.{u}.toDiscreteTower.isProSpace_toSpaces

/-- `baireProSpace` as an object of `ToposShape.proSpaces`. -/
@[expose] def baireProVertex : ToposShape.proSpaces.{u} _⦋0⦌ :=
  baireTower.{u}.toDiscreteTower.proVertex

/-- On `π₀` at `ULift Bool`, the canonical comparison from `baireProSpace` to continuous
`ULift Bool`-valued functions on Baire space is injective yet NOT surjective. -/
theorem bairePi0Comparison_injective_and_not_surjective_bool
    [TopologicalSpace (ULift.{u} Bool)] [DiscreteTopology (ULift.{u} Bool)] :
    let comp := baireTower.{u}.stageComparison (ULift.{u} Bool) ∘
      baireTower.{u}.toDiscreteTower.pi0DiscreteEquiv (ULift.{u} Bool)
    Function.Injective comp ∧ ¬ Function.Surjective comp := by
  refine ⟨(baireTower.{u}.stageComparison_injective _).comp (Equiv.injective _), fun hsurj ↦ ?_⟩
  apply not_surjective_baireStageComparison_bool.{u}
  intro f
  obtain ⟨c, hc⟩ := hsurj f
  exact ⟨baireTower.{u}.toDiscreteTower.pi0DiscreteEquiv (ULift.{u} Bool) c, hc⟩

/-! ### Section 5: Unconditional positive pro-finite-set boundary (no `Epi` assumption) -/

section ProfiniteUnconditional

variable {I : Type u} [SmallCategory I] [IsCofiltered I]
  {F : I ⥤ FintypeCat.{max u w}} (c : Cone (F ⋙ FintypeCat.toProfinite))

/-- Every point `y ∈ F.obj i` that lies in the image of every incoming morphism `F.map a` actually
lies in the image of the limiting projection `c.π.app i` (`@Yonoha`, `#3913#issuecomment-8045143144`). -/
theorem mem_range_proj_of_forall_mem_range_map (hc : IsLimit c) (i : I) (y : F.obj i)
    (hy : ∀ {j : I} (a : j ⟶ i), y ∈ Set.range (F.map a)) :
    y ∈ Set.range (c.π.app i) := by
  let fiberType (a : Over i) : Type (max u w) :=
    { x : FintypeCat.toProfinite.obj (F.obj a.left) // F.map a.hom x = y }
  have hFiberDisc (a : Over i) : DiscreteTopology (fiberType a) :=
    inferInstanceAs (DiscreteTopology (Subtype _))
  have hFiberFin (a : Over i) : Finite (fiberType a) := Subtype.finite
  let fiberDiagram : Over i ⥤ TopCat.{max u w} :=
    { obj := fun a ↦ TopCat.of (fiberType a)
      map := fun {a b} f ↦
        have := hFiberDisc a
        TopCat.ofHom
          ⟨fun x ↦ ⟨F.map f.left x.val, by
              have hcomp : F.map f.left ≫ F.map b.hom = F.map a.hom := by
                rw [← F.map_comp, Over.w f]
              exact (ConcreteCategory.congr_hom hcomp x.val).trans x.property⟩,
            continuous_of_discreteTopology⟩
      map_id := fun a ↦ by
        ext x; exact ConcreteCategory.congr_hom (F.map_id a.left) x.val
      map_comp := fun {a b d} f g ↦ by
        ext x
        exact ConcreteCategory.congr_hom (F.map_comp f.left g.left) x.val }
  have : ∀ a : Over i, Nonempty (fiberDiagram.obj a) := fun a ↦ by
    obtain ⟨x, hx⟩ := hy a.hom
    exact ⟨⟨x, hx⟩⟩
  have : ∀ a : Over i, CompactSpace (fiberDiagram.obj a) := fun a ↦ by
    have := hFiberFin a
    exact Finite.compactSpace
  have : ∀ a : Over i, T2Space (fiberDiagram.obj a) := fun a ↦ by
    have := hFiberDisc a
    infer_instance
  have : IsCofiltered (Over i) := IsCofiltered.over i
  obtain ⟨u⟩ := TopCat.nonempty_limitCone_of_compact_t2_cofiltered_system fiberDiagram
  let xStage (j : I) : F.obj j :=
    let k := IsCofiltered.min j i
    let fkj : k ⟶ j := IsCofiltered.minToLeft j i
    let fki : k ⟶ i := IsCofiltered.minToRight j i
    F.map fkj (u.val (Over.mk fki)).val
  have hxStage_eq : ∀ {j : I} (a : Over i) (g : a.left ⟶ j),
      F.map g (u.val a).val = xStage j := by
    intro j a g
    let k := IsCofiltered.min j i
    let fkj : k ⟶ j := IsCofiltered.minToLeft j i
    let fki : k ⟶ i := IsCofiltered.minToRight j i
    let m := IsCofiltered.min a.left k
    let ma : m ⟶ a.left := IsCofiltered.minToLeft a.left k
    let mk : m ⟶ k := IsCofiltered.minToRight a.left k
    let e₁ : m ⟶ j := ma ≫ g
    let e₂ : m ⟶ j := mk ≫ fkj
    let eqJ := IsCofiltered.eq e₁ e₂
    let pJ : eqJ ⟶ m := IsCofiltered.eqHom e₁ e₂
    have hpJ : pJ ≫ e₁ = pJ ≫ e₂ := IsCofiltered.eq_condition e₁ e₂
    let c₁ : eqJ ⟶ i := (pJ ≫ ma) ≫ a.hom
    let c₂ : eqJ ⟶ i := (pJ ≫ mk) ≫ fki
    let eqI := IsCofiltered.eq c₁ c₂
    let pI : eqI ⟶ eqJ := IsCofiltered.eqHom c₁ c₂
    have hpI : pI ≫ c₁ = pI ≫ c₂ := IsCofiltered.eq_condition c₁ c₂
    let objTop : Over i := Over.mk (pI ≫ c₁)
    let toA : objTop ⟶ a := Over.homMk (pI ≫ pJ ≫ ma) (by simp [objTop, c₁, Category.assoc])
    let toK : objTop ⟶ Over.mk fki :=
      Over.homMk (pI ≫ pJ ≫ mk) (by
        change (pI ≫ pJ ≫ mk) ≫ fki = pI ≫ c₁
        rw [Category.assoc]
        exact hpI.symm)
    have huA : F.map toA.left (u.val objTop).val = (u.val a).val :=
      congrArg Subtype.val (u.property toA)
    have huK : F.map toK.left (u.val objTop).val = (u.val (Over.mk fki)).val :=
      congrArg Subtype.val (u.property toK)
    have hcomp : toA.left ≫ g = toK.left ≫ fkj := by
      change (pI ≫ pJ ≫ ma) ≫ g = (pI ≫ pJ ≫ mk) ≫ fkj
      have h' : pI ≫ (pJ ≫ e₁) = pI ≫ (pJ ≫ e₂) := congrArg (pI ≫ ·) hpJ
      simpa only [e₁, e₂, Category.assoc] using h'
    calc F.map g (u.val a).val
        = F.map g (F.map toA.left (u.val objTop).val) := by rw [huA]
      _ = F.map (toA.left ≫ g) (u.val objTop).val :=
          (ConcreteCategory.congr_hom (F.map_comp toA.left g) _).symm
      _ = F.map (toK.left ≫ fkj) (u.val objTop).val := by rw [hcomp]
      _ = F.map fkj (F.map toK.left (u.val objTop).val) :=
          ConcreteCategory.congr_hom (F.map_comp toK.left fkj) _
      _ = xStage j := by rw [huK]
  let ptCone : Cone (F ⋙ FintypeCat.toProfinite) :=
    { pt := Profinite.of PUnit.{max u w + 1}
      π :=
        { app j := ConcreteCategory.ofHom ⟨fun _ ↦ xStage j, continuous_const⟩
          naturality {j₁ j₂} f := by
            ext _
            let k := IsCofiltered.min j₁ i
            let fkj : k ⟶ j₁ := IsCofiltered.minToLeft j₁ i
            let fki : k ⟶ i := IsCofiltered.minToRight j₁ i
            change xStage j₂ = F.map f (F.map fkj (u.val (Over.mk fki)).val)
            have hcomp : F.map (fkj ≫ f) (u.val (Over.mk fki)).val =
                F.map f (F.map fkj (u.val (Over.mk fki)).val) :=
              ConcreteCategory.congr_hom (F.map_comp fkj f) (u.val (Over.mk fki)).val
            rw [← hcomp]
            exact (hxStage_eq (Over.mk fki) (fkj ≫ f)).symm } }
  let xLim : c.pt := hc.lift ptCone PUnit.unit
  refine ⟨xLim, ?_⟩
  have hπi : c.π.app i xLim = xStage i :=
    ConcreteCategory.congr_hom (hc.fac ptCone i) PUnit.unit
  rw [hπi, ← hxStage_eq (Over.mk (𝟙 i)) (𝟙 i)]
  exact (u.val (Over.mk (𝟙 i))).property

/-- **Stable-image theorem for cofiltered diagrams of finite sets (`@Yonoha`, `#3913#issuecomment-8045143144`)**:
for any small nonempty cofiltered diagram `F : I ⥤ FintypeCat` and limiting cone `c` in `Profinite`,
at every stage `i` there exists a single incoming arrow `a : j ⟶ i` whose image equals the exact
image of the limiting projection `c.π.app i`. -/
theorem exists_map_range_eq_proj_range (hc : IsLimit c) (i : I) :
    ∃ (j : I) (a : j ⟶ i), Set.range (F.map a) = Set.range (c.π.app i) := by
  classical
  have : Finite (F.obj i) := (F.obj i).property
  have : Fintype (F.obj i) := Fintype.ofFinite (F.obj i)
  have hMiss : ∀ y : F.obj i, y ∉ Set.range (c.π.app i) →
      ∃ (j : I) (a : j ⟶ i), y ∉ Set.range (F.map a) := by
    intro y hy
    by_contra hall
    push Not at hall
    exact hy (mem_range_proj_of_forall_mem_range_map c hc i y fun a ↦ hall _ a)
  let bad : Finset (F.obj i) := Finset.univ.filter fun y ↦ y ∉ Set.range (c.π.app i)
  have hbad : ∀ S : Finset (F.obj i), (∀ y ∈ S, y ∉ Set.range (c.π.app i)) →
      ∃ (j : I) (a : j ⟶ i), ∀ y ∈ S, y ∉ Set.range (F.map a) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨i, 𝟙 i, fun _ hy ↦ absurd hy (Finset.notMem_empty _)⟩
    | @insert y₀ S' hy₀ ih =>
      intro hS
      obtain ⟨j₁, a₁, ha₁⟩ := hMiss y₀ (hS y₀ (Finset.mem_insert_self _ _))
      obtain ⟨j₂, a₂, ha₂⟩ := ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))
      let k := IsCofiltered.min j₁ j₂
      let f₁ : k ⟶ j₁ := IsCofiltered.minToLeft j₁ j₂
      let f₂ : k ⟶ j₂ := IsCofiltered.minToRight j₁ j₂
      let m := IsCofiltered.eq (f₁ ≫ a₁) (f₂ ≫ a₂)
      let p : m ⟶ k := IsCofiltered.eqHom (f₁ ≫ a₁) (f₂ ≫ a₂)
      have hp : p ≫ (f₁ ≫ a₁) = p ≫ (f₂ ≫ a₂) := IsCofiltered.eq_condition _ _
      refine ⟨m, p ≫ f₁ ≫ a₁, fun y hy hmem ↦ ?_⟩
      obtain ⟨x, rfl⟩ := hmem
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · apply ha₁
        refine ⟨F.map (p ≫ f₁) x, ?_⟩
        have hcomp : F.map ((p ≫ f₁) ≫ a₁) x = F.map a₁ (F.map (p ≫ f₁) x) :=
          ConcreteCategory.congr_hom (F.map_comp (p ≫ f₁) a₁) x
        rw [← hcomp, Category.assoc]
      · apply ha₂ _ hy'
        refine ⟨F.map (p ≫ f₂) x, ?_⟩
        have hcomp : F.map ((p ≫ f₂) ≫ a₂) x = F.map a₂ (F.map (p ≫ f₂) x) :=
          ConcreteCategory.congr_hom (F.map_comp (p ≫ f₂) a₂) x
        rw [← hcomp, Category.assoc, ← hp]
  obtain ⟨j, a, ha⟩ := hbad bad (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  refine ⟨j, a, Set.Subset.antisymm (fun y hy ↦ ?_) (fun y ⟨x, hx⟩ ↦ ?_)⟩
  · by_contra hnot
    exact ha y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnot⟩) hy
  · refine ⟨c.π.app j x, ?_⟩
    have hw := ConcreteCategory.congr_hom (c.w a) x
    exact hw.trans hx

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] uliftCategory in
/-- **Unconditional initiality of `Profinite.Extend.functor` (`@Yonoha`, `#3913#issuecomment-8045143144`)**:
removes the `[∀ i, Epi (c.π.app i)]` assumption from pinned Mathlib's `Profinite.Extend.functor_initial`. -/
theorem profinite_extend_functor_initial_unconditional (hc : IsLimit c) :
    Functor.Initial (Profinite.Extend.functor c) := by
  let e : I ≌ ULiftHom.{w} (ULift.{w} I) := ULiftHomULiftCategory.equiv _
  suffices (e.inverse ⋙ Profinite.Extend.functor c).Initial from
    Functor.initial_of_equivalence_comp e.inverse (Profinite.Extend.functor c)
  rw [Functor.initial_iff_of_isCofiltered (F := e.inverse ⋙ Profinite.Extend.functor c)]
  constructor
  · intro ⟨_, X, (f : c.pt ⟶ _)⟩
    obtain ⟨i, g, h⟩ := Profinite.exists_hom c hc f
    exact ⟨⟨i⟩, ⟨StructuredArrow.homMk g h.symm⟩⟩
  · intro ⟨_, X, (f : c.pt ⟶ _)⟩ ⟨i⟩ ⟨_, (s : F.obj i ⟶ X), (w : f = c.π.app i ≫ _)⟩
      ⟨_, (s' : F.obj i ⟶ X), (w' : f = c.π.app i ≫ _)⟩
    simp only [StructuredArrow.hom_eq_iff, StructuredArrow.comp_right]
    obtain ⟨j, a, ha⟩ := exists_map_range_eq_proj_range c hc i
    refine ⟨⟨j⟩, e.functor.map a, ?_⟩
    change F.map a ≫ s = F.map a ≫ s'
    ext x
    have hmem : F.map a x ∈ Set.range (c.π.app i) := ha ▸ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hmem
    have h1 := ConcreteCategory.congr_hom (w.symm.trans w') z
    change s (c.π.app i z) = s' (c.π.app i z) at h1
    rwa [hz] at h1

/-- **Unconditional finality of `Profinite.Extend.functorOp`**: removes `[∀ i, Epi (c.π.app i)]`
from pinned Mathlib's `Profinite.Extend.functorOp_final`. -/
theorem profinite_extend_functorOp_final_unconditional (hc : IsLimit c) :
    Functor.Final (Profinite.Extend.functorOp c) := by
  have := profinite_extend_functor_initial_unconditional c hc
  have : (StructuredArrow.toCostructuredArrow FintypeCat.toProfinite c.pt).IsEquivalence :=
    (inferInstance : (structuredArrowOpEquivalence _ _).functor.IsEquivalence)
  exact Functor.final_comp (Profinite.Extend.functor c).op _

/-- The stage-hom functor `i ↦ (F.obj i → T)` for a discrete type `T`. -/
@[expose] def profiniteStagePowers (F : I ⥤ FintypeCat.{max u w}) (T : Type (max u w)) :
    Iᵒᵖ ⥤ Type (max u w) where
  obj i := F.obj i.unop → T
  map {i j} f := ↾fun g x ↦ g (F.map f.unop x)
  map_id i := by ext g x; exact congrArg g (ConcreteCategory.congr_hom (F.map_id i.unop) x)
  map_comp {i j k} f g := by
    ext h x; exact congrArg h (ConcreteCategory.congr_hom (F.map_comp g.unop f.unop) x)

private def profiniteStageComparisonCocone (T : Type (max u w))
    [TopologicalSpace T] [DiscreteTopology T] :
    Cocone (profiniteStagePowers F T) where
  pt := C(c.pt, T)
  ι :=
    { app i := ↾fun g ↦
        haveI : DiscreteTopology (FintypeCat.toProfinite.obj (F.obj i.unop)) := ⟨rfl⟩
        let g' : FintypeCat.toProfinite.obj (F.obj i.unop) → T := g
        ⟨g' ∘ c.π.app i.unop,
          continuous_of_discreteTopology.comp (c.π.app i.unop).hom.hom.continuous⟩
      naturality {i j} f := by
        apply ConcreteCategory.hom_ext
        intro g
        apply ContinuousMap.ext
        intro x
        have hw := ConcreteCategory.congr_hom (c.w f.unop) x
        exact congrArg g hw }

/-- Canonical stage-to-continuous comparison `colimit (profiniteStagePowers F T) → C(c.pt, T)`
for any discrete space `T` (including empty `T`). -/
def profiniteStageComparison (T : Type (max u w))
    [TopologicalSpace T] [DiscreteTopology T] :
    colimit (profiniteStagePowers F T) → C(c.pt, T) :=
  colimit.desc (profiniteStagePowers F T) (profiniteStageComparisonCocone c T)

set_option backward.isDefEq.respectTransparency false in
/-- **Unconditional positive pro-finite comparison (`@Yonoha`, `#3913#issuecomment-8045143144`)**:
for ANY small nonempty cofiltered diagram `F : I ⥤ FintypeCat` (with NO surjectivity / `Epi`
assumption!) and EVERY discrete space `T` (including empty `T`), `profiniteStageComparison c T`
is a bijection. -/
theorem profiniteStageComparison_bijective (hc : IsLimit c) (T : Type (max u w))
    [TopologicalSpace T] [DiscreteTopology T] :
    Function.Bijective (profiniteStageComparison c T) := by
  classical
  constructor
  · intro a b hab
    obtain ⟨i, g, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) a
    obtain ⟨j, h, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) b
    change profiniteStageComparison c T (colimit.ι (profiniteStagePowers F T) i g) =
      profiniteStageComparison c T (colimit.ι (profiniteStagePowers F T) j h) at hab
    change colimit.ι (profiniteStagePowers F T) i g = colimit.ι (profiniteStagePowers F T) j h
    let k := IsCofiltered.min i.unop j.unop
    let ki : k ⟶ i.unop := IsCofiltered.minToLeft i.unop j.unop
    let kj : k ⟶ j.unop := IsCofiltered.minToRight i.unop j.unop
    obtain ⟨m, a, ha⟩ := exists_map_range_eq_proj_range c hc k
    refine (Types.FilteredColimit.colimit_eq_iff (profiniteStagePowers F T)).2
      ⟨op m, (a ≫ ki).op, (a ≫ kj).op, ?_⟩
    funext x
    have hmem : F.map a x ∈ Set.range (c.π.app k) := ha ▸ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hmem
    have hEq := congrArg (fun φ : C(c.pt, T) ↦ φ z) hab
    have hL : profiniteStageComparison c T (colimit.ι (profiniteStagePowers F T) i g) z =
        g (c.π.app i.unop z) := by
      have h0 : profiniteStageComparison c T (colimit.ι (profiniteStagePowers F T) i g) =
          (profiniteStageComparisonCocone c T).ι.app i g :=
        colimit.ι_desc_apply (profiniteStageComparisonCocone c T) i g
      exact congrArg (fun φ : C(c.pt, T) ↦ φ z) h0
    have hR : profiniteStageComparison c T (colimit.ι (profiniteStagePowers F T) j h) z =
        h (c.π.app j.unop z) := by
      have h0 : profiniteStageComparison c T (colimit.ι (profiniteStagePowers F T) j h) =
          (profiniteStageComparisonCocone c T).ι.app j h :=
        colimit.ι_desc_apply (profiniteStageComparisonCocone c T) j h
      exact congrArg (fun φ : C(c.pt, T) ↦ φ z) h0
    rw [hL, hR] at hEq
    have hwi : F.map ki (c.π.app k z) = c.π.app i.unop z :=
      ConcreteCategory.congr_hom (c.w ki) z
    have hwj : F.map kj (c.π.app k z) = c.π.app j.unop z :=
      ConcreteCategory.congr_hom (c.w kj) z
    have hci : F.map (a ≫ ki) x = F.map ki (F.map a x) :=
      ConcreteCategory.congr_hom (F.map_comp a ki) x
    have hcj : F.map (a ≫ kj) x = F.map kj (F.map a x) :=
      ConcreteCategory.congr_hom (F.map_comp a kj) x
    change g (F.map (a ≫ ki) x) = h (F.map (a ≫ kj) x)
    rw [hci, hcj, ← hz, hwi, hwj]
    exact hEq
  · intro f
    have hcomp : IsCompact (Set.range f) := isCompact_range f.continuous
    have hfin : (Set.range f).Finite := hcomp.finite_of_discrete
    have : Fintype (Set.range f) := hfin.fintype
    let X : FintypeCat.{max u w} := FintypeCat.of (Set.range f)
    have : DiscreteTopology (FintypeCat.toProfinite.obj X) := ⟨rfl⟩
    let fX : c.pt ⟶ FintypeCat.toProfinite.obj X :=
      ConcreteCategory.ofHom ⟨fun z ↦ ⟨f z, ⟨z, rfl⟩⟩, by
        rw [continuous_def]
        intro S _
        have hpre : (fun z : c.pt ↦ (⟨f z, ⟨z, rfl⟩⟩ : Set.range f)) ⁻¹' S =
            f ⁻¹' (Subtype.val '' S) := by
          ext z; simp
        rw [hpre]
        exact (isOpen_discrete _).preimage f.continuous⟩
    obtain ⟨i, g, hg⟩ := Profinite.exists_hom c hc fX
    refine ⟨colimit.ι (profiniteStagePowers F T) (op i) (fun y ↦ (g y).val), ?_⟩
    apply ContinuousMap.ext
    intro z
    have h1 : profiniteStageComparison c T
        (colimit.ι (profiniteStagePowers F T) (op i) (fun y ↦ (g y).val)) z =
        (g (c.π.app i z)).val := by
      have h0 : profiniteStageComparison c T
          (colimit.ι (profiniteStagePowers F T) (op i) (fun y ↦ (g y).val)) =
          (profiniteStageComparisonCocone c T).ι.app (op i) (fun y ↦ (g y).val) :=
        colimit.ι_desc_apply (profiniteStageComparisonCocone c T) (op i) _
      exact congrArg (fun φ : C(c.pt, T) ↦ φ z) h0
    rw [h1]
    have h2 := congrArg Subtype.val (ConcreteCategory.congr_hom hg z)
    exact h2.symm

end ProfiniteUnconditional

/-! #### Non-surjective finite moving fixture (`FiniteDeadStage`, `@Yonoha`, `#3913#issuecomment-8045143144`) -/

/-- Idempotent collapse `none ↦ some false`, `some b ↦ some b` on `Option Bool`. -/
@[expose] def deadStageCollapse : Option Bool → Option Bool :=
  fun x ↦ Option.elim x (some false) some

/-- The non-surjective finite-stage tower `D_n = ULift (Option Bool)` with every strict bonding map
equal to `deadStageCollapse` (`@Yonoha`, `#3913#issuecomment-8045143144`). -/
@[expose] def finiteDeadStageTower : DiscreteTower.{u} where
  obj _ := ULift.{u} (Option Bool)
  bond _ x := ULift.up (deadStageCollapse x.down)

theorem finiteDeadStage_bond_not_surjective (n : ℕ) :
    ¬ Function.Surjective (finiteDeadStageTower.{u}.bond n) := by
  intro h
  obtain ⟨⟨_ | b⟩, hb⟩ := h (ULift.up none) <;>
    (dsimp [finiteDeadStageTower, deadStageCollapse] at hb; cases hb)

/-- The finite dead-stage diagram in `FintypeCat.{u}` (for applying the unconditional pro-finite
theorem when every strict bond and limiting projection fails surjectivity). -/
@[expose] def finiteDeadStageFintype : ℕᵒᵖ ⥤ FintypeCat.{u} where
  obj _ := FintypeCat.of (ULift.{u} (Option Bool))
  map {m n} f := FintypeCat.homMk (X := FintypeCat.of (ULift.{u} (Option Bool)))
    (Y := FintypeCat.of (ULift.{u} (Option Bool)))
    (finiteDeadStageTower.{u}.iterBond (leOfHom f.unop))
  map_id n := by
    apply ConcreteCategory.hom_ext; intro x
    exact finiteDeadStageTower.{u}.iterBond_refl n.unop x
  map_comp {l m n} f g := by
    apply ConcreteCategory.hom_ext; intro x
    exact finiteDeadStageTower.{u}.iterBond_comp (leOfHom g.unop) (leOfHom f.unop) x

/-- Every limiting projection of `finiteDeadStageFintype` fails surjectivity, yet the unconditional
pro-finite stage comparison is a bijection for every discrete space `T` (including empty `T`). -/
theorem finiteDeadStage_proj_not_surjective_and_comparison_bijective
    (c : Cone (finiteDeadStageFintype.{u} ⋙ FintypeCat.toProfinite)) (hc : IsLimit c) :
    (∀ n : ℕ, ¬ Function.Surjective (c.π.app (op n))) ∧
    (∀ (T : Type u) [TopologicalSpace T] [DiscreteTopology T],
      Function.Bijective (profiniteStageComparison c T)) := by
  refine ⟨fun n hsurj ↦ ?_, fun T _ _ ↦ profiniteStageComparison_bijective c hc T⟩
  obtain ⟨z, hz⟩ := hsurj (ULift.up none)
  have hw : finiteDeadStageTower.{u}.iterBond (Nat.le_succ n) (c.π.app (op (n + 1)) z) =
      c.π.app (op n) z :=
    ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ n)).op) z
  rw [hz, DiscreteTower.iterBond_step] at hw
  rcases h : (c.π.app (op (n + 1)) z : ULift.{u} (Option Bool)) with ⟨_ | b⟩ <;>
    (rw [h] at hw; dsimp [finiteDeadStageTower, deadStageCollapse] at hw; cases hw)

end

end ProSpaceShapeCounitFailureComplete

end HigherToposTheory
