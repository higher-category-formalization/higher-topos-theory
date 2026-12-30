module

public import HigherToposTheory.Chapter1.EnrichedDiagramFree
public import HigherToposTheory.Chapter1.EnrichedSmallObjectObstruction
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedSmallObject
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.SingleObj

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff

/-!
# Sharp tensor-closure repair for the enriched small-object argument

[HTT Remark A.1.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=809)
(April 9, 2017, printed p. 791, PDF p. 809) asserts without additional
hypotheses that when a presentable category `C` is enriched, tensored, and
cotensored over a presentable monoidal category `V`, the small-object
factorization of
[HTT Proposition A.1.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=808)
can be chosen to be a `V`-enriched functor.

As recorded in Hub #3427 (opened by `@ochachacha`,
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3427)
and formalized in `HigherToposTheory.Chapter1.EnrichedSmallObjectObstruction`
(Hub #3428), the unqualified printed claim fails already on the self-enriched
four-element Boolean square. The `refuted` ledger status for the printed
assertion in `A.1.2.6` is preserved unchanged.

This module formalizes the sharp repair criteria contributed by `@Yonoha` on
Hub #3427, connecting them directly to the mounted `EnrichedTensors`,
`EnrichedCotensors`, `WeakSaturationMinimality`, and
`Enriched.FunctorCategory` APIs:

1. **General tensor-closure criterion** (prior art: Emily Riehl,
   *Categorical Homotopy Theory*, Theorem 13.2.1, PDF pp. 193–194,
   https://emilyriehl.github.io/files/cathtpy.pdf#page=193, and Proposition
   13.4.2, PDF p. 199, https://emilyriehl.github.io/files/cathtpy.pdf#page=199;
   non-algebraic endpoint-natural formulation and weighted-compactness analysis
   adapted from `@Yonoha`'s comment
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3427#issuecomment-8026579602):
   For a small generating family `I` in a locally presentable `V`-enriched,
   tensored, and cotensored category `C` with `R = I.rlp` and
   `L = weakSaturation I = I.rlp.llp`, the following are equivalent:
   - `(1)` Existence of an endpoint-preserving `V`-enriched functorial
     factorization `F : EnrichedFunctor V (Fin 2 ⥤ C) (Fin 3 ⥤ C)` of `(L, R)`.
   - `(2)` For every `ℓ ∈ L` and `r ∈ R`, the canonical enriched lifting
     comparison `(B_ℓ ⟶[V] X_r) ⟶ Sq(ℓ, r)` is a split epimorphism in `V`.
   - `(3)` `L` is closed under tensoring by all objects `W : V`, equivalently
     `W ⊙ i ∈ L` for every generator `i ∈ I` and every `W : V`.

2. **Boolean powerset family sharp criterion** (adapted from `@Yonoha`'s comment
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3427#issuecomment-7946069499):
   In the self-enriched subset category of `Ω` with generators `∅ ⟶ g` for
   `g ∈ G` and `d(B) = ⋃ {g ∈ G | g ⊆ B}`, ordinary RLP of `M ⊆ B` is
   `d(B) ⊆ M`, every admissible ordinary factorization of `A ⊆ B` has forced
   middle `A ∪ d(B)`, and enriched functorial factorization exists iff
   `∀ B, d(B) = B ∩ d(univ)` iff every supported singleton belongs to `G`.
   On `Ω = Bool`, `G = {{false}}` succeeds (despite `G` itself not containing
   `∅`) whereas `G' = {{false}, univ}` fails on the `{true}`-weighted
   comparison.

3. **Weighted compactness for `κ`-filtered colimit preservation & `ℤ`-Set rank
   control** (adapted from `@Yonoha`'s comment
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3427#issuecomment-8026579602):
   - When `V` has a strong generator `G` of `κ`-presentable objects and every
     tensored generator endpoint `A_i ⊙ g` and `B_i ⊙ g` (`g ∈ G`) is
     `κ`-presentable in `C`, the weighted square functor `Sq(φ_i, -)`, the
     one-step weighted attachment, and the underlying ordinary functor of
     `weightedEnrichedFactorizationFunctor` all preserve `κ`-filtered colimits
     (`Functor.IsCardinalAccessible κ`). When both `V` and `C` are locally
     presentable, such an accessible regular cardinal `κ` always exists.
   - As a sharp negative control on the rank `κ`, in the self-enriched category
     `ZSet = SingleObj (Multiplicative ℤ) ⥤ Type 0` with generators
     `∅ ⟶ ℤ_reg` and `ℤ_reg ⨿ ℤ_reg ⟶ ℤ_reg`, every generator endpoint is
     `ℵ₀`-presentable and `L = all` (`R = iso`) is tensor-closed, yet
     `ℤ_reg ⊗ ℤ_reg` is NOT `ℵ₀`-presentable and `[ℤ_reg, -]` as well as the
     weighted attachment `ℤ_reg ⊗ [ℤ_reg, -]` fail to preserve the `ℵ₀`-filtered
     colimit `colim_n Fin (n + 1) = ℕ` (witnessed by the unbounded function
     `k ↦ k.natAbs`). Moreover (following the mathematical roadmap of
     `@u9lyfish` on Hub #4742,
     https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4742),
     evaluating the actual first weighted step on the arrows `∅ ⟶ Z` gives
     first weight `[ℤ_reg, Z]` (naturally in `Z`) and initial fold-generator
     weight, making the first weighted cell an isomorphism and identifying the
     actual first weighted step naturally in `Z` with evaluation
     `ℤ_reg ⊗ [ℤ_reg, Z] ⟶ Z` over `𝟙 Z`; hence the actual first weighted-step
     arrow endofunctor fails to preserve `colim_n (∅ ⟶ Fin (n + 1)) = (∅ ⟶ ℕ)`,
     whereas the trivial enriched factorization `f = f ≫ 𝟙` preserves all
     colimits.

4. **Direct comparison with mounted Book #1873** (`HigherToposTheory.EnrichedSmallObject`,
   in `Chapter3/EnrichedModel/EnrichedArrows.lean` and `EnrichedSmallObject.lean`;
   roadmap from `@u9lyfish` on Hub #4742):
   On the common hypotheses (`V` braided monoidal closed with `HasInitial V`,
   tensor preserving initial objects, and `HasLimitsOfSize.{0, 0} V`; `D`
   `V`-enriched with `EnrichedTensors V D` and pointwise colimits/evaluation
   preservation), `enrichedSquareHomIsoSquareWeight`, `weightedStepObjIsoAttached`,
   and `weightedStepObjIsoWeightedSuccessor` identify the weighted square
   objects (preserving both projections and cell maps), the evaluated weighted
   pushout (preserving each cell, the incoming map, and the target map,
   naturally in the arrow), and the evaluated `weightedSuccessor` stages
   pointwise over the target. Consequently, the same `ℤ`-Set filtered-colimit
   test fails for the mounted Book #1873 one-step attachment as well.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.Enriched.FunctorCategory
open CategoryTheory.SmallObject Opposite

namespace HigherToposTheory.EnrichedSmallObjectRepair

universe u v a h w

/-! ### Section 1: Enriched square Hom objects, ends over `Fin 2`/`Fin 3`, and tensor transposition -/

section SquareHom

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory V C]

/-- The single non-identity morphism of a diagram `Fin 2 ⥤ C`. -/
abbrev arrowHom (f : Fin 2 ⥤ C) : f.obj 0 ⟶ f.obj 1 :=
  f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))

/-- The left factor `0 ⟶ 1` of a composable pair `Fin 3 ⥤ C`. -/
abbrev leftFactor (d : Fin 3 ⥤ C) : d.obj 0 ⟶ d.obj 1 :=
  d.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))

/-- The right factor `1 ⟶ 2` of a composable pair `Fin 3 ⥤ C`. -/
abbrev rightFactor (d : Fin 3 ⥤ C) : d.obj 1 ⟶ d.obj 2 :=
  d.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))

/-- The composite morphism `0 ⟶ 2` of a composable pair `Fin 3 ⥤ C`. -/
abbrev compositeFactor (d : Fin 3 ⥤ C) : d.obj 0 ⟶ d.obj 2 :=
  d.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))

/-- View a morphism `f : A ⟶ B` as a diagram `Fin 2 ⥤ C`. -/
def arrowOfHom {A B : C} (f : A ⟶ B) : Fin 2 ⥤ C :=
  ComposableArrows.mk₁ f

@[simp]
theorem arrowOfHom_obj_zero {A B : C} (f : A ⟶ B) : (arrowOfHom f).obj 0 = A := rfl

@[simp]
theorem arrowOfHom_obj_one {A B : C} (f : A ⟶ B) : (arrowOfHom f).obj 1 = B := rfl

@[simp]
theorem arrowHom_arrowOfHom {A B : C} (f : A ⟶ B) : arrowHom (arrowOfHom f) = f := by
  change (ComposableArrows.mk₁ f).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f
  simp [ComposableArrows.mk₁]

/-- View a composable pair `l : A ⟶ E`, `r : E ⟶ B` as a diagram `Fin 3 ⥤ C`. -/
def pairOfHoms {A E B : C} (l : A ⟶ E) (r : E ⟶ B) : Fin 3 ⥤ C :=
  ComposableArrows.mk₂ l r

@[simp]
theorem pairOfHoms_obj_zero {A E B : C} (l : A ⟶ E) (r : E ⟶ B) :
    (pairOfHoms l r).obj 0 = A := rfl

@[simp]
theorem pairOfHoms_obj_one {A E B : C} (l : A ⟶ E) (r : E ⟶ B) :
    (pairOfHoms l r).obj 1 = E := rfl

@[simp]
theorem pairOfHoms_obj_two {A E B : C} (l : A ⟶ E) (r : E ⟶ B) :
    (pairOfHoms l r).obj 2 = B := rfl

@[simp]
theorem leftFactor_pairOfHoms {A E B : C} (l : A ⟶ E) (r : E ⟶ B) :
    leftFactor (pairOfHoms l r) = l := by
  change (ComposableArrows.mk₂ l r).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = l
  simp [ComposableArrows.mk₂]

@[simp]
theorem rightFactor_pairOfHoms {A E B : C} (l : A ⟶ E) (r : E ⟶ B) :
    rightFactor (pairOfHoms l r) = r := by
  change (ComposableArrows.mk₂ l r).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = r
  simp [ComposableArrows.mk₂]

@[simp]
theorem compositeFactor_pairOfHoms {A E B : C} (l : A ⟶ E) (r : E ⟶ B) :
    compositeFactor (pairOfHoms l r) = l ≫ r := by
  have hcomp : (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ (homOfLE (by decide : (1 : Fin 3) ≤ 2)) := rfl
  rw [compositeFactor, hcomp, Functor.map_comp]
  exact congrArg₂ (· ≫ ·) (leftFactor_pairOfHoms l r) (rightFactor_pairOfHoms l r)

/-- The enriched Hom object of squares `Sq(ℓ, r) = [A, X] ×_{[A, Z]} [B, Z]`
between two arrows `ℓ : A ⟶ B` and `r : X ⟶ Z`. -/
def enrichedSquareHom {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] : V :=
  pullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)

/-- The source-component projection `Sq(ℓ, r) ⟶ [A, X]`. -/
def enrichedSquareFst {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] :
    enrichedSquareHom V ℓ r ⟶ (A ⟶[V] X) :=
  pullback.fst (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)

/-- The target-component projection `Sq(ℓ, r) ⟶ [B, Z]`. -/
def enrichedSquareSnd {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] :
    enrichedSquareHom V ℓ r ⟶ (B ⟶[V] Z) :=
  pullback.snd (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)

@[reassoc]
theorem enrichedSquareHom_condition {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] :
    enrichedSquareFst V ℓ r ≫ eHomWhiskerLeft V A r =
      enrichedSquareSnd V ℓ r ≫ eHomWhiskerRight V ℓ Z :=
  pullback.condition

/-- Lift a compatible pair of maps `(u, v)` into the enriched square Hom object `Sq(ℓ, r)`. -/
def enrichedSquareLift {A B X Z : C} {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    {W : V} (u : W ⟶ (A ⟶[V] X)) (v : W ⟶ (B ⟶[V] Z))
    (h : u ≫ eHomWhiskerLeft V A r = v ≫ eHomWhiskerRight V ℓ Z) :
    W ⟶ enrichedSquareHom V ℓ r :=
  pullback.lift u v h

@[reassoc (attr := simp)]
theorem enrichedSquareLift_fst {A B X Z : C} {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    {W : V} (u : W ⟶ (A ⟶[V] X)) (v : W ⟶ (B ⟶[V] Z))
    (h : u ≫ eHomWhiskerLeft V A r = v ≫ eHomWhiskerRight V ℓ Z) :
    enrichedSquareLift V u v h ≫ enrichedSquareFst V ℓ r = u :=
  pullback.lift_fst u v h

@[reassoc (attr := simp)]
theorem enrichedSquareLift_snd {A B X Z : C} {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    {W : V} (u : W ⟶ (A ⟶[V] X)) (v : W ⟶ (B ⟶[V] Z))
    (h : u ≫ eHomWhiskerLeft V A r = v ≫ eHomWhiskerRight V ℓ Z) :
    enrichedSquareLift V u v h ≫ enrichedSquareSnd V ℓ r = v :=
  pullback.lift_snd u v h

theorem enrichedSquareHom_ext {A B X Z : C} {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    {W : V} {x y : W ⟶ enrichedSquareHom V ℓ r}
    (h₁ : x ≫ enrichedSquareFst V ℓ r = y ≫ enrichedSquareFst V ℓ r)
    (h₂ : x ≫ enrichedSquareSnd V ℓ r = y ≫ enrichedSquareSnd V ℓ r) : x = y :=
  pullback.hom_ext h₁ h₂

/-- The canonical enriched lifting comparison map `[B, X] ⟶ Sq(ℓ, r)` induced
by precomposition with `ℓ` and postcomposition with `r`. -/
def enrichedLiftingComparison {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] :
    (B ⟶[V] X) ⟶ enrichedSquareHom V ℓ r :=
  enrichedSquareLift V (eHomWhiskerRight V ℓ X) (eHomWhiskerLeft V B r)
    (eHom_whisker_exchange V ℓ r).symm

@[reassoc (attr := simp)]
theorem enrichedLiftingComparison_fst {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] :
    enrichedLiftingComparison V ℓ r ≫ enrichedSquareFst V ℓ r = eHomWhiskerRight V ℓ X :=
  enrichedSquareLift_fst V _ _ _

@[reassoc (attr := simp)]
theorem enrichedLiftingComparison_snd {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] :
    enrichedLiftingComparison V ℓ r ≫ enrichedSquareSnd V ℓ r = eHomWhiskerLeft V B r :=
  enrichedSquareLift_snd V _ _ _

/-- Pullbacks in `V` suffice to construct the end defining `enrichedHom V f g`
for diagrams `f g : Fin 2 ⥤ C`. -/
def wedgeFin2 (f g : Fin 2 ⥤ C)
    [HasPullback (eHomWhiskerLeft V (f.obj 0) (arrowHom g))
      (eHomWhiskerRight V (arrowHom f) (g.obj 1))] :
    Wedge (Enriched.FunctorCategory.diagram V f g) :=
  Wedge.mk (enrichedSquareHom V (arrowHom f) (arrowHom g))
    (fun i ↦ match i with
      | ⟨0, _⟩ => enrichedSquareFst V (arrowHom f) (arrowHom g)
      | ⟨1, _⟩ => enrichedSquareSnd V (arrowHom f) (arrowHom g))
    (fun i j u ↦ by
      fin_cases i <;> fin_cases j
      · change enrichedSquareFst V (arrowHom f) (arrowHom g) ≫
            eHomWhiskerLeft V (f.obj 0) (g.map (𝟙 0)) =
          enrichedSquareFst V (arrowHom f) (arrowHom g) ≫
            eHomWhiskerRight V (f.map (𝟙 0)) (g.obj 0)
        simp
      · exact enrichedSquareHom_condition V (arrowHom f) (arrowHom g)
      · exact (Nat.not_succ_le_zero 0 (leOfHom u)).elim
      · change enrichedSquareSnd V (arrowHom f) (arrowHom g) ≫
            eHomWhiskerLeft V (f.obj 1) (g.map (𝟙 1)) =
          enrichedSquareSnd V (arrowHom f) (arrowHom g) ≫
            eHomWhiskerRight V (f.map (𝟙 1)) (g.obj 1)
        simp)

/-- The pullback `enrichedSquareHom` is a limit wedge for `Fin 2`-diagrams. -/
def isLimitWedgeFin2 (f g : Fin 2 ⥤ C)
    [HasPullback (eHomWhiskerLeft V (f.obj 0) (arrowHom g))
      (eHomWhiskerRight V (arrowHom f) (g.obj 1))] :
    IsLimit (wedgeFin2 V f g) :=
  Multifork.IsLimit.mk _
    (fun s ↦ enrichedSquareLift V (s.ι (0 : Fin 2)) (s.ι (1 : Fin 2))
      (Wedge.condition s (homOfLE (by decide : (0 : Fin 2) ≤ 1))))
    (fun s (i : Fin 2) ↦ by
      fin_cases i
      · exact enrichedSquareLift_fst V _ _ _
      · exact enrichedSquareLift_snd V _ _ _)
    (fun s m hm ↦ enrichedSquareHom_ext V
      (by rw [enrichedSquareLift_fst]; exact hm (0 : Fin 2))
      (by rw [enrichedSquareLift_snd]; exact hm (1 : Fin 2)))

/-- Pullbacks in `V` provide `HasEnrichedHom V f g` for all `f g : Fin 2 ⥤ C`. -/
theorem hasEnrichedHom_fin2 [HasPullbacks V] (f g : Fin 2 ⥤ C) :
    HasEnrichedHom V f g :=
  ⟨⟨⟨wedgeFin2 V f g, isLimitWedgeFin2 V f g⟩⟩⟩

/-- Canonical isomorphism identifying `Sq(arrowHom f, arrowHom g)` with the
actual enriched Hom object `enrichedHom V f g` of `Fin 2 ⥤ C`. -/
def enrichedSquareHomIsoFunctorHom (f g : Fin 2 ⥤ C)
    [HasEnrichedHom V f g]
    [HasPullback (eHomWhiskerLeft V (f.obj 0) (arrowHom g))
      (eHomWhiskerRight V (arrowHom f) (g.obj 1))] :
    enrichedSquareHom V (arrowHom f) (arrowHom g) ≅ enrichedHom V f g :=
  IsLimit.conePointUniqueUpToIso (isLimitWedgeFin2 V f g) (limit.isLimit _)

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoFunctorHom_hom_π_zero (f g : Fin 2 ⥤ C)
    [HasEnrichedHom V f g]
    [HasPullback (eHomWhiskerLeft V (f.obj 0) (arrowHom g))
      (eHomWhiskerRight V (arrowHom f) (g.obj 1))] :
    (enrichedSquareHomIsoFunctorHom V f g).hom ≫ enrichedHomπ V f g 0 =
      enrichedSquareFst V (arrowHom f) (arrowHom g) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitWedgeFin2 V f g) (limit.isLimit _)
    (WalkingMulticospan.left (0 : Fin 2))

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoFunctorHom_hom_π_one (f g : Fin 2 ⥤ C)
    [HasEnrichedHom V f g]
    [HasPullback (eHomWhiskerLeft V (f.obj 0) (arrowHom g))
      (eHomWhiskerRight V (arrowHom f) (g.obj 1))] :
    (enrichedSquareHomIsoFunctorHom V f g).hom ≫ enrichedHomπ V f g 1 =
      enrichedSquareSnd V (arrowHom f) (arrowHom g) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (isLimitWedgeFin2 V f g) (limit.isLimit _)
    (WalkingMulticospan.left (1 : Fin 2))

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoFunctorHom_inv_fst (f g : Fin 2 ⥤ C)
    [HasEnrichedHom V f g]
    [HasPullback (eHomWhiskerLeft V (f.obj 0) (arrowHom g))
      (eHomWhiskerRight V (arrowHom f) (g.obj 1))] :
    (enrichedSquareHomIsoFunctorHom V f g).inv ≫ enrichedSquareFst V (arrowHom f) (arrowHom g) =
      enrichedHomπ V f g 0 :=
  IsLimit.conePointUniqueUpToIso_inv_comp (isLimitWedgeFin2 V f g) (limit.isLimit _)
    (WalkingMulticospan.left (0 : Fin 2))

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoFunctorHom_inv_snd (f g : Fin 2 ⥤ C)
    [HasEnrichedHom V f g]
    [HasPullback (eHomWhiskerLeft V (f.obj 0) (arrowHom g))
      (eHomWhiskerRight V (arrowHom f) (g.obj 1))] :
    (enrichedSquareHomIsoFunctorHom V f g).inv ≫ enrichedSquareSnd V (arrowHom f) (arrowHom g) =
      enrichedHomπ V f g 1 :=
  IsLimit.conePointUniqueUpToIso_inv_comp (isLimitWedgeFin2 V f g) (limit.isLimit _)
    (WalkingMulticospan.left (1 : Fin 2))

/-- Pullbacks in `V` also construct the end defining `enrichedHom V d₁ d₂` for
composable-pair diagrams `d₁ d₂ : Fin 3 ⥤ C`, as a fiber product of two squares. -/
theorem hasEnrichedHom_fin3 [HasPullbacks V] (d₁ d₂ : Fin 3 ⥤ C) :
    HasEnrichedHom V d₁ d₂ := by
  let P := pullback (enrichedSquareSnd V (leftFactor d₁) (leftFactor d₂))
    (enrichedSquareFst V (rightFactor d₁) (rightFactor d₂))
  let p₀ : P ⟶ (d₁.obj 0 ⟶[V] d₂.obj 0) :=
    pullback.fst _ _ ≫ enrichedSquareFst V (leftFactor d₁) (leftFactor d₂)
  let p₁ : P ⟶ (d₁.obj 1 ⟶[V] d₂.obj 1) :=
    pullback.fst _ _ ≫ enrichedSquareSnd V (leftFactor d₁) (leftFactor d₂)
  let p₂ : P ⟶ (d₁.obj 2 ⟶[V] d₂.obj 2) :=
    pullback.snd _ _ ≫ enrichedSquareSnd V (rightFactor d₁) (rightFactor d₂)
  have h01 : p₀ ≫ eHomWhiskerLeft V (d₁.obj 0) (leftFactor d₂) =
      p₁ ≫ eHomWhiskerRight V (leftFactor d₁) (d₂.obj 1) := by
    simp only [p₀, p₁, Category.assoc, enrichedSquareHom_condition]
  have h12 : p₁ ≫ eHomWhiskerLeft V (d₁.obj 1) (rightFactor d₂) =
      p₂ ≫ eHomWhiskerRight V (rightFactor d₁) (d₂.obj 2) := by
    simp only [p₁, p₂, Category.assoc]
    rw [pullback.condition_assoc, enrichedSquareHom_condition]
  have h02 : p₀ ≫ eHomWhiskerLeft V (d₁.obj 0) (compositeFactor d₂) =
      p₂ ≫ eHomWhiskerRight V (compositeFactor d₁) (d₂.obj 2) := by
    have hd₁ : leftFactor d₁ ≫ rightFactor d₁ = compositeFactor d₁ := by
      rw [← d₁.map_comp]; rfl
    have hd₂ : leftFactor d₂ ≫ rightFactor d₂ = compositeFactor d₂ := by
      rw [← d₂.map_comp]; rfl
    rw [← hd₁, ← hd₂, eHomWhiskerLeft_comp, eHomWhiskerRight_comp]
    rw [← Category.assoc, h01, Category.assoc, ← eHom_whisker_exchange, ← Category.assoc, h12,
      Category.assoc]
  let w : Wedge (Enriched.FunctorCategory.diagram V d₁ d₂) :=
    Wedge.mk P
      (fun i ↦ match i with
        | ⟨0, _⟩ => p₀
        | ⟨1, _⟩ => p₁
        | ⟨2, _⟩ => p₂)
      (fun i j u ↦ by
        fin_cases i <;> fin_cases j
        · change p₀ ≫ eHomWhiskerLeft V _ (d₂.map (𝟙 0)) = p₀ ≫ eHomWhiskerRight V (d₁.map (𝟙 0)) _
          simp
        · exact h01
        · exact h02
        · exact (by omega : ¬ (1 : ℕ) ≤ 0) (leOfHom u) |>.elim
        · change p₁ ≫ eHomWhiskerLeft V _ (d₂.map (𝟙 1)) = p₁ ≫ eHomWhiskerRight V (d₁.map (𝟙 1)) _
          simp
        · exact h12
        · exact (by omega : ¬ (2 : ℕ) ≤ 0) (leOfHom u) |>.elim
        · exact (by omega : ¬ (2 : ℕ) ≤ 1) (leOfHom u) |>.elim
        · change p₂ ≫ eHomWhiskerLeft V _ (d₂.map (𝟙 2)) = p₂ ≫ eHomWhiskerRight V (d₁.map (𝟙 2)) _
          simp)
  refine ⟨⟨⟨w, Multifork.IsLimit.mk _ (fun s ↦ ?_) (fun s (i : Fin 3) ↦ ?_) (fun s m hm ↦ ?_)⟩⟩⟩
  · refine pullback.lift
      (enrichedSquareLift V (s.ι (0 : Fin 3)) (s.ι (1 : Fin 3))
        (Wedge.condition s (homOfLE (by decide : (0 : Fin 3) ≤ 1))))
      (enrichedSquareLift V (s.ι (1 : Fin 3)) (s.ι (2 : Fin 3))
        (Wedge.condition s (homOfLE (by decide : (1 : Fin 3) ≤ 2)))) ?_
    simp
  · fin_cases i
    · change pullback.lift _ _ _ ≫ p₀ = s.ι (0 : Fin 3)
      simp [p₀]
    · change pullback.lift _ _ _ ≫ p₁ = s.ι (1 : Fin 3)
      simp [p₁]
    · change pullback.lift _ _ _ ≫ p₂ = s.ι (2 : Fin 3)
      simp [p₂]
  · apply pullback.hom_ext
    · apply enrichedSquareHom_ext V
      · rw [Category.assoc, pullback.lift_fst, enrichedSquareLift_fst]
        exact hm (0 : Fin 3)
      · rw [Category.assoc, pullback.lift_fst, enrichedSquareLift_snd]
        exact hm (1 : Fin 3)
    · apply enrichedSquareHom_ext V
      · rw [Category.assoc, pullback.lift_snd, enrichedSquareLift_fst, ← pullback.condition]
        exact hm (1 : Fin 3)
      · rw [Category.assoc, pullback.lift_snd, enrichedSquareLift_snd]
        exact hm (2 : Fin 3)

/-! ### Enriched composition and identity on square Hom objects -/

/-- Enriched composition of square Hom objects `Sq(f, g) ⊗ Sq(g, k) ⟶ Sq(f, k)`. -/
def enrichedSquareComp {A₁ B₁ A₂ B₂ A₃ B₃ : C}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (k : A₃ ⟶ B₃)
    [HasPullback (eHomWhiskerLeft V A₁ g) (eHomWhiskerRight V f B₂)]
    [HasPullback (eHomWhiskerLeft V A₂ k) (eHomWhiskerRight V g B₃)]
    [HasPullback (eHomWhiskerLeft V A₁ k) (eHomWhiskerRight V f B₃)] :
    enrichedSquareHom V f g ⊗ enrichedSquareHom V g k ⟶ enrichedSquareHom V f k :=
  enrichedSquareLift V
    ((enrichedSquareFst V f g ⊗ₘ enrichedSquareFst V g k) ≫ eComp V A₁ A₂ A₃)
    ((enrichedSquareSnd V f g ⊗ₘ enrichedSquareSnd V g k) ≫ eComp V B₁ B₂ B₃) (by
      rw [Category.assoc, eComp_eHomWhiskerLeft, Category.assoc, eComp_eHomWhiskerRight]
      calc
        (enrichedSquareFst V f g ⊗ₘ enrichedSquareFst V g k) ≫
            (A₁ ⟶[V] A₂) ◁ eHomWhiskerLeft V A₂ k ≫ eComp V A₁ A₂ B₃
            = (enrichedSquareFst V f g ⊗ₘ (enrichedSquareFst V g k ≫ eHomWhiskerLeft V A₂ k)) ≫
                eComp V A₁ A₂ B₃ := by
              rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        _ = (enrichedSquareFst V f g ⊗ₘ (enrichedSquareSnd V g k ≫ eHomWhiskerRight V g B₃)) ≫
              eComp V A₁ A₂ B₃ := by
              rw [enrichedSquareHom_condition]
        _ = (enrichedSquareFst V f g ⊗ₘ enrichedSquareSnd V g k) ≫
              ((A₁ ⟶[V] A₂) ◁ eHomWhiskerRight V g B₃ ≫ eComp V A₁ A₂ B₃) := by
              rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        _ = (enrichedSquareFst V f g ⊗ₘ enrichedSquareSnd V g k) ≫
              (eHomWhiskerLeft V A₁ g ▷ (B₂ ⟶[V] B₃) ≫ eComp V A₁ B₂ B₃) := by
              rw [EnrichedFunctorCategory.eComp_middle]
        _ = ((enrichedSquareFst V f g ≫ eHomWhiskerLeft V A₁ g) ⊗ₘ enrichedSquareSnd V g k) ≫
              eComp V A₁ B₂ B₃ := by
              rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        _ = ((enrichedSquareSnd V f g ≫ eHomWhiskerRight V f B₂) ⊗ₘ enrichedSquareSnd V g k) ≫
              eComp V A₁ B₂ B₃ := by
              rw [enrichedSquareHom_condition]
        _ = (enrichedSquareSnd V f g ⊗ₘ enrichedSquareSnd V g k) ≫
              eHomWhiskerRight V f B₂ ▷ (B₂ ⟶[V] B₃) ≫ eComp V A₁ B₂ B₃ := by
              rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id])

@[reassoc (attr := simp)]
theorem enrichedSquareComp_fst {A₁ B₁ A₂ B₂ A₃ B₃ : C}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (k : A₃ ⟶ B₃)
    [HasPullback (eHomWhiskerLeft V A₁ g) (eHomWhiskerRight V f B₂)]
    [HasPullback (eHomWhiskerLeft V A₂ k) (eHomWhiskerRight V g B₃)]
    [HasPullback (eHomWhiskerLeft V A₁ k) (eHomWhiskerRight V f B₃)] :
    enrichedSquareComp V f g k ≫ enrichedSquareFst V f k =
      (enrichedSquareFst V f g ⊗ₘ enrichedSquareFst V g k) ≫ eComp V A₁ A₂ A₃ :=
  enrichedSquareLift_fst V _ _ _

@[reassoc (attr := simp)]
theorem enrichedSquareComp_snd {A₁ B₁ A₂ B₂ A₃ B₃ : C}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (k : A₃ ⟶ B₃)
    [HasPullback (eHomWhiskerLeft V A₁ g) (eHomWhiskerRight V f B₂)]
    [HasPullback (eHomWhiskerLeft V A₂ k) (eHomWhiskerRight V g B₃)]
    [HasPullback (eHomWhiskerLeft V A₁ k) (eHomWhiskerRight V f B₃)] :
    enrichedSquareComp V f g k ≫ enrichedSquareSnd V f k =
      (enrichedSquareSnd V f g ⊗ₘ enrichedSquareSnd V g k) ≫ eComp V B₁ B₂ B₃ :=
  enrichedSquareLift_snd V _ _ _

/-- The enriched identity square `𝟙_ V ⟶ Sq(f, f)`. -/
def enrichedSquareId {A B : C} (f : A ⟶ B)
    [HasPullback (eHomWhiskerLeft V A f) (eHomWhiskerRight V f B)] :
    𝟙_ V ⟶ enrichedSquareHom V f f :=
  enrichedSquareLift V (eId V A) (eId V B) (by
    rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp,
      ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id])

@[reassoc (attr := simp)]
theorem enrichedSquareId_fst {A B : C} (f : A ⟶ B)
    [HasPullback (eHomWhiskerLeft V A f) (eHomWhiskerRight V f B)] :
    enrichedSquareId V f ≫ enrichedSquareFst V f f = eId V A :=
  enrichedSquareLift_fst V _ _ _

@[reassoc (attr := simp)]
theorem enrichedSquareId_snd {A B : C} (f : A ⟶ B)
    [HasPullback (eHomWhiskerLeft V A f) (eHomWhiskerRight V f B)] :
    enrichedSquareId V f ≫ enrichedSquareSnd V f f = eId V B :=
  enrichedSquareLift_snd V _ _ _

end SquareHom

/-! ### Section 2: Tensor-square transposition and equivalence `(2) ⇔ (3) ⇔ (3_gen)` -/

section TensorTransposition

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory V C]

/-- A `W`-parameterized morphism into `Sq(ℓ, r)` transposes to an ordinary
commutative square from `W ⊙ ℓ` to `r`. -/
theorem tensorSquareCommSq (T : EnrichedTensors V C) {A B X Z : C}
    {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    {W : V} (w : W ⟶ enrichedSquareHom V ℓ r) :
    CommSq ((T.homEquiv A W X).symm (w ≫ enrichedSquareFst V ℓ r))
      ((T.tensorCoefficient W).map ℓ) r
      ((T.homEquiv B W Z).symm (w ≫ enrichedSquareSnd V ℓ r)) where
  w := by
    apply (T.homEquiv A W Z).injective
    have hl : T.homEquiv A W Z
        ((T.homEquiv A W X).symm (w ≫ enrichedSquareFst V ℓ r) ≫ r) =
        w ≫ enrichedSquareFst V ℓ r ≫ eHomWhiskerLeft V A r := by
      rw [T.homEquiv_apply, eHomWhiskerLeft_comp, ← Category.assoc, ← T.homEquiv_apply,
        Equiv.apply_symm_apply, Category.assoc]
    have hr : T.homEquiv A W Z
        ((T.tensorCoefficient W).map ℓ ≫
          (T.homEquiv B W Z).symm (w ≫ enrichedSquareSnd V ℓ r)) =
        w ≫ enrichedSquareSnd V ℓ r ≫ eHomWhiskerRight V ℓ Z := by
      change T.homEquiv A W Z (T.coefficientMap ℓ W ≫ _) = _
      rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
        ← eHom_whisker_exchange, ← Category.assoc, ← T.homEquiv_apply,
        Equiv.apply_symm_apply, Category.assoc]
    rw [hl, hr, enrichedSquareHom_condition]

/-- Conversely, an ordinary commutative square from `W ⊙ ℓ` to `r` transposes
to a `W`-parameterized morphism `W ⟶ Sq(ℓ, r)`. -/
def ofTensorCommSq (T : EnrichedTensors V C) {A B X Z : C}
    {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    {W : V} {u : T.tensor A W ⟶ X} {v : T.tensor B W ⟶ Z}
    (sq : CommSq u ((T.tensorCoefficient W).map ℓ) r v) :
    W ⟶ enrichedSquareHom V ℓ r :=
  enrichedSquareLift V (T.homEquiv A W X u) (T.homEquiv B W Z v) (by
    have hl : T.homEquiv A W X u ≫ eHomWhiskerLeft V A r = T.homEquiv A W Z (u ≫ r) := by
      rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_comp, Category.assoc]
    have hr : T.homEquiv B W Z v ≫ eHomWhiskerRight V ℓ Z =
        T.homEquiv A W Z ((T.tensorCoefficient W).map ℓ ≫ v) := by
      change _ = T.homEquiv A W Z (T.coefficientMap ℓ W ≫ v)
      rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
        ← eHom_whisker_exchange, Category.assoc]
    rw [hl, hr, sq.w])

/-- `(2) ⇒ (3)` pointwise: a section of the enriched lifting comparison
`[B, X] ⟶ Sq(ℓ, r)` yields the ordinary left lifting property of `W ⊙ ℓ`
against `r` for every weight `W : V`. -/
theorem hasLiftingProperty_tensorCoefficient_of_section (T : EnrichedTensors V C)
    {A B X Z : C} {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    (hsec : IsSplitEpi (enrichedLiftingComparison V ℓ r)) (W : V) :
    HasLiftingProperty ((T.tensorCoefficient W).map ℓ) r where
  sq_hasLift {u v} sq := by
    let d := section_ (enrichedLiftingComparison V ℓ r)
    have hd : d ≫ enrichedLiftingComparison V ℓ r = 𝟙 _ := IsSplitEpi.id _
    let w : W ⟶ enrichedSquareHom V ℓ r := ofTensorCommSq T sq
    let lift : T.tensor B W ⟶ X := (T.homEquiv B W X).symm (w ≫ d)
    refine ⟨⟨{ l := lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (T.homEquiv A W X).injective
      change T.homEquiv A W X (T.coefficientMap ℓ W ≫ lift) = T.homEquiv A W X u
      rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
        ← eHom_whisker_exchange, ← Category.assoc, ← T.homEquiv_apply, Equiv.apply_symm_apply]
      calc
        (w ≫ d) ≫ eHomWhiskerRight V ℓ X
            = w ≫ (d ≫ enrichedLiftingComparison V ℓ r) ≫ enrichedSquareFst V ℓ r := by
              simp [Category.assoc]
        _ = w ≫ enrichedSquareFst V ℓ r := by rw [hd, Category.id_comp]
        _ = T.homEquiv A W X u := enrichedSquareLift_fst V _ _ _
    · apply (T.homEquiv B W Z).injective
      rw [T.homEquiv_apply, eHomWhiskerLeft_comp, ← Category.assoc, ← T.homEquiv_apply,
        Equiv.apply_symm_apply]
      calc
        (w ≫ d) ≫ eHomWhiskerLeft V B r
            = w ≫ (d ≫ enrichedLiftingComparison V ℓ r) ≫ enrichedSquareSnd V ℓ r := by
              simp [Category.assoc]
        _ = w ≫ enrichedSquareSnd V ℓ r := by rw [hd, Category.id_comp]
        _ = T.homEquiv B W Z v := enrichedSquareLift_snd V _ _ _

/-- `(3) ⇒ (2)` pointwise: ordinary lifting of `Sq(ℓ, r) ⊙ ℓ` against `r`
produces a section of the enriched lifting comparison `[B, X] ⟶ Sq(ℓ, r)`. -/
theorem isSplitEpi_enrichedLiftingComparison_of_hasLiftingProperty (T : EnrichedTensors V C)
    {A B X Z : C} {ℓ : A ⟶ B} {r : X ⟶ Z}
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)]
    (hlift : HasLiftingProperty ((T.tensorCoefficient (enrichedSquareHom V ℓ r)).map ℓ) r) :
    IsSplitEpi (enrichedLiftingComparison V ℓ r) := by
  let W := enrichedSquareHom V ℓ r
  let sq := tensorSquareCommSq T (𝟙 W)
  have : sq.HasLift := hlift.sq_hasLift sq
  let lift : T.tensor B W ⟶ X := sq.lift
  let d : W ⟶ (B ⟶[V] X) := T.homEquiv B W X lift
  refine ⟨⟨⟨d, enrichedSquareHom_ext V ?_ ?_⟩⟩⟩
  · rw [Category.assoc, enrichedLiftingComparison_fst, Category.id_comp]
    have hfac : T.homEquiv A W X (T.coefficientMap ℓ W ≫ lift) = enrichedSquareFst V ℓ r := by
      trans (𝟙 W ≫ enrichedSquareFst V ℓ r)
      · exact (congrArg (T.homEquiv A W X) sq.fac_left).trans (Equiv.apply_symm_apply _ _)
      · exact Category.id_comp _
    rw [← hfac]
    dsimp only [d]
    rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
      ← eHom_whisker_exchange, Category.assoc]
  · rw [Category.assoc, enrichedLiftingComparison_snd, Category.id_comp]
    have hfac : T.homEquiv B W Z (lift ≫ r) = enrichedSquareSnd V ℓ r := by
      trans (𝟙 W ≫ enrichedSquareSnd V ℓ r)
      · exact (congrArg (T.homEquiv B W Z) sq.fac_right).trans (Equiv.apply_symm_apply _ _)
      · exact Category.id_comp _
    rw [← hfac]
    dsimp only [d]
    rw [T.homEquiv_apply, T.homEquiv_apply, eHomWhiskerLeft_comp, Category.assoc]

/-- Pointwise equivalence `(2) ⇔ (3)`: the enriched lifting comparison
`[B, X] ⟶ Sq(ℓ, r)` is a split epimorphism in `V` iff `W ⊙ ℓ` has the ordinary
left lifting property against `r` for every object `W : V`. -/
theorem isSplitEpi_enrichedLiftingComparison_iff_forall_hasLiftingProperty_tensor
    (T : EnrichedTensors V C) {A B X Z : C} (ℓ : A ⟶ B) (r : X ⟶ Z)
    [HasPullback (eHomWhiskerLeft V A r) (eHomWhiskerRight V ℓ Z)] :
    IsSplitEpi (enrichedLiftingComparison V ℓ r) ↔
      ∀ W : V, HasLiftingProperty ((T.tensorCoefficient W).map ℓ) r :=
  ⟨hasLiftingProperty_tensorCoefficient_of_section T,
    fun h ↦ isSplitEpi_enrichedLiftingComparison_of_hasLiftingProperty T
      (h (enrichedSquareHom V ℓ r))⟩

/-- Testing tensor closure on generators suffices for `I.rlp.llp`, via the
tensor-cotensor adjunction `EnrichedCotensors.tensorCotensorAdjunction`. -/
theorem tensorClosed_llp_rlp_iff_generators
    (T : EnrichedTensors V C) (S : EnrichedCotensors V C) (I : MorphismProperty C) :
    (∀ (W : V) ⦃A B : C⦄ (ℓ : A ⟶ B),
      I.rlp.llp ℓ → I.rlp.llp ((T.tensorCoefficient W).map ℓ)) ↔
    (∀ (W : V) ⦃A B : C⦄ (i : A ⟶ B),
      I i → I.rlp.llp ((T.tensorCoefficient W).map i)) := by
  constructor
  · intro h W A B i hi
    exact h W i (le_llp_rlp I i hi)
  · intro h W A B ℓ hℓ X Z r hr
    have hcot : I.rlp ((S.cotensorCoefficient T W).map r) := by
      intro U Y i hi
      exact (Adjunction.hasLiftingProperty_iff (S.tensorCotensorAdjunction T W) i r).1
        (h W i hi r hr)
    exact (Adjunction.hasLiftingProperty_iff (S.tensorCotensorAdjunction T W) ℓ r).2
      (hℓ _ hcot)

/-- In a locally presentable category with a small generating family `I`,
tensor closure of `weakSaturation I` is equivalent to tensor closure on the
generators `I`. -/
theorem tensorClosed_weakSaturation_iff_generators
    [IsLocallyPresentable.{w} C]
    (T : EnrichedTensors V C) (S : EnrichedCotensors V C)
    (I : MorphismProperty C) [IsSmall.{w} I] :
    (∀ (W : V) ⦃A B : C⦄ (ℓ : A ⟶ B),
      weakSaturation.{w} I ℓ → weakSaturation.{w} I ((T.tensorCoefficient W).map ℓ)) ↔
    (∀ (W : V) ⦃A B : C⦄ (i : A ⟶ B),
      I i → weakSaturation.{w} I ((T.tensorCoefficient W).map i)) := by
  have hW := weakSaturation_eq_llp_rlp_of_isLocallyPresentable.{a, h, w} I
  simpa only [hW] using tensorClosed_llp_rlp_iff_generators T S I

end TensorTransposition

/-! ### Section 3: Necessity `(1) ⇒ (2)` for any endpoint-preserving enriched functorial factorization -/

section Necessity

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory V C]

/-- The `V`-enriched ordinary category structure on `Fin 2 ⥤ C` supplied by
pullbacks in `V`. -/
@[instance_reducible]
def fin2EnrichedCategory [HasPullbacks V] : EnrichedOrdinaryCategory V (Fin 2 ⥤ C) :=
  letI : ∀ f g : Fin 2 ⥤ C, HasEnrichedHom V f g := hasEnrichedHom_fin2 V
  enrichedOrdinaryCategory V C (Fin 2)

/-- The `V`-enriched ordinary category structure on `Fin 3 ⥤ C` supplied by
pullbacks in `V`. -/
@[instance_reducible]
def fin3EnrichedCategory [HasPullbacks V] : EnrichedOrdinaryCategory V (Fin 3 ⥤ C) :=
  letI : ∀ d₁ d₂ : Fin 3 ⥤ C, HasEnrichedHom V d₁ d₂ := hasEnrichedHom_fin3 V
  enrichedOrdinaryCategory V C (Fin 3)

/-- An enriched functor `(Fin 2 ⥤ C) ⟶ (Fin 3 ⥤ C)` between the pullback-enriched
arrow and composable-pair diagram categories. -/
abbrev EnrichedFactorizationFunctor [HasPullbacks V] (C : Type a) [Category.{h} C]
    [EnrichedOrdinaryCategory V C] :=
  @EnrichedFunctor V _ _ (Fin 2 ⥤ C) (fin2EnrichedCategory V).toEnrichedCategory
    (Fin 3 ⥤ C) (fin3EnrichedCategory V).toEnrichedCategory

attribute [local instance] fin2EnrichedCategory fin3EnrichedCategory

/-- An endpoint-preserving `V`-enriched functorial factorization of `(L, R)`:
an enriched functor `F : (Fin 2 ⥤ C) ⟶ (Fin 3 ⥤ C)` whose object and enriched
Hom evaluations at `0` and `2` recover the original source and target of the
input arrow, whose composite is the input arrow, and whose left and right
factors lie in `L` and `R` respectively. -/
structure IsEnrichedFunctorialFactorization
    [HasPullbacks V] (L R : MorphismProperty C)
    (F : EnrichedFactorizationFunctor V C) : Prop where
  obj_zero (f : Fin 2 ⥤ C) : (F.obj f).obj 0 = f.obj 0
  obj_two (f : Fin 2 ⥤ C) : (F.obj f).obj 2 = f.obj 1
  composite_eq (f : Fin 2 ⥤ C) :
    compositeFactor (F.obj f) =
      eqToHom (obj_zero f) ≫ arrowHom f ≫ eqToHom (obj_two f).symm
  map_π_zero (f g : Fin 2 ⥤ C) :
    letI : ∀ p q : Fin 2 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin2 V
    letI : ∀ p q : Fin 3 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin3 V
    F.map f g ≫ enrichedHomπ V (F.obj f) (F.obj g) 0 =
      enrichedHomπ V f g 0 ≫ eqToHom (by rw [obj_zero f, obj_zero g])
  map_π_two (f g : Fin 2 ⥤ C) :
    letI : ∀ p q : Fin 2 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin2 V
    letI : ∀ p q : Fin 3 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin3 V
    F.map f g ≫ enrichedHomπ V (F.obj f) (F.obj g) 2 =
      enrichedHomπ V f g 1 ≫ eqToHom (by rw [obj_two f, obj_two g])
  left_mem (f : Fin 2 ⥤ C) : L (leftFactor (F.obj f))
  right_mem (f : Fin 2 ⥤ C) : R (rightFactor (F.obj f))

/-- `(1) ⇒ (2)`: Any endpoint-preserving `V`-enriched functorial factorization
of `(L, R)` with `L ≤ R.llp` forces every enriched lifting comparison
`[B, X] ⟶ Sq(ℓ, r)` (`ℓ ∈ L`, `r ∈ R`) to be a split epimorphism in `V`.
No presentability or cofibrant-generation hypotheses are required. -/
theorem isSplitEpi_enrichedLiftingComparison_of_enrichedFactorization
    [HasPullbacks V]
    {L R : MorphismProperty C} [L.RespectsIso] [R.RespectsIso]
    (hLR : L ≤ R.llp)
    {F : EnrichedFactorizationFunctor V C}
    (hF : IsEnrichedFunctorialFactorization V L R F)
    {A B X Z : C} {ℓ : A ⟶ B} {r : X ⟶ Z} (hℓ : L ℓ) (hr : R r) :
    IsSplitEpi (enrichedLiftingComparison V ℓ r) := by
  let : ∀ f g : Fin 2 ⥤ C, HasEnrichedHom V f g := hasEnrichedHom_fin2 V
  let : ∀ d₁ d₂ : Fin 3 ⥤ C, HasEnrichedHom V d₁ d₂ := hasEnrichedHom_fin3 V
  let fℓ := arrowOfHom ℓ
  let fr := arrowOfHom r
  let dℓ := F.obj fℓ
  let dr := F.obj fr
  have hℓ0 : dℓ.obj 0 = A := hF.obj_zero fℓ
  have hℓ2 : dℓ.obj 2 = B := hF.obj_two fℓ
  have hr0 : dr.obj 0 = X := hF.obj_zero fr
  have hr2 : dr.obj 2 = Z := hF.obj_two fr
  let lℓ : A ⟶ dℓ.obj 1 := eqToHom hℓ0.symm ≫ leftFactor dℓ
  let rℓ : dℓ.obj 1 ⟶ B := rightFactor dℓ ≫ eqToHom hℓ2
  let lr : X ⟶ dr.obj 1 := eqToHom hr0.symm ≫ leftFactor dr
  let rr : dr.obj 1 ⟶ Z := rightFactor dr ≫ eqToHom hr2
  have hfacℓ : lℓ ≫ rℓ = ℓ := by
    simp only [lℓ, rℓ, Category.assoc]
    rw [← Category.assoc (leftFactor dℓ), show leftFactor dℓ ≫ rightFactor dℓ = compositeFactor dℓ
      from by rw [← dℓ.map_comp]; rfl, hF.composite_eq fℓ]
    simp [fℓ]
  have hfacr : lr ≫ rr = r := by
    simp only [lr, rr, Category.assoc]
    rw [← Category.assoc (leftFactor dr), show leftFactor dr ≫ rightFactor dr = compositeFactor dr
      from by rw [← dr.map_comp]; rfl, hF.composite_eq fr]
    simp [fr]
  have hrℓ_mem : R rℓ :=
    (R.arrow_iso_iff (Arrow.isoMk (f := Arrow.mk (rightFactor dℓ)) (g := Arrow.mk rℓ)
      (Iso.refl _) (eqToIso hℓ2) (by simp [rℓ]))).1 (hF.right_mem fℓ)
  have hlr_mem : L lr :=
    (L.arrow_iso_iff (Arrow.isoMk (f := Arrow.mk (leftFactor dr)) (g := Arrow.mk lr)
      (eqToIso hr0) (Iso.refl _) (by simp [lr]))).1 (hF.left_mem fr)
  have hsqS : CommSq lℓ ℓ rℓ (𝟙 B) := ⟨by rw [Category.comp_id, hfacℓ]⟩
  have : hsqS.HasLift := (hLR ℓ hℓ rℓ hrℓ_mem).sq_hasLift hsqS
  let s : B ⟶ dℓ.obj 1 := hsqS.lift
  have hs_left : ℓ ≫ s = lℓ := hsqS.fac_left
  have hs_right : s ≫ rℓ = 𝟙 B := hsqS.fac_right
  have hsqT : CommSq (𝟙 X) lr r rr := ⟨by rw [Category.id_comp, hfacr]⟩
  have : hsqT.HasLift := (hLR lr hlr_mem r hr).sq_hasLift hsqT
  let t : dr.obj 1 ⟶ X := hsqT.lift
  have ht_left : lr ≫ t = 𝟙 X := hsqT.fac_left
  have ht_right : t ≫ r = rr := hsqT.fac_right
  let ιSq : enrichedSquareHom V ℓ r ⟶ enrichedHom V fℓ fr :=
    (enrichedSquareHomIsoFunctorHom V fℓ fr).hom
  let m : enrichedSquareHom V ℓ r ⟶ (dℓ.obj 1 ⟶[V] dr.obj 1) :=
    ιSq ≫ F.map fℓ fr ≫ enrichedHomπ V dℓ dr 1
  have hm_left : m ≫ eHomWhiskerRight V lℓ (dr.obj 1) =
      enrichedSquareFst V ℓ r ≫ eHomWhiskerLeft V A lr := by
    have h01 := enrichedHom_condition V dℓ dr (homOfLE (by decide : (0 : Fin 3) ≤ 1))
    have hπ0 := hF.map_π_zero fℓ fr
    have hcomp0 : ιSq ≫ enrichedHomπ V fℓ fr 0 = enrichedSquareFst V ℓ r :=
      enrichedSquareHomIsoFunctorHom_hom_π_zero V fℓ fr
    dsimp only [m, lℓ, lr]
    rw [eHomWhiskerRight_comp, Category.assoc, Category.assoc]
    rw [← Category.assoc (enrichedHomπ V dℓ dr 1), ← h01, Category.assoc]
    rw [← Category.assoc (F.map fℓ fr), hπ0, Category.assoc]
    rw [← Category.assoc ιSq, hcomp0]
    congr 1
    have htr : ∀ {U₁ U₂ W₁ W₂ : C} (hU : U₁ = U₂) (hW : W₁ = W₂) {Z' : C} (g : W₁ ⟶ Z'),
        eqToHom (by rw [hU, hW] : (U₂ ⟶[V] W₂) = (U₁ ⟶[V] W₁)) ≫
          eHomWhiskerLeft V U₁ g ≫ eHomWhiskerRight V (eqToHom hU.symm) Z' =
        eHomWhiskerLeft V U₂ (eqToHom hW.symm ≫ g) := by
      rintro U _ W _ rfl rfl Z' g
      simp
    exact htr hℓ0 hr0 (leftFactor dr)
  have hm_right : m ≫ eHomWhiskerLeft V (dℓ.obj 1) rr =
      enrichedSquareSnd V ℓ r ≫ eHomWhiskerRight V rℓ Z := by
    have h12 := enrichedHom_condition V dℓ dr (homOfLE (by decide : (1 : Fin 3) ≤ 2))
    have hπ2 := hF.map_π_two fℓ fr
    have hcomp1 : ιSq ≫ enrichedHomπ V fℓ fr 1 = enrichedSquareSnd V ℓ r :=
      enrichedSquareHomIsoFunctorHom_hom_π_one V fℓ fr
    dsimp only [m, rℓ, rr]
    rw [eHomWhiskerLeft_comp, Category.assoc, Category.assoc]
    rw [← Category.assoc (enrichedHomπ V dℓ dr 1), h12, Category.assoc]
    rw [← Category.assoc (F.map fℓ fr), hπ2, Category.assoc]
    rw [← Category.assoc ιSq, hcomp1]
    congr 1
    have htr : ∀ {U₁ U₂ W₁ W₂ : C} (hU : U₁ = U₂) (hW : W₁ = W₂) {Y' : C} (g : Y' ⟶ U₁),
        eqToHom (by rw [hU, hW] : (U₂ ⟶[V] W₂) = (U₁ ⟶[V] W₁)) ≫
          eHomWhiskerRight V g W₁ ≫ eHomWhiskerLeft V Y' (eqToHom hW) =
        eHomWhiskerRight V (g ≫ eqToHom hU) W₂ := by
      rintro U _ W _ rfl rfl Y' g
      simp
    exact htr hℓ2 hr2 (rightFactor dℓ)
  let d : enrichedSquareHom V ℓ r ⟶ (B ⟶[V] X) :=
    m ≫ eHomWhiskerRight V s (dr.obj 1) ≫ eHomWhiskerLeft V B t
  refine ⟨⟨⟨d, enrichedSquareHom_ext V ?_ ?_⟩⟩⟩
  · rw [Category.assoc, enrichedLiftingComparison_fst, Category.id_comp]
    calc
      d ≫ eHomWhiskerRight V ℓ X
          = m ≫ eHomWhiskerRight V s (dr.obj 1) ≫
              (eHomWhiskerLeft V B t ≫ eHomWhiskerRight V ℓ X) := by
            simp only [d, Category.assoc]
      _ = m ≫ eHomWhiskerRight V s (dr.obj 1) ≫
            eHomWhiskerRight V ℓ (dr.obj 1) ≫ eHomWhiskerLeft V A t := by
            rw [eHom_whisker_exchange]
      _ = (m ≫ eHomWhiskerRight V (ℓ ≫ s) (dr.obj 1)) ≫ eHomWhiskerLeft V A t := by
            simp only [eHomWhiskerRight_comp, Category.assoc]
      _ = enrichedSquareFst V ℓ r ≫ eHomWhiskerLeft V A (lr ≫ t) := by
            rw [hs_left, hm_left, Category.assoc, ← eHomWhiskerLeft_comp]
      _ = enrichedSquareFst V ℓ r := by
            rw [ht_left, eHomWhiskerLeft_id, Category.comp_id]
  · rw [Category.assoc, enrichedLiftingComparison_snd, Category.id_comp]
    calc
      d ≫ eHomWhiskerLeft V B r
          = m ≫ eHomWhiskerRight V s (dr.obj 1) ≫
              (eHomWhiskerLeft V B t ≫ eHomWhiskerLeft V B r) := by
            simp only [d, Category.assoc]
      _ = m ≫ eHomWhiskerRight V s (dr.obj 1) ≫ eHomWhiskerLeft V B rr := by
            rw [← eHomWhiskerLeft_comp, ht_right]
      _ = (m ≫ eHomWhiskerLeft V (dℓ.obj 1) rr) ≫ eHomWhiskerRight V s Z := by
            rw [← eHom_whisker_exchange, ← Category.assoc]
      _ = enrichedSquareSnd V ℓ r ≫ eHomWhiskerRight V (s ≫ rℓ) Z := by
            rw [hm_right, Category.assoc, ← eHomWhiskerRight_comp]
      _ = enrichedSquareSnd V ℓ r := by
            rw [hs_right, eHomWhiskerRight_id, Category.comp_id]

/-- `(1) ⇒ (3)` for any ordinary weak factorization system `(L, R)` with
`L = R.llp` and tensors `T`: existence of an endpoint-preserving `V`-enriched
functorial factorization forces `L` to be closed under tensoring by all `W : V`. -/
theorem tensorClosed_of_enrichedFactorization
    [HasPullbacks V]
    (T : EnrichedTensors V C)
    {L R : MorphismProperty C} [L.RespectsIso] [R.RespectsIso]
    (hLR : L = R.llp)
    {F : EnrichedFactorizationFunctor V C}
    (hF : IsEnrichedFunctorialFactorization V L R F)
    (W : V) ⦃A B : C⦄ (ℓ : A ⟶ B) (hℓ : L ℓ) :
    L ((T.tensorCoefficient W).map ℓ) := by
  rw [hLR]
  intro X Z r hr
  have hsec := isSplitEpi_enrichedLiftingComparison_of_enrichedFactorization V
    (hLR ▸ le_rfl) hF hℓ hr
  exact hasLiftingProperty_tensorCoefficient_of_section T hsec W

end Necessity

/-! ### Section 4: Sufficiency `(3) ⇒ (1)` — The weighted enriched small-object factorization -/

section WeightedSmallObject

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasPullbacks V]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory V C]
  [HasColimitsOfSize.{w, w} C]
  {ι : Type w} {A B : ι → C} (φ : ∀ i, A i ⟶ B i)
  (T : EnrichedTensors V C) (S : EnrichedCotensors V C)

omit [HasPullbacks V] [HasColimitsOfSize.{w, w} C] in
/-- Helper: `T.equiv` intertwines precomposition with `T.coefficientMap g K`
with enriched precomposition by `g`. -/
private theorem equiv_precomp_coefficientMap {X Y Z : C} (g : X ⟶ Y) {K L : V}
    (f : L ⟶ (T.tensor Y K ⟶[V] Z)) :
    T.equiv X (f ≫ eHomWhiskerRight V (T.coefficientMap g K) Z) =
      T.equiv Y f ≫ eHomWhiskerRight V g Z := by
  rw [T.equiv_apply, T.equiv_apply, Category.assoc, eComp_eHomWhiskerRight]
  calc
    (T.unit X K ⊗ₘ (f ≫ eHomWhiskerRight V (T.coefficientMap g K) Z)) ≫ eComp V X (T.tensor X K) Z
        = (T.unit X K ⊗ₘ f) ≫
            ((X ⟶[V] T.tensor X K) ◁ eHomWhiskerRight V (T.coefficientMap g K) Z ≫
              eComp V X (T.tensor X K) Z) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (T.unit X K ⊗ₘ f) ≫
          (eHomWhiskerLeft V X (T.coefficientMap g K) ▷ (T.tensor Y K ⟶[V] Z) ≫
            eComp V X (T.tensor Y K) Z) := by
          rw [EnrichedFunctorCategory.eComp_middle]
    _ = ((T.unit X K ≫ eHomWhiskerLeft V X (T.coefficientMap g K)) ⊗ₘ f) ≫
          eComp V X (T.tensor Y K) Z := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ((T.unit Y K ≫ eHomWhiskerRight V g (T.tensor Y K)) ⊗ₘ f) ≫
          eComp V X (T.tensor Y K) Z := by
          rw [T.unit_coefficientMap]
    _ = (T.unit Y K ⊗ₘ f) ≫
          eHomWhiskerRight V g (T.tensor Y K) ▷ (T.tensor Y K ⟶[V] Z) ≫
          eComp V X (T.tensor Y K) Z := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The top attaching map `S_i(f) ⊙ A_i ⟶ f.left` for one weighted cell. -/
def wTop (i : ι) (f : Arrow C) :
    T.tensor (A i) (enrichedSquareHom V (φ i) f.hom) ⟶ f.left :=
  (T.homEquiv (A i) _ f.left).symm (enrichedSquareFst V (φ i) f.hom)

/-- The bottom target map `S_i(f) ⊙ B_i ⟶ f.right` for one weighted cell. -/
def wBot (i : ι) (f : Arrow C) :
    T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) ⟶ f.right :=
  (T.homEquiv (B i) _ f.right).symm (enrichedSquareSnd V (φ i) f.hom)

/-- The tensored generator `S_i(f) ⊙ φ_i`. -/
def wAtt (i : ι) (f : Arrow C) :
    T.tensor (A i) (enrichedSquareHom V (φ i) f.hom) ⟶
      T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) :=
  T.coefficientMap (φ i) (enrichedSquareHom V (φ i) f.hom)

omit [HasColimitsOfSize.{w, w} C] in
theorem wAtt_comp_wBot (i : ι) (f : Arrow C) :
    wAtt φ T i f ≫ wBot φ T i f = wTop φ T i f ≫ f.hom := by
  have h := (tensorSquareCommSq T (𝟙 (enrichedSquareHom V (φ i) f.hom))).w
  rw [Category.id_comp, Category.id_comp] at h
  exact h.symm

/-- The single-stage weighted cell attachment object `Y⁺(f)`. -/
def weightedStepObj (f : Arrow C) : C :=
  pushout (Sigma.desc (fun i ↦ wTop φ T i f)) (Limits.Sigma.map (fun i ↦ wAtt φ T i f))

/-- The left map `f.left ⟶ Y⁺(f)` of one weighted cell-attachment stage. -/
def weightedStepLeft (f : Arrow C) : f.left ⟶ weightedStepObj φ T f :=
  pushout.inl _ _

/-- The `i`-th weighted cell map `S_i(f) ⊙ B_i ⟶ Y⁺(f)`. -/
def weightedStepCell (i : ι) (f : Arrow C) :
    T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) ⟶ weightedStepObj φ T f :=
  Sigma.ι (fun j ↦ T.tensor (B j) (enrichedSquareHom V (φ j) f.hom)) i ≫ pushout.inr _ _

/-- The right map `Y⁺(f) ⟶ f.right` of one weighted cell-attachment stage. -/
def weightedStepRight (f : Arrow C) : weightedStepObj φ T f ⟶ f.right :=
  pushout.desc f.hom (Sigma.desc (fun i ↦ wBot φ T i f)) (by
    ext i
    simp [wAtt_comp_wBot])

@[reassoc (attr := simp)]
theorem weightedStepLeft_comp_right (f : Arrow C) :
    weightedStepLeft φ T f ≫ weightedStepRight φ T f = f.hom :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem weightedStepCell_comp_right (i : ι) (f : Arrow C) :
    weightedStepCell φ T i f ≫ weightedStepRight φ T f = wBot φ T i f := by
  simp [weightedStepCell, weightedStepRight]

@[reassoc]
theorem wAtt_comp_weightedStepCell (i : ι) (f : Arrow C) :
    wAtt φ T i f ≫ weightedStepCell φ T i f = wTop φ T i f ≫ weightedStepLeft φ T f := by
  dsimp only [weightedStepCell, weightedStepLeft, weightedStepObj]
  have h1 : Sigma.ι (fun j ↦ T.tensor (A j) (enrichedSquareHom V (φ j) f.hom)) i ≫
      Limits.Sigma.map (fun j ↦ wAtt φ T j f) =
      wAtt φ T i f ≫ Sigma.ι (fun j ↦ T.tensor (B j) (enrichedSquareHom V (φ j) f.hom)) i :=
    Sigma.ι_map (fun j ↦ wAtt φ T j f) i
  rw [← Category.assoc, ← h1, Category.assoc, ← pushout.condition, Sigma.ι_comp_desc_assoc]

/-- If every `W ⊙ φ_i` lies in `weakSaturation (ofHoms φ)`, then the single-stage
weighted attachment map `f.left ⟶ Y⁺(f)` lies in `weakSaturation (ofHoms φ)`. -/
theorem weightedStepLeft_mem_weakSaturation
    (hTensor : ∀ (W : V) (i : ι),
      weakSaturation.{w} (MorphismProperty.ofHoms φ) ((T.tensorCoefficient W).map (φ i)))
    (f : Arrow C) :
    weakSaturation.{w} (MorphismProperty.ofHoms φ) (weightedStepLeft φ T f) := by
  let W := weakSaturation.{w} (MorphismProperty.ofHoms φ)
  have hcop : W (Limits.Sigma.map (fun i ↦ wAtt φ T i f)) := by
    have : W.IsStableUnderCoproductsOfShape ι :=
      IsStableUnderCoproducts.isStableUnderCoproductsOfShape ι
    exact MorphismProperty.colimMap _ (fun ⟨i⟩ ↦ hTensor (enrichedSquareHom V (φ i) f.hom) i)
  exact W.of_isPushout (IsPushout.of_hasPushout _ _) hcop

/-- One weighted cell-attachment stage solves every ordinary lifting square from
a generator `φ i` against `f`. -/
def weightedStepLift {f : Arrow C} {i : ι} {u : A i ⟶ f.left} {v : B i ⟶ f.right}
    (sq : CommSq u (φ i) f.hom v) : B i ⟶ weightedStepObj φ T f :=
  let w : 𝟙_ V ⟶ enrichedSquareHom V (φ i) f.hom :=
    enrichedSquareLift V (eHomEquiv V u) (eHomEquiv V v) (by
      rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, sq.w])
  (eHomEquiv V).symm (w ≫ T.unit (B i) _ ≫ eHomWhiskerLeft V (B i) (weightedStepCell φ T i f))

theorem weightedStepLift_fac_left {f : Arrow C} {i : ι} {u : A i ⟶ f.left} {v : B i ⟶ f.right}
    (sq : CommSq u (φ i) f.hom v) :
    φ i ≫ weightedStepLift φ T sq = u ≫ weightedStepLeft φ T f := by
  apply (eHomEquiv V).injective
  rw [eHomEquiv_comp_eHomWhiskerRight, eHomEquiv_comp_eHomWhiskerLeft, weightedStepLift,
    Equiv.apply_symm_apply, Category.assoc, Category.assoc, eHom_whisker_exchange,
    ← T.unit_coefficientMap_assoc, ← eHomWhiskerLeft_comp]
  change _ ≫ T.unit (A i) _ ≫ eHomWhiskerLeft V (A i) (wAtt φ T i f ≫ weightedStepCell φ T i f) = _
  rw [wAtt_comp_weightedStepCell, eHomWhiskerLeft_comp, ← Category.assoc (T.unit (A i) _),
    ← T.homEquiv_apply, wTop, Equiv.apply_symm_apply, enrichedSquareLift_fst_assoc]

theorem weightedStepLift_fac_right {f : Arrow C} {i : ι} {u : A i ⟶ f.left} {v : B i ⟶ f.right}
    (sq : CommSq u (φ i) f.hom v) :
    weightedStepLift φ T sq ≫ weightedStepRight φ T f = v := by
  apply (eHomEquiv V).injective
  rw [eHomEquiv_comp_eHomWhiskerLeft, weightedStepLift, Equiv.apply_symm_apply,
    Category.assoc, Category.assoc, ← eHomWhiskerLeft_comp, weightedStepCell_comp_right,
    ← T.homEquiv_apply, wBot, Equiv.apply_symm_apply, enrichedSquareLift_snd]

/-- Helper cone over the discrete coproduct of target cells for `weightedStepEHomLift`. -/
def weightedStepCellCone {f : Arrow C} {Q : V} {Y : C}
    (cell : ∀ i : ι, Q ⟶ (T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) ⟶[V] Y)) :
    Cone ((Discrete.functor (fun i : ι ↦
      T.tensor (B i) (enrichedSquareHom V (φ i) f.hom))).op ⋙
      (eHomFunctor V C).flip.obj Y) where
  pt := Q
  π :=
    { app j := cell j.unop.as
      naturality j₁ j₂ u := by
        rcases j₁ with ⟨⟨i₁⟩⟩; rcases j₂ with ⟨⟨i₂⟩⟩
        have hi : i₂ = i₁ := Discrete.eq_of_hom u.unop
        subst hi
        have hu : u = 𝟙 _ := Subsingleton.elim _ _
        subst hu
        simp }

/-- Helper cone over the pushout span for `weightedStepEHomLift`. -/
def weightedStepPushCone {f : Arrow C} {Q : V} {Y : C}
    (base : Q ⟶ (f.left ⟶[V] Y))
    (cell : ∀ i : ι, Q ⟶ (T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) ⟶[V] Y))
    (hcompat : ∀ i : ι,
      base ≫ eHomWhiskerRight V (wTop φ T i f) Y =
        cell i ≫ eHomWhiskerRight V (wAtt φ T i f) Y) :
    Cone ((span (Sigma.desc (fun i ↦ wTop φ T i f))
      (Limits.Sigma.map (fun i ↦ wAtt φ T i f))).op ⋙
      (eHomFunctor V C).flip.obj Y) := by
  letI : ((eHomFunctor V C).flip.obj Y).IsRightAdjoint :=
    (S.cotensorParameterAdjunction Y).isRightAdjoint
  let hCoprodLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (Discrete.functor (fun i : ι ↦
        T.tensor (B i) (enrichedSquareHom V (φ i) f.hom)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  let hCoprodSrcLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (Discrete.functor (fun i : ι ↦
        T.tensor (A i) (enrichedSquareHom V (φ i) f.hom)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  let cells : Q ⟶ ((∐ fun i : ι ↦ T.tensor (B i) (enrichedSquareHom V (φ i) f.hom)) ⟶[V] Y) :=
    hCoprodLim.lift (weightedStepCellCone φ T cell)
  have hcells (i : ι) : cells ≫ eHomWhiskerRight V
      (Sigma.ι (fun j : ι ↦ T.tensor (B j) (enrichedSquareHom V (φ j) f.hom)) i) Y = cell i :=
    hCoprodLim.fac (weightedStepCellCone φ T cell) (op ⟨i⟩)
  have hcomm : base ≫ eHomWhiskerRight V (Sigma.desc (fun i ↦ wTop φ T i f)) Y =
      cells ≫ eHomWhiskerRight V (Limits.Sigma.map (fun i ↦ wAtt φ T i f)) Y := by
    apply hCoprodSrcLim.hom_ext
    rintro ⟨⟨i⟩⟩
    change (base ≫ eHomWhiskerRight V (Sigma.desc (fun i ↦ wTop φ T i f)) Y) ≫
        eHomWhiskerRight V (Sigma.ι _ i) Y =
      (cells ≫ eHomWhiskerRight V (Limits.Sigma.map (fun i ↦ wAtt φ T i f)) Y) ≫
        eHomWhiskerRight V (Sigma.ι _ i) Y
    rw [Category.assoc, Category.assoc, ← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp,
      Sigma.ι_comp_desc, Sigma.ι_map, eHomWhiskerRight_comp, ← Category.assoc, hcells i, hcompat i]
  exact
    { pt := Q
      π :=
        { app := fun ⟨j⟩ ↦ match j with
            | none => base ≫ eHomWhiskerRight V (Sigma.desc (fun i ↦ wTop φ T i f)) Y
            | some WalkingPair.left => base
            | some WalkingPair.right => cells
          naturality := fun ⟨j₁⟩ ⟨j₂⟩ ⟨u⟩ ↦ by
            cases u with
            | id =>
              dsimp only [Functor.const_obj_map]
              erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
            | init p =>
              cases p with
              | left =>
                dsimp only [Functor.const_obj_map]
                erw [Category.id_comp]
                rfl
              | right =>
                dsimp only [Functor.const_obj_map]
                erw [Category.id_comp]
                exact hcomm } }

/-- Universal property of `weightedStepObj φ T f ⟶[V] Y` in `V`, derived from
preservation of limits by the contravariant enriched representable
`(eHomFunctor V C).flip.obj Y` (which is right adjoint to `S.cotensorParameter Y`). -/
def weightedStepEHomLift {f : Arrow C} {Q : V} {Y : C}
    (base : Q ⟶ (f.left ⟶[V] Y))
    (cell : ∀ i : ι, Q ⟶ (T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) ⟶[V] Y))
    (hcompat : ∀ i : ι,
      base ≫ eHomWhiskerRight V (wTop φ T i f) Y =
        cell i ≫ eHomWhiskerRight V (wAtt φ T i f) Y) :
    Q ⟶ (weightedStepObj φ T f ⟶[V] Y) := by
  letI : ((eHomFunctor V C).flip.obj Y).IsRightAdjoint :=
    (S.cotensorParameterAdjunction Y).isRightAdjoint
  let hPushLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  exact hPushLim.lift (weightedStepPushCone φ T S base cell hcompat)

theorem weightedStepEHomLift_left {f : Arrow C} {Q : V} {Y : C}
    (base : Q ⟶ (f.left ⟶[V] Y))
    (cell : ∀ i : ι, Q ⟶ (T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) ⟶[V] Y))
    (hcompat : ∀ i : ι,
      base ≫ eHomWhiskerRight V (wTop φ T i f) Y =
        cell i ≫ eHomWhiskerRight V (wAtt φ T i f) Y) :
    weightedStepEHomLift φ T S base cell hcompat ≫
      eHomWhiskerRight V (weightedStepLeft φ T f) Y = base := by
  let : ((eHomFunctor V C).flip.obj Y).IsRightAdjoint :=
    (S.cotensorParameterAdjunction Y).isRightAdjoint
  let hPushLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  dsimp only [weightedStepEHomLift, weightedStepLeft, weightedStepObj]
  exact hPushLim.fac (weightedStepPushCone φ T S base cell hcompat) (op WalkingSpan.left)

theorem weightedStepEHomLift_cell {f : Arrow C} {Q : V} {Y : C}
    (base : Q ⟶ (f.left ⟶[V] Y))
    (cell : ∀ i : ι, Q ⟶ (T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) ⟶[V] Y))
    (hcompat : ∀ i : ι,
      base ≫ eHomWhiskerRight V (wTop φ T i f) Y =
        cell i ≫ eHomWhiskerRight V (wAtt φ T i f) Y) (i : ι) :
    weightedStepEHomLift φ T S base cell hcompat ≫
      eHomWhiskerRight V (weightedStepCell φ T i f) Y = cell i := by
  let : ((eHomFunctor V C).flip.obj Y).IsRightAdjoint :=
    (S.cotensorParameterAdjunction Y).isRightAdjoint
  let hPushLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  let hCoprodLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (Discrete.functor (fun i : ι ↦
        T.tensor (B i) (enrichedSquareHom V (φ i) f.hom)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  dsimp only [weightedStepEHomLift, weightedStepCell, weightedStepObj]
  rw [eHomWhiskerRight_comp, ← Category.assoc]
  have h1 : hPushLim.lift (weightedStepPushCone φ T S base cell hcompat) ≫
      eHomWhiskerRight V (pushout.inr (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f))) Y =
      hCoprodLim.lift (weightedStepCellCone φ T cell) :=
    hPushLim.fac (weightedStepPushCone φ T S base cell hcompat) (op WalkingSpan.right)
  rw [h1]
  exact hCoprodLim.fac (weightedStepCellCone φ T cell) (op ⟨i⟩)

include S in
theorem weightedStepEHom_ext {f : Arrow C} {Q : V} {Y : C}
    {m₁ m₂ : Q ⟶ (weightedStepObj φ T f ⟶[V] Y)}
    (hleft : m₁ ≫ eHomWhiskerRight V (weightedStepLeft φ T f) Y =
      m₂ ≫ eHomWhiskerRight V (weightedStepLeft φ T f) Y)
    (hcell : ∀ i : ι, m₁ ≫ eHomWhiskerRight V (weightedStepCell φ T i f) Y =
      m₂ ≫ eHomWhiskerRight V (weightedStepCell φ T i f) Y) :
    m₁ = m₂ := by
  let : ((eHomFunctor V C).flip.obj Y).IsRightAdjoint :=
    (S.cotensorParameterAdjunction Y).isRightAdjoint
  let hPushLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  let hCoprodLim : IsLimit (((eHomFunctor V C).flip.obj Y).mapCone
      (colimit.cocone (Discrete.functor (fun i : ι ↦
        T.tensor (B i) (enrichedSquareHom V (φ i) f.hom)))).op) :=
    isLimitOfPreserves ((eHomFunctor V C).flip.obj Y) (colimit.isColimit _).op
  apply hPushLim.hom_ext
  rintro ⟨j⟩
  cases j with
  | none =>
    change m₁ ≫ eHomWhiskerRight V (colimit.ι (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f))) WalkingSpan.zero) Y =
      m₂ ≫ eHomWhiskerRight V (colimit.ι (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f))) WalkingSpan.zero) Y
    have hw : colimit.ι (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f))) WalkingSpan.zero =
        Sigma.desc (fun i ↦ wTop φ T i f) ≫ weightedStepLeft φ T f :=
      (colimit.w (span (Sigma.desc (fun i ↦ wTop φ T i f))
        (Limits.Sigma.map (fun i ↦ wAtt φ T i f))) WalkingSpan.Hom.fst).symm
    rw [hw, eHomWhiskerRight_comp, ← Category.assoc, ← Category.assoc, hleft]
  | some p =>
    cases p with
    | left => exact hleft
    | right =>
      apply hCoprodLim.hom_ext
      rintro ⟨⟨i⟩⟩
      change (m₁ ≫ eHomWhiskerRight V (pushout.inr _ _) Y) ≫ eHomWhiskerRight V (Sigma.ι _ i) Y =
        (m₂ ≫ eHomWhiskerRight V (pushout.inr _ _) Y) ≫ eHomWhiskerRight V (Sigma.ι _ i) Y
      rw [Category.assoc, Category.assoc, ← eHomWhiskerRight_comp]
      exact hcell i

/-- The enriched action `Sq(f, g) ⟶ [Y⁺(f), Y⁺(g)]` of one weighted
cell-attachment stage. -/
def weightedStepEnrichedMap (f g : Arrow C) :
    enrichedSquareHom V f.hom g.hom ⟶ (weightedStepObj φ T f ⟶[V] weightedStepObj φ T g) :=
  weightedStepEHomLift φ T S
    (enrichedSquareFst V f.hom g.hom ≫ eHomWhiskerLeft V f.left (weightedStepLeft φ T g))
    (fun i ↦ (T.equiv (B i)).symm
      (enrichedSquareComp V (φ i) f.hom g.hom ≫
        T.unit (B i) (enrichedSquareHom V (φ i) g.hom) ≫
        eHomWhiskerLeft V (B i) (weightedStepCell φ T i g)))
    (fun i ↦ by
      apply (T.equiv (A i)).injective
      dsimp only [wAtt]
      rw [equiv_precomp_coefficientMap, Equiv.apply_symm_apply]
      have hlhs : T.equiv (A i)
          ((enrichedSquareFst V f.hom g.hom ≫ eHomWhiskerLeft V f.left (weightedStepLeft φ T g)) ≫
            eHomWhiskerRight V (wTop φ T i f) (weightedStepObj φ T g)) =
          enrichedSquareComp V (φ i) f.hom g.hom ≫ enrichedSquareFst V (φ i) g.hom ≫
            eHomWhiskerLeft V (A i) (weightedStepLeft φ T g) := by
        rw [Category.assoc, eHom_whisker_exchange, ← Category.assoc, T.equiv_postcomp,
          T.equiv_precomp, wTop, Equiv.apply_symm_apply, enrichedSquareComp_fst_assoc,
          Category.assoc]
      have hrhs : (enrichedSquareComp V (φ i) f.hom g.hom ≫
            T.unit (B i) (enrichedSquareHom V (φ i) g.hom) ≫
            eHomWhiskerLeft V (B i) (weightedStepCell φ T i g)) ≫
            eHomWhiskerRight V (φ i) (weightedStepObj φ T g) =
          enrichedSquareComp V (φ i) f.hom g.hom ≫ enrichedSquareFst V (φ i) g.hom ≫
            eHomWhiskerLeft V (A i) (weightedStepLeft φ T g) := by
        rw [Category.assoc, Category.assoc, eHom_whisker_exchange, ← T.unit_coefficientMap_assoc,
          ← eHomWhiskerLeft_comp]
        change _ ≫ T.unit (A i) _ ≫
          eHomWhiskerLeft V (A i) (wAtt φ T i g ≫ weightedStepCell φ T i g) = _
        rw [wAtt_comp_weightedStepCell, eHomWhiskerLeft_comp, ← Category.assoc (T.unit (A i) _),
          ← T.homEquiv_apply, wTop, Equiv.apply_symm_apply]
      rw [hlhs, hrhs])

@[reassoc]
theorem weightedStepEnrichedMap_left (f g : Arrow C) :
    weightedStepEnrichedMap φ T S f g ≫
      eHomWhiskerRight V (weightedStepLeft φ T f) (weightedStepObj φ T g) =
    enrichedSquareFst V f.hom g.hom ≫ eHomWhiskerLeft V f.left (weightedStepLeft φ T g) :=
  weightedStepEHomLift_left φ T S _ _ _

@[reassoc]
theorem weightedStepEnrichedMap_cell (f g : Arrow C) (i : ι) :
    weightedStepEnrichedMap φ T S f g ≫
      eHomWhiskerRight V (weightedStepCell φ T i f) (weightedStepObj φ T g) =
    (T.equiv (B i)).symm
      (enrichedSquareComp V (φ i) f.hom g.hom ≫
        T.unit (B i) (enrichedSquareHom V (φ i) g.hom) ≫
        eHomWhiskerLeft V (B i) (weightedStepCell φ T i g)) :=
  weightedStepEHomLift_cell φ T S _ _ _ i

@[reassoc]
theorem weightedStepEnrichedMap_right (f g : Arrow C) :
    weightedStepEnrichedMap φ T S f g ≫
      eHomWhiskerLeft V (weightedStepObj φ T f) (weightedStepRight φ T g) =
    enrichedSquareSnd V f.hom g.hom ≫
      eHomWhiskerRight V (weightedStepRight φ T f) g.right := by
  apply weightedStepEHom_ext φ T S
  · rw [Category.assoc, eHom_whisker_exchange, ← Category.assoc, weightedStepEnrichedMap_left,
      Category.assoc, ← eHomWhiskerLeft_comp, weightedStepLeft_comp_right,
      Category.assoc, ← eHomWhiskerRight_comp, weightedStepLeft_comp_right,
      enrichedSquareHom_condition]
  · intro i
    rw [Category.assoc, eHom_whisker_exchange, ← Category.assoc, weightedStepEnrichedMap_cell]
    apply (T.equiv (B i)).injective
    rw [T.equiv_postcomp, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
      ← eHomWhiskerLeft_comp, weightedStepCell_comp_right, ← T.homEquiv_apply, wBot,
      Equiv.apply_symm_apply, enrichedSquareComp_snd,
      Category.assoc, ← eHomWhiskerRight_comp, weightedStepCell_comp_right, T.equiv_precomp,
      wBot, Equiv.apply_symm_apply]

/-- The enriched square-to-square map `Sq(f, g) ⟶ Sq(stepR f, stepR g)`. -/
def weightedStepSquareMap (f g : Arrow C) :
    enrichedSquareHom V f.hom g.hom ⟶
      enrichedSquareHom V (weightedStepRight φ T f) (weightedStepRight φ T g) :=
  enrichedSquareLift V (weightedStepEnrichedMap φ T S f g) (enrichedSquareSnd V f.hom g.hom)
    (weightedStepEnrichedMap_right φ T S f g)

@[reassoc]
theorem weightedStepEnrichedMap_id (f : Arrow C) :
    enrichedSquareId V f.hom ≫ weightedStepEnrichedMap φ T S f f =
      eId V (weightedStepObj φ T f) := by
  apply weightedStepEHom_ext φ T S
  · rw [Category.assoc, weightedStepEnrichedMap_left, enrichedSquareId_fst_assoc,
      ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp,
      ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]
  · intro i
    rw [Category.assoc, weightedStepEnrichedMap_cell]
    apply (T.equiv (B i)).injective
    rw [T.equiv_natural_parameter, Equiv.apply_symm_apply]
    have hcompId : (enrichedSquareHom V (φ i) f.hom ◁ enrichedSquareId V f.hom) ≫
        enrichedSquareComp V (φ i) f.hom f.hom = (ρ_ _).hom := by
      apply enrichedSquareHom_ext V
      · rw [Category.assoc, enrichedSquareComp_fst, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, enrichedSquareId_fst,
          tensorHom_def', Category.assoc, whisker_exchange_assoc]
        apply (cancel_epi (ρ_ _).inv).1
        rw [Iso.inv_hom_id_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
      · rw [Category.assoc, enrichedSquareComp_snd, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, enrichedSquareId_snd,
          tensorHom_def', Category.assoc, whisker_exchange_assoc]
        apply (cancel_epi (ρ_ _).inv).1
        rw [Iso.inv_hom_id_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
    rw [← Category.assoc, hcompId]
    rw [T.equiv_precomp, T.homEquiv_apply]
    apply (cancel_epi (ρ_ _).inv).1
    rw [Iso.inv_hom_id_assoc, tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc,
      e_comp_id, Category.comp_id]

@[reassoc]
theorem weightedStepEnrichedMap_comp (f g k : Arrow C) :
    enrichedSquareComp V f.hom g.hom k.hom ≫ weightedStepEnrichedMap φ T S f k =
      (weightedStepEnrichedMap φ T S f g ⊗ₘ weightedStepEnrichedMap φ T S g k) ≫
        eComp V (weightedStepObj φ T f) (weightedStepObj φ T g) (weightedStepObj φ T k) := by
  apply weightedStepEHom_ext φ T S
  · rw [Category.assoc, weightedStepEnrichedMap_left, enrichedSquareComp_fst_assoc,
      Category.assoc, eComp_eHomWhiskerRight]
    calc
      (enrichedSquareFst V f.hom g.hom ⊗ₘ enrichedSquareFst V g.hom k.hom) ≫
          eComp V f.left g.left k.left ≫ eHomWhiskerLeft V f.left (weightedStepLeft φ T k)
          = (enrichedSquareFst V f.hom g.hom ⊗ₘ
              (enrichedSquareFst V g.hom k.hom ≫ eHomWhiskerLeft V g.left (weightedStepLeft φ T k))) ≫
              eComp V f.left g.left (weightedStepObj φ T k) := by
            rw [eComp_eHomWhiskerLeft, ← id_tensorHom,
              tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = (enrichedSquareFst V f.hom g.hom ⊗ₘ
            (weightedStepEnrichedMap φ T S g k ≫
              eHomWhiskerRight V (weightedStepLeft φ T g) (weightedStepObj φ T k))) ≫
            eComp V f.left g.left (weightedStepObj φ T k) := by
            rw [weightedStepEnrichedMap_left]
      _ = (enrichedSquareFst V f.hom g.hom ⊗ₘ weightedStepEnrichedMap φ T S g k) ≫
            ((f.left ⟶[V] g.left) ◁
              eHomWhiskerRight V (weightedStepLeft φ T g) (weightedStepObj φ T k) ≫
              eComp V f.left g.left (weightedStepObj φ T k)) := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = (enrichedSquareFst V f.hom g.hom ⊗ₘ weightedStepEnrichedMap φ T S g k) ≫
            (eHomWhiskerLeft V f.left (weightedStepLeft φ T g) ▷
              (weightedStepObj φ T g ⟶[V] weightedStepObj φ T k) ≫
              eComp V f.left (weightedStepObj φ T g) (weightedStepObj φ T k)) := by
            rw [EnrichedFunctorCategory.eComp_middle]
      _ = ((enrichedSquareFst V f.hom g.hom ≫
            eHomWhiskerLeft V f.left (weightedStepLeft φ T g)) ⊗ₘ
            weightedStepEnrichedMap φ T S g k) ≫
            eComp V f.left (weightedStepObj φ T g) (weightedStepObj φ T k) := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = ((weightedStepEnrichedMap φ T S f g ≫
            eHomWhiskerRight V (weightedStepLeft φ T f) (weightedStepObj φ T g)) ⊗ₘ
            weightedStepEnrichedMap φ T S g k) ≫
            eComp V f.left (weightedStepObj φ T g) (weightedStepObj φ T k) := by
            rw [weightedStepEnrichedMap_left]
      _ = (weightedStepEnrichedMap φ T S f g ⊗ₘ weightedStepEnrichedMap φ T S g k) ≫
            eHomWhiskerRight V (weightedStepLeft φ T f) (weightedStepObj φ T g) ▷
              (weightedStepObj φ T g ⟶[V] weightedStepObj φ T k) ≫
            eComp V f.left (weightedStepObj φ T g) (weightedStepObj φ T k) := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  · intro i
    rw [Category.assoc, weightedStepEnrichedMap_cell]
    apply (T.equiv (B i)).injective
    rw [T.equiv_natural_parameter, Equiv.apply_symm_apply]
    have hassoc : (enrichedSquareHom V (φ i) f.hom ◁ enrichedSquareComp V f.hom g.hom k.hom) ≫
        enrichedSquareComp V (φ i) f.hom k.hom =
        (α_ _ _ _).inv ≫ (enrichedSquareComp V (φ i) f.hom g.hom ▷ enrichedSquareHom V g.hom k.hom) ≫
          enrichedSquareComp V (φ i) g.hom k.hom := by
      apply enrichedSquareHom_ext V
      · simp only [Category.assoc, enrichedSquareComp_fst]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          enrichedSquareComp_fst, enrichedSquareComp_fst]
        conv_lhs =>
          rw [← Category.comp_id (enrichedSquareFst V (φ i) f.hom),
            ← tensorHom_comp_tensorHom_assoc, id_tensorHom, ← e_assoc]
        conv_rhs =>
          rw [← Category.comp_id (enrichedSquareFst V g.hom k.hom),
            ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
            ← associator_inv_naturality_assoc]
      · simp only [Category.assoc, enrichedSquareComp_snd]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          enrichedSquareComp_snd, enrichedSquareComp_snd]
        conv_lhs =>
          rw [← Category.comp_id (enrichedSquareSnd V (φ i) f.hom),
            ← tensorHom_comp_tensorHom_assoc, id_tensorHom, ← e_assoc]
        conv_rhs =>
          rw [← Category.comp_id (enrichedSquareSnd V g.hom k.hom),
            ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
            ← associator_inv_naturality_assoc]
    rw [← Category.assoc, hassoc, Category.assoc, Category.assoc]
    -- Rewrite RHS via `eComp_eHomWhiskerRight` and `T.equiv_comp`
    rw [Category.assoc, eComp_eHomWhiskerRight]
    have hrhs1 : ((weightedStepEnrichedMap φ T S f g ⊗ₘ weightedStepEnrichedMap φ T S g k) ≫
        eHomWhiskerRight V (weightedStepCell φ T i f) (weightedStepObj φ T g) ▷
          (weightedStepObj φ T g ⟶[V] weightedStepObj φ T k) ≫
        eComp V (T.tensor (B i) (enrichedSquareHom V (φ i) f.hom))
          (weightedStepObj φ T g) (weightedStepObj φ T k)) =
        ((weightedStepEnrichedMap φ T S f g ≫
          eHomWhiskerRight V (weightedStepCell φ T i f) (weightedStepObj φ T g)) ⊗ₘ
          weightedStepEnrichedMap φ T S g k) ≫
        eComp V (T.tensor (B i) (enrichedSquareHom V (φ i) f.hom))
          (weightedStepObj φ T g) (weightedStepObj φ T k) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [hrhs1, T.equiv_comp, weightedStepEnrichedMap_cell, Equiv.apply_symm_apply]
    congr 1
    calc
      (enrichedSquareComp V (φ i) f.hom g.hom ▷ enrichedSquareHom V g.hom k.hom) ≫
          enrichedSquareComp V (φ i) g.hom k.hom ≫
          T.unit (B i) (enrichedSquareHom V (φ i) k.hom) ≫
          eHomWhiskerLeft V (B i) (weightedStepCell φ T i k)
          = (enrichedSquareComp V (φ i) f.hom g.hom ▷ enrichedSquareHom V g.hom k.hom) ≫
              T.equiv (B i) (weightedStepEnrichedMap φ T S g k ≫
                eHomWhiskerRight V (weightedStepCell φ T i g) (weightedStepObj φ T k)) := by
            rw [weightedStepEnrichedMap_cell, Equiv.apply_symm_apply]
      _ = ((enrichedSquareComp V (φ i) f.hom g.hom ≫
              T.unit (B i) (enrichedSquareHom V (φ i) g.hom) ≫
              eHomWhiskerLeft V (B i) (weightedStepCell φ T i g)) ⊗ₘ
              weightedStepEnrichedMap φ T S g k) ≫
            eComp V (B i) (weightedStepObj φ T g) (weightedStepObj φ T k) := by
            rw [T.equiv_apply, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
            rw [← Category.comp_id (enrichedSquareComp V (φ i) f.hom g.hom ≫
                T.unit (B i) (enrichedSquareHom V (φ i) g.hom)),
              ← tensorHom_comp_tensorHom_assoc, id_tensorHom, ← EnrichedFunctorCategory.eComp_middle,
              ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]

/-! #### Transfinite iteration of the weighted step in `Over f.right` -/

/-- The successor structure in `Over f.right` iterating the single-stage
weighted cell attachment. -/
def weightedOverSuccStruct (f : Arrow C) : SuccStruct (Over f.right) where
  X₀ := Over.mk f.hom
  succ X := Over.mk (weightedStepRight φ T (Arrow.mk X.hom))
  toSucc X := Over.homMk (weightedStepLeft φ T (Arrow.mk X.hom))
    (weightedStepLeft_comp_right φ T (Arrow.mk X.hom))

section Transfinite

variable (κ : Cardinal.{w}) [Fact κ.IsRegular]

instance overHasColimitsOfSize (X : C) : HasColimitsOfSize.{w, w} (Over X) where
  has_colimits_of_shape _ _ := inferInstance

abbrev cardOrderBot : OrderBot κ.ord.ToType :=
  letI := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
  WellFoundedLT.toOrderBot _

attribute [local instance] cardOrderBot

/-- The ordinal index type `κ.ord.ToType` for transfinite weighted cell attachment. -/
abbrev WeightedIterIndex (κ : Cardinal.{w}) := κ.ord.ToType

/-- The transfinite diagram `κ.ord.ToType ⥤ Over f.right` of weighted stages. -/
def weightedIterDiagram (f : Arrow C) : WeightedIterIndex κ ⥤ Over f.right :=
  (weightedOverSuccStruct φ T f).iterationFunctor (WeightedIterIndex κ)

instance (f : Arrow C) : (weightedIterDiagram φ T κ f).IsWellOrderContinuous :=
  inferInstanceAs
    ((weightedOverSuccStruct φ T f).iterationFunctor (WeightedIterIndex κ)).IsWellOrderContinuous

instance (f : Arrow C) :
    (weightedIterDiagram φ T κ f ⋙ Over.forget f.right).IsWellOrderContinuous where
  nonempty_isColimit α hα :=
    ⟨isColimitOfPreserves (Over.forget f.right)
      ((weightedIterDiagram φ T κ f).isColimitOfIsWellOrderContinuous α hα)⟩

/-- The underlying object at ordinal stage `α < κ`. -/
def weightedIterObj (f : Arrow C) (α : WeightedIterIndex κ) : C :=
  ((weightedIterDiagram φ T κ f).obj α).left

/-- The structure map `Y_α(f) ⟶ f.right` at ordinal stage `α < κ`. -/
def weightedIterRight (f : Arrow C) (α : WeightedIterIndex κ) : weightedIterObj φ T κ f α ⟶ f.right :=
  ((weightedIterDiagram φ T κ f).obj α).hom

/-- The transition map `Y_{α₁}(f) ⟶ Y_{α₂}(f)` for `α₁ ≤ α₂ < κ`. -/
def weightedIterMap (f : Arrow C) {α₁ α₂ : WeightedIterIndex κ} (h₁₂ : α₁ ≤ α₂) :
    weightedIterObj φ T κ f α₁ ⟶ weightedIterObj φ T κ f α₂ :=
  ((weightedIterDiagram φ T κ f).map (homOfLE h₁₂)).left

@[simp]
theorem weightedIterMap_refl (f : Arrow C) (α : WeightedIterIndex κ) :
    weightedIterMap φ T κ f (le_refl α) = 𝟙 (weightedIterObj φ T κ f α) := by
  dsimp only [weightedIterMap]
  rw [show homOfLE (le_refl α) = 𝟙 α from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id]
  rfl

@[simp]
theorem weightedIterMap_comp (f : Arrow C) {α₁ α₂ α₃ : WeightedIterIndex κ}
    (h₁₂ : α₁ ≤ α₂) (h₂₃ : α₂ ≤ α₃) :
    weightedIterMap φ T κ f h₁₂ ≫ weightedIterMap φ T κ f h₂₃ =
      weightedIterMap φ T κ f (h₁₂.trans h₂₃) := by
  dsimp only [weightedIterMap]
  rw [show homOfLE (h₁₂.trans h₂₃) = homOfLE h₁₂ ≫ homOfLE h₂₃ from Subsingleton.elim _ _,
    Functor.map_comp]
  rfl

@[reassoc (attr := simp)]
theorem weightedIterMap_comp_right (f : Arrow C) {α₁ α₂ : WeightedIterIndex κ} (h₁₂ : α₁ ≤ α₂) :
    weightedIterMap φ T κ f h₁₂ ≫ weightedIterRight φ T κ f α₂ =
      weightedIterRight φ T κ f α₁ :=
  Over.w ((weightedIterDiagram φ T κ f).map (homOfLE h₁₂))

/-- The isomorphism `Y_⊥(f) ≅ f.left`. -/
def weightedIterBotIso (f : Arrow C) : weightedIterObj φ T κ f ⊥ ≅ f.left :=
  (Over.forget f.right).mapIso ((weightedOverSuccStruct φ T f).iterationFunctorObjBotIso (WeightedIterIndex κ))

/-- The isomorphism `Y_{succ α}(f) ≅ Y⁺(Y_α(f) ⟶ f.right)`. -/
def weightedIterSuccIso (f : Arrow C) (α : WeightedIterIndex κ) (hα : ¬ IsMax α) :
    weightedIterObj φ T κ f (Order.succ α) ≅
      weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)) :=
  (Over.forget f.right).mapIso ((weightedOverSuccStruct φ T f).iterationFunctorObjSuccIso α hα)

@[reassoc]
theorem weightedIterMap_succ (f : Arrow C) (α : WeightedIterIndex κ) (hα : ¬ IsMax α) :
    weightedIterMap φ T κ f (Order.le_succ α) =
      weightedStepLeft φ T (Arrow.mk (weightedIterRight φ T κ f α)) ≫
        (weightedIterSuccIso φ T κ f α hα).inv :=
  congrArg CommaMorphism.left ((weightedOverSuccStruct φ T f).iterationFunctor_map_succ α hα)

@[reassoc]
theorem weightedIterBotIso_hom_comp (f : Arrow C) :
    (weightedIterBotIso φ T κ f).hom ≫ f.hom = weightedIterRight φ T κ f ⊥ :=
  Over.w ((weightedOverSuccStruct φ T f).iterationFunctorObjBotIso (WeightedIterIndex κ)).hom

@[reassoc]
theorem weightedIterBotIso_inv_comp (f : Arrow C) :
    (weightedIterBotIso φ T κ f).inv ≫ weightedIterRight φ T κ f ⊥ = f.hom :=
  Over.w ((weightedOverSuccStruct φ T f).iterationFunctorObjBotIso (WeightedIterIndex κ)).inv

@[reassoc]
theorem weightedIterSuccIso_hom_comp (f : Arrow C) (α : WeightedIterIndex κ) (hα : ¬ IsMax α) :
    (weightedIterSuccIso φ T κ f α hα).hom ≫
      weightedStepRight φ T (Arrow.mk (weightedIterRight φ T κ f α)) =
    weightedIterRight φ T κ f (Order.succ α) :=
  Over.w ((weightedOverSuccStruct φ T f).iterationFunctorObjSuccIso α hα).hom

@[reassoc]
theorem weightedIterSuccIso_inv_comp (f : Arrow C) (α : WeightedIterIndex κ) (hα : ¬ IsMax α) :
    (weightedIterSuccIso φ T κ f α hα).inv ≫ weightedIterRight φ T κ f (Order.succ α) =
      weightedStepRight φ T (Arrow.mk (weightedIterRight φ T κ f α)) :=
  Over.w ((weightedOverSuccStruct φ T f).iterationFunctorObjSuccIso α hα).inv

/-- The final middle object `Y_κ(f) = colim_{α < κ} Y_α(f)` of the weighted
enriched small-object factorization. -/
def weightedFactorObj (f : Arrow C) : C :=
  ((weightedOverSuccStruct φ T f).iteration (WeightedIterIndex κ)).left

/-- The colimit leg `Y_α(f) ⟶ Y_κ(f)`. -/
def weightedIterIncl (f : Arrow C) (α : WeightedIterIndex κ) :
    weightedIterObj φ T κ f α ⟶ weightedFactorObj φ T κ f :=
  (colimit.ι (weightedIterDiagram φ T κ f) α).left

/-- The left factor `f.left ⟶ Y_κ(f)` of the weighted enriched factorization. -/
def weightedFactorLeft (f : Arrow C) : f.left ⟶ weightedFactorObj φ T κ f :=
  ((weightedOverSuccStruct φ T f).ιIteration (WeightedIterIndex κ)).left

/-- The right factor `Y_κ(f) ⟶ f.right` of the weighted enriched factorization. -/
def weightedFactorRight (f : Arrow C) : weightedFactorObj φ T κ f ⟶ f.right :=
  ((weightedOverSuccStruct φ T f).iteration (WeightedIterIndex κ)).hom

@[reassoc (attr := simp)]
theorem weightedFactor_fac (f : Arrow C) :
    weightedFactorLeft φ T κ f ≫ weightedFactorRight φ T κ f = f.hom :=
  Over.w ((weightedOverSuccStruct φ T f).ιIteration (WeightedIterIndex κ))

@[reassoc (attr := simp)]
theorem weightedIterIncl_comp_right (f : Arrow C) (α : WeightedIterIndex κ) :
    weightedIterIncl φ T κ f α ≫ weightedFactorRight φ T κ f =
      weightedIterRight φ T κ f α :=
  Over.w (colimit.ι (weightedIterDiagram φ T κ f) α)

@[reassoc]
theorem weightedIterMap_comp_incl (f : Arrow C) {α₁ α₂ : WeightedIterIndex κ} (h₁₂ : α₁ ≤ α₂) :
    weightedIterMap φ T κ f h₁₂ ≫ weightedIterIncl φ T κ f α₂ =
      weightedIterIncl φ T κ f α₁ :=
  congrArg CommaMorphism.left (colimit.w (weightedIterDiagram φ T κ f) (homOfLE h₁₂))

/-- The left factor `f.left ⟶ Y_κ(f)` belongs to `weakSaturation (ofHoms φ)`
whenever all tensored generators `W ⊙ φ_i` belong to `weakSaturation (ofHoms φ)`. -/
theorem weightedFactorLeft_mem_weakSaturation
    (hTensor : ∀ (W : V) (i : ι),
      weakSaturation.{w} (MorphismProperty.ofHoms φ) ((T.tensorCoefficient W).map (φ i)))
    (f : Arrow C) :
    weakSaturation.{w} (MorphismProperty.ofHoms φ) (weightedFactorLeft φ T κ f) := by
  let W := weakSaturation.{w} (MorphismProperty.ofHoms φ)
  have htc : W.TransfiniteCompositionOfShape (WeightedIterIndex κ) (weightedFactorLeft φ T κ f) :=
    { F := weightedIterDiagram φ T κ f ⋙ Over.forget f.right
      isoBot := weightedIterBotIso φ T κ f
      incl := Functor.whiskerRight (colimit.cocone (weightedIterDiagram φ T κ f)).ι
        (Over.forget f.right)
      isColimit := isColimitOfPreserves (Over.forget f.right) (colimit.isColimit _)
      fac := rfl
      map_mem α hα := by
        change W (weightedIterMap φ T κ f (Order.le_succ α))
        rw [weightedIterMap_succ φ T κ f α hα]
        exact (W.arrow_iso_iff (Arrow.isoMk
          (f := Arrow.mk (weightedStepLeft φ T (Arrow.mk (weightedIterRight φ T κ f α))))
          (g := Arrow.mk (weightedStepLeft φ T (Arrow.mk (weightedIterRight φ T κ f α)) ≫
            (weightedIterSuccIso φ T κ f α hα).inv))
          (Iso.refl _) (weightedIterSuccIso φ T κ f α hα).symm (by simp))).1
          (weightedStepLeft_mem_weakSaturation φ T hTensor _) }
  exact W.transfiniteCompositionsOfShape_le (WeightedIterIndex κ) _ ⟨htc⟩

/-- The right factor `Y_κ(f) ⟶ f.right` has the ordinary right lifting property
against every generator `φ i` when all domains `A i` are `κ`-presentable. -/
theorem weightedFactorRight_mem_rlp
    (hA : ∀ i : ι, IsCardinalPresentable (A i) κ)
    (f : Arrow C) :
    (MorphismProperty.ofHoms φ).rlp (weightedFactorRight φ T κ f) := by
  intro U Y g hg
  cases hg with
  | mk i =>
    constructor
    intro u v sq
    have : IsCardinalPresentable (A i) κ := hA i
    have : NoMaxOrder (WeightedIterIndex κ) :=
      Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
    have hcol : IsColimit ((Over.forget f.right).mapCocone
        (colimit.cocone (weightedIterDiagram φ T κ f))) :=
      isColimitOfPreserves (Over.forget f.right) (colimit.isColimit _)
    obtain ⟨α, uα, huα⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcol u
    change uα ≫ weightedIterIncl φ T κ f α = u at huα
    have hsqα : CommSq uα (φ i) (weightedIterRight φ T κ f α) v :=
      ⟨by
        rw [← weightedIterIncl_comp_right φ T κ f α, ← Category.assoc, huα, sq.w]⟩
    let dStep : B i ⟶ weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)) :=
      weightedStepLift φ T hsqα
    let hα : ¬ IsMax α := not_isMax α
    let lift : B i ⟶ weightedFactorObj φ T κ f :=
      dStep ≫ (weightedIterSuccIso φ T κ f α hα).inv ≫
        weightedIterIncl φ T κ f (Order.succ α)
    refine ⟨⟨{ l := lift, fac_left := ?_, fac_right := ?_ }⟩⟩
    · dsimp only [lift]
      rw [← Category.assoc, weightedStepLift_fac_left φ T hsqα, Category.assoc,
        ← Category.assoc (weightedStepLeft _ _ _), ← weightedIterMap_succ φ T κ f α hα,
        weightedIterMap_comp_incl, huα]
    · dsimp only [lift]
      rw [Category.assoc, Category.assoc, weightedIterIncl_comp_right,
        weightedIterSuccIso_inv_comp, weightedStepLift_fac_right φ T hsqα]

/-! #### Stage-by-stage enriched action `Sq(f, g) ⟶ [Y_α(f), Y_α(g)]` -/

/-- Coherent family of enriched maps `Sq(f, g) ⟶ [Y_β(f), Y_β(g)]` up to ordinal
stage `α < κ`. -/
structure StageEnrichedMap (f g : Arrow C) (α : WeightedIterIndex κ) where
  map (β : WeightedIterIndex κ) (hβ : β ≤ α) :
    enrichedSquareHom V f.hom g.hom ⟶ (weightedIterObj φ T κ f β ⟶[V] weightedIterObj φ T κ g β)
  map_bot :
    map ⊥ bot_le =
      enrichedSquareFst V f.hom g.hom ≫
        eHomWhiskerRight V (weightedIterBotIso φ T κ f).hom g.left ≫
        eHomWhiskerLeft V (weightedIterObj φ T κ f ⊥) (weightedIterBotIso φ T κ g).inv
  map_right (β : WeightedIterIndex κ) (hβ : β ≤ α) :
    map β hβ ≫ eHomWhiskerLeft V (weightedIterObj φ T κ f β) (weightedIterRight φ T κ g β) =
      enrichedSquareSnd V f.hom g.hom ≫ eHomWhiskerRight V (weightedIterRight φ T κ f β) g.right
  map_transition {β₁ β₂ : WeightedIterIndex κ} (h₁₂ : β₁ ≤ β₂) (h₂ : β₂ ≤ α) :
    map β₁ (h₁₂.trans h₂) ≫
      eHomWhiskerLeft V (weightedIterObj φ T κ f β₁) (weightedIterMap φ T κ g h₁₂) =
    map β₂ h₂ ≫
      eHomWhiskerRight V (weightedIterMap φ T κ f h₁₂) (weightedIterObj φ T κ g β₂)
  map_succ (β : WeightedIterIndex κ) (hβ : ¬ IsMax β) (hsucc : Order.succ β ≤ α) :
    map (Order.succ β) hsucc ≫
      eHomWhiskerRight V (weightedIterSuccIso φ T κ f β hβ).inv _ ≫
      eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g β hβ).hom =
    enrichedSquareLift V (map β ((Order.le_succ β).trans hsucc))
      (enrichedSquareSnd V f.hom g.hom) (map_right β _) ≫
      weightedStepEnrichedMap φ T S
        (Arrow.mk (weightedIterRight φ T κ f β))
        (Arrow.mk (weightedIterRight φ T κ g β))

theorem stageEnrichedMap_unique {f g : Arrow C} {α₁ α₂ : WeightedIterIndex κ}
    (s₁ : StageEnrichedMap φ T S κ f g α₁) (s₂ : StageEnrichedMap φ T S κ f g α₂)
    (β : WeightedIterIndex κ) (h₁ : β ≤ α₁) (h₂ : β ≤ α₂) :
    s₁.map β h₁ = s₂.map β h₂ := by
  induction β using SuccOrder.limitRecOn with
  | isMin β hβ =>
    have hbot : β = ⊥ := le_antisymm (hβ bot_le) bot_le
    subst hbot
    rw [s₁.map_bot, s₂.map_bot]
  | succ β hβ ih =>
    have hstep := ih ((Order.le_succ β).trans h₁) ((Order.le_succ β).trans h₂)
    have eq1 := s₁.map_succ β hβ h₁
    have eq2 := s₂.map_succ β hβ h₂
    have hcomb : s₁.map (Order.succ β) h₁ ≫
        eHomWhiskerRight V (weightedIterSuccIso φ T κ f β hβ).inv _ ≫
        eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g β hβ).hom =
      s₂.map (Order.succ β) h₂ ≫
        eHomWhiskerRight V (weightedIterSuccIso φ T κ f β hβ).inv _ ≫
        eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g β hβ).hom := by
      rw [eq1, eq2]
      simp only [hstep]
    -- Cancel the two whisker isomorphisms
    have hL : IsIso (eHomWhiskerLeft V
        (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f β)))
        (weightedIterSuccIso φ T κ g β hβ).hom) := by
      exact ⟨⟨eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g β hβ).inv,
        by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id],
        by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id]⟩⟩
    have hR : IsIso (eHomWhiskerRight V
        (weightedIterSuccIso φ T κ f β hβ).inv
        (weightedIterObj φ T κ g (Order.succ β))) := by
      exact ⟨⟨eHomWhiskerRight V (weightedIterSuccIso φ T κ f β hβ).hom _,
        by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id],
        by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id]⟩⟩
    rw [← Category.assoc, ← Category.assoc] at hcomb
    exact (cancel_mono _).1 ((cancel_mono _).1 hcomb)
  | isSuccLimit β hβ ih =>
    let : ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ g β)).IsRightAdjoint :=
      (S.cotensorParameterAdjunction (weightedIterObj φ T κ g β)).isRightAdjoint
    have hcol : IsColimit ((Over.forget f.right).mapCocone
        ((Set.principalSegIio β).cocone (weightedIterDiagram φ T κ f))) :=
      isColimitOfPreserves (Over.forget f.right)
        ((weightedIterDiagram φ T κ f).isColimitOfIsWellOrderContinuous β hβ)
    have hlim := isLimitOfPreserves
      ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ g β)) hcol.op
    apply hlim.hom_ext
    rintro ⟨⟨γ, hγ⟩⟩
    change s₁.map β h₁ ≫ eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _ =
      s₂.map β h₂ ≫ eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _
    rw [← s₁.map_transition hγ.le h₁, ← s₂.map_transition hγ.le h₂,
      ih γ hγ (hγ.le.trans h₁) (hγ.le.trans h₂)]

theorem stageEnrichedMap_nonempty (f g : Arrow C) (α : WeightedIterIndex κ) :
    Nonempty (StageEnrichedMap φ T S κ f g α) := by
  induction α using SuccOrder.limitRecOn with
  | isMin α hα =>
    have hbot : α = ⊥ := le_antisymm (hα bot_le) bot_le
    subst hbot
    refine ⟨{
      map := fun β hβ ↦ by
        have h : β = ⊥ := le_antisymm hβ bot_le
        subst h
        exact enrichedSquareFst V f.hom g.hom ≫
          eHomWhiskerRight V (weightedIterBotIso φ T κ f).hom g.left ≫
          eHomWhiskerLeft V (weightedIterObj φ T κ f ⊥) (weightedIterBotIso φ T κ g).inv
      map_bot := rfl
      map_right := fun β hβ ↦ by
        have h : β = ⊥ := le_antisymm hβ bot_le
        subst h
        dsimp
        rw [Category.assoc, Category.assoc, ← eHomWhiskerLeft_comp,
          weightedIterBotIso_inv_comp, ← eHom_whisker_exchange, ← Category.assoc,
          enrichedSquareHom_condition, Category.assoc, ← eHomWhiskerRight_comp,
          weightedIterBotIso_hom_comp]
      map_transition := fun {β₁ β₂} h₁₂ h₂ ↦ by
        have h1 : β₁ = ⊥ := le_antisymm (h₁₂.trans h₂) bot_le
        have h2 : β₂ = ⊥ := le_antisymm h₂ bot_le
        subst h1; subst h2
        have hm1 : weightedIterMap φ T κ f h₁₂ = 𝟙 _ :=
          congrArg CommaMorphism.left ((weightedIterDiagram φ T κ f).map_id ⊥)
        have hm2 : weightedIterMap φ T κ g h₁₂ = 𝟙 _ :=
          congrArg CommaMorphism.left ((weightedIterDiagram φ T κ g).map_id ⊥)
        simp only [hm1, hm2, eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id]
      map_succ := fun β hβ hsucc ↦
        ((Order.lt_succ_of_not_isMax hβ).not_ge (hsucc.trans bot_le)).elim }⟩
  | succ α hα ih =>
    obtain ⟨s⟩ := ih
    let mSucc : enrichedSquareHom V f.hom g.hom ⟶
        (weightedIterObj φ T κ f (Order.succ α) ⟶[V] weightedIterObj φ T κ g (Order.succ α)) :=
      enrichedSquareLift V (s.map α le_rfl) (enrichedSquareSnd V f.hom g.hom) (s.map_right α le_rfl) ≫
        weightedStepEnrichedMap φ T S
          (Arrow.mk (weightedIterRight φ T κ f α))
          (Arrow.mk (weightedIterRight φ T κ g α)) ≫
        eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).hom _ ≫
        eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g α hα).inv
    have hmSucc_right : mSucc ≫
        eHomWhiskerLeft V (weightedIterObj φ T κ f (Order.succ α))
          (weightedIterRight φ T κ g (Order.succ α)) =
        enrichedSquareSnd V f.hom g.hom ≫
          eHomWhiskerRight V (weightedIterRight φ T κ f (Order.succ α)) g.right := by
      dsimp only [mSucc]
      rw [Category.assoc, Category.assoc, Category.assoc, ← eHomWhiskerLeft_comp,
        weightedIterSuccIso_inv_comp, ← eHom_whisker_exchange, ← Category.assoc,
        Category.assoc (enrichedSquareLift _ _ _ _), weightedStepEnrichedMap_right_assoc]
      dsimp only [Arrow.mk_hom, Arrow.mk_right]
      rw [enrichedSquareLift_snd_assoc, ← eHomWhiskerRight_comp, weightedIterSuccIso_hom_comp]
    have hmSucc_step : s.map α le_rfl ≫
        eHomWhiskerLeft V (weightedIterObj φ T κ f α) (weightedIterMap φ T κ g (Order.le_succ α)) =
        mSucc ≫ eHomWhiskerRight V (weightedIterMap φ T κ f (Order.le_succ α))
          (weightedIterObj φ T κ g (Order.succ α)) := by
      dsimp only [mSucc]
      rw [weightedIterMap_succ φ T κ f α hα, weightedIterMap_succ φ T κ g α hα]
      rw [eHomWhiskerRight_comp, Category.assoc, Category.assoc, Category.assoc]
      rw [← Category.assoc (eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g α hα).inv),
        eHom_whisker_exchange, Category.assoc,
        ← Category.assoc (eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).hom _),
        ← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id, Category.id_comp,
        eHom_whisker_exchange, ← Category.assoc (weightedStepEnrichedMap _ _ _ _ _),
        weightedStepEnrichedMap_left]
      dsimp only [Arrow.mk_hom, Arrow.mk_left]
      rw [← Category.assoc, enrichedSquareLift_fst_assoc, Category.assoc, ← eHomWhiskerLeft_comp]
    classical
    refine ⟨{
      map := fun β hβ ↦
        if h : β ≤ α then s.map β h
        else by
          have heq : β = Order.succ α := le_antisymm hβ (Order.succ_le_of_lt (lt_of_not_ge h))
          exact heq ▸ mSucc
      map_bot := by simp [s.map_bot]
      map_right := fun β hβ ↦ by
        split_ifs with h
        · exact s.map_right β h
        · have heq : β = Order.succ α := le_antisymm hβ (Order.succ_le_of_lt (lt_of_not_ge h))
          subst heq
          exact hmSucc_right
      map_transition := fun {β₁ β₂} h₁₂ h₂ ↦ by
        by_cases h2 : β₂ ≤ α
        · have h1 : β₁ ≤ α := h₁₂.trans h2
          simp only [h1, h2, ↓reduceDIte]
          exact s.map_transition h₁₂ h2
        · have heq2 : β₂ = Order.succ α := le_antisymm h₂ (Order.succ_le_of_lt (lt_of_not_ge h2))
          subst heq2
          by_cases h1 : β₁ ≤ α
          · simp only [h1, h2, ↓reduceDIte]
            have hfcomp : weightedIterMap φ T κ f h₁₂ =
                weightedIterMap φ T κ f h1 ≫ weightedIterMap φ T κ f (Order.le_succ α) := by
              change ((weightedIterDiagram φ T κ f).map (homOfLE h1 ≫ homOfLE (Order.le_succ α))).left = _
              rw [(weightedIterDiagram φ T κ f).map_comp]; rfl
            have hgcomp : weightedIterMap φ T κ g h₁₂ =
                weightedIterMap φ T κ g h1 ≫ weightedIterMap φ T κ g (Order.le_succ α) := by
              change ((weightedIterDiagram φ T κ g).map (homOfLE h1 ≫ homOfLE (Order.le_succ α))).left = _
              rw [(weightedIterDiagram φ T κ g).map_comp]; rfl
            rw [hfcomp, hgcomp, eHomWhiskerLeft_comp, eHomWhiskerRight_comp,
              ← Category.assoc, s.map_transition h1 le_rfl, Category.assoc,
              ← eHom_whisker_exchange, ← Category.assoc, hmSucc_step, Category.assoc]
          · have heq1 : β₁ = Order.succ α :=
              le_antisymm h₁₂ (Order.succ_le_of_lt (lt_of_not_ge h1))
            subst heq1
            simp only [h1, ↓reduceDIte]
            have hm1 : weightedIterMap φ T κ f h₁₂ = 𝟙 _ :=
              congrArg CommaMorphism.left ((weightedIterDiagram φ T κ f).map_id _)
            have hm2 : weightedIterMap φ T κ g h₁₂ = 𝟙 _ :=
              congrArg CommaMorphism.left ((weightedIterDiagram φ T κ g).map_id _)
            simp only [hm1, hm2, eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id]
      map_succ := fun β hβ hsucc ↦ by
        by_cases h : Order.succ β ≤ α
        · have hβle : β ≤ α := (Order.le_succ β).trans h
          simp only [h, hβle, ↓reduceDIte]
          exact s.map_succ β hβ h
        · have heq : Order.succ β = Order.succ α :=
            le_antisymm hsucc (Order.succ_le_of_lt (lt_of_not_ge h))
          have hβα : β = α := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact h (Order.succ_le_of_lt hlt)
            · exact (Order.succ_le_of_lt hgt).not_gt (heq ▸ Order.lt_succ_of_not_isMax hβ)
          subst hβα
          simp only [h, le_rfl, ↓reduceDIte]
          dsimp only [mSucc]
          rw [Category.assoc, Category.assoc, Category.assoc,
            ← Category.assoc (eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g β hα).inv),
            eHom_whisker_exchange, Category.assoc,
            ← Category.assoc (eHomWhiskerRight V (weightedIterSuccIso φ T κ f β hα).hom _),
            ← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id, Category.id_comp,
            ← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id, Category.comp_id] }⟩
  | isSuccLimit α hα ih =>
    classical
    let s (β : WeightedIterIndex κ) (hβ : β < α) : StageEnrichedMap φ T S κ f g β := (ih β hβ).some
    let : ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ g α)).IsRightAdjoint :=
      (S.cotensorParameterAdjunction (weightedIterObj φ T κ g α)).isRightAdjoint
    have hcol : IsColimit ((Over.forget f.right).mapCocone
        ((Set.principalSegIio α).cocone (weightedIterDiagram φ T κ f))) :=
      isColimitOfPreserves (Over.forget f.right)
        ((weightedIterDiagram φ T κ f).isColimitOfIsWellOrderContinuous α hα)
    have hlim := isLimitOfPreserves
      ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ g α)) hcol.op
    let cone : Cone (((Set.principalSegIio α).monotone.functor ⋙
        weightedIterDiagram φ T κ f ⋙ Over.forget f.right).op ⋙
        (eHomFunctor V C).flip.obj (weightedIterObj φ T κ g α)) :=
      { pt := enrichedSquareHom V f.hom g.hom
        π :=
          { app γ := (s γ.unop.1 γ.unop.2).map γ.unop.1 le_rfl ≫
              eHomWhiskerLeft V _ (weightedIterMap φ T κ g γ.unop.2.le)
            naturality γ₁ γ₂ u := by
              rcases γ₁ with ⟨⟨b₁, hb₁⟩⟩; rcases γ₂ with ⟨⟨b₂, hb₂⟩⟩
              have hle : b₂ ≤ b₁ := leOfHom u.unop
              change 𝟙 _ ≫ _ = ((s b₁ hb₁).map b₁ le_rfl ≫
                eHomWhiskerLeft V _ (weightedIterMap φ T κ g hb₁.le)) ≫
                eHomWhiskerRight V (weightedIterMap φ T κ f hle) _
              rw [Category.id_comp, Category.assoc, eHom_whisker_exchange, ← Category.assoc,
                ← (s b₁ hb₁).map_transition hle le_rfl,
                stageEnrichedMap_unique φ T S κ (s b₁ hb₁) (s b₂ hb₂) b₂ hle le_rfl,
                Category.assoc, ← eHomWhiskerLeft_comp]
              congr 2
              change ((weightedIterDiagram φ T κ g).map (homOfLE hle ≫ homOfLE hb₁.le)).left = _
              rw [(weightedIterDiagram φ T κ g).map_comp]; rfl } }
    let mLim : enrichedSquareHom V f.hom g.hom ⟶
        (weightedIterObj φ T κ f α ⟶[V] weightedIterObj φ T κ g α) :=
      hlim.lift cone
    have hmLim_fac (γ : WeightedIterIndex κ) (hγ : γ < α) :
        mLim ≫ eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _ =
          (s γ hγ).map γ le_rfl ≫ eHomWhiskerLeft V _ (weightedIterMap φ T κ g hγ.le) :=
      hlim.fac cone (op ⟨γ, hγ⟩)
    have hmLim_right : mLim ≫
        eHomWhiskerLeft V (weightedIterObj φ T κ f α) (weightedIterRight φ T κ g α) =
        enrichedSquareSnd V f.hom g.hom ≫
          eHomWhiskerRight V (weightedIterRight φ T κ f α) g.right := by
      let : ((eHomFunctor V C).flip.obj g.right).IsRightAdjoint :=
        (S.cotensorParameterAdjunction g.right).isRightAdjoint
      have hlimR := isLimitOfPreserves ((eHomFunctor V C).flip.obj g.right) hcol.op
      apply hlimR.hom_ext
      rintro ⟨⟨γ, hγ⟩⟩
      change (mLim ≫ eHomWhiskerLeft V _ (weightedIterRight φ T κ g α)) ≫
          eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) g.right =
        (enrichedSquareSnd V f.hom g.hom ≫ eHomWhiskerRight V (weightedIterRight φ T κ f α) g.right) ≫
          eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) g.right
      rw [Category.assoc, eHom_whisker_exchange, ← Category.assoc, hmLim_fac γ hγ,
        Category.assoc, ← eHomWhiskerLeft_comp, weightedIterMap_comp_right,
        (s γ hγ).map_right γ le_rfl, Category.assoc, ← eHomWhiskerRight_comp,
        weightedIterMap_comp_right]
    refine ⟨{
      map := fun β hβ ↦
        if h : β < α then (s β h).map β le_rfl
        else by
          have heq : β = α := le_antisymm hβ (le_of_not_gt h)
          exact heq ▸ mLim
      map_bot := by
        have hbot : ⊥ < α := hα.bot_lt
        simp only [hbot, ↓reduceDIte]
        exact (s ⊥ hbot).map_bot
      map_right := fun β hβ ↦ by
        split_ifs with h
        · exact (s β h).map_right β le_rfl
        · have heq : β = α := le_antisymm hβ (le_of_not_gt h)
          subst heq
          exact hmLim_right
      map_transition := fun {β₁ β₂} h₁₂ h₂ ↦ by
        by_cases h2 : β₂ < α
        · have h1 : β₁ < α := lt_of_le_of_lt h₁₂ h2
          simp only [h1, h2, ↓reduceDIte]
          rw [← stageEnrichedMap_unique φ T S κ (s β₂ h2) (s β₁ h1) β₁ h₁₂ le_rfl]
          exact (s β₂ h2).map_transition h₁₂ le_rfl
        · have heq2 : β₂ = α := le_antisymm h₂ (le_of_not_gt h2)
          by_cases h1 : β₁ < α
          · subst heq2
            simp only [h1, lt_irrefl, ↓reduceDIte]
            exact (hmLim_fac β₁ h1).symm
          · have heq1 : β₁ = α := le_antisymm (h₁₂.trans h₂) (le_of_not_gt h1)
            subst heq2; subst heq1
            simp only [lt_irrefl, ↓reduceDIte]
            have hm1 : weightedIterMap φ T κ f h₁₂ = 𝟙 _ :=
              congrArg CommaMorphism.left ((weightedIterDiagram φ T κ f).map_id _)
            have hm2 : weightedIterMap φ T κ g h₁₂ = 𝟙 _ :=
              congrArg CommaMorphism.left ((weightedIterDiagram φ T κ g).map_id _)
            simp only [hm1, hm2, eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id]
      map_succ := fun β hβ hsucc ↦ by
        have hlt : Order.succ β < α := by
          rcases lt_or_eq_of_le hsucc with hlt | heq
          · exact hlt
          · exact ((hα.succ_lt ((Order.lt_succ_of_not_isMax hβ).trans_eq heq)).ne heq).elim
        have hβlt : β < α := (Order.lt_succ_of_not_isMax hβ).trans hlt
        simp only [hlt, hβlt, ↓reduceDIte]
        have heqβ : (s β hβlt).map β le_rfl = (s (Order.succ β) hlt).map β (Order.le_succ β) :=
          stageEnrichedMap_unique φ T S κ (s β hβlt) (s (Order.succ β) hlt) β le_rfl (Order.le_succ β)
        rw [(s (Order.succ β) hlt).map_succ β hβ le_rfl]
        congr 2
        exact heqβ.symm }⟩

/-- The canonical enriched map at stage `α < κ`. -/
def stageEnrichedMapAt (f g : Arrow C) (α : WeightedIterIndex κ) :
    enrichedSquareHom V f.hom g.hom ⟶ (weightedIterObj φ T κ f α ⟶[V] weightedIterObj φ T κ g α) :=
  (stageEnrichedMap_nonempty φ T S κ f g α).some.map α le_rfl

theorem stageEnrichedMapAt_eq {f g : Arrow C} {α β : WeightedIterIndex κ} (hβ : β ≤ α)
    (s : StageEnrichedMap φ T S κ f g α) :
    s.map β hβ = stageEnrichedMapAt φ T S κ f g β :=
  stageEnrichedMap_unique φ T S κ s (stageEnrichedMap_nonempty φ T S κ f g β).some β hβ le_rfl

theorem stageEnrichedMapAt_bot (f g : Arrow C) :
    stageEnrichedMapAt φ T S κ f g ⊥ =
      enrichedSquareFst V f.hom g.hom ≫
        eHomWhiskerRight V (weightedIterBotIso φ T κ f).hom g.left ≫
        eHomWhiskerLeft V (weightedIterObj φ T κ f ⊥) (weightedIterBotIso φ T κ g).inv :=
  (stageEnrichedMap_nonempty φ T S κ f g ⊥).some.map_bot

theorem stageEnrichedMapAt_right (f g : Arrow C) (α : WeightedIterIndex κ) :
    stageEnrichedMapAt φ T S κ f g α ≫
      eHomWhiskerLeft V (weightedIterObj φ T κ f α) (weightedIterRight φ T κ g α) =
    enrichedSquareSnd V f.hom g.hom ≫ eHomWhiskerRight V (weightedIterRight φ T κ f α) g.right :=
  (stageEnrichedMap_nonempty φ T S κ f g α).some.map_right α le_rfl

theorem stageEnrichedMapAt_transition (f g : Arrow C) {α₁ α₂ : WeightedIterIndex κ} (h₁₂ : α₁ ≤ α₂) :
    stageEnrichedMapAt φ T S κ f g α₁ ≫
      eHomWhiskerLeft V (weightedIterObj φ T κ f α₁) (weightedIterMap φ T κ g h₁₂) =
    stageEnrichedMapAt φ T S κ f g α₂ ≫
      eHomWhiskerRight V (weightedIterMap φ T κ f h₁₂) (weightedIterObj φ T κ g α₂) := by
  have h := (stageEnrichedMap_nonempty φ T S κ f g α₂).some.map_transition h₁₂ le_rfl
  rwa [stageEnrichedMapAt_eq φ T S κ h₁₂] at h

theorem stageEnrichedMapAt_succ (f g : Arrow C) (α : WeightedIterIndex κ) (hα : ¬ IsMax α) :
    stageEnrichedMapAt φ T S κ f g (Order.succ α) ≫
      eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).inv _ ≫
      eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g α hα).hom =
    enrichedSquareLift V (stageEnrichedMapAt φ T S κ f g α)
      (enrichedSquareSnd V f.hom g.hom) (stageEnrichedMapAt_right φ T S κ f g α) ≫
      weightedStepEnrichedMap φ T S
        (Arrow.mk (weightedIterRight φ T κ f α))
        (Arrow.mk (weightedIterRight φ T κ g α)) := by
  have h := (stageEnrichedMap_nonempty φ T S κ f g (Order.succ α)).some.map_succ α hα le_rfl
  change (stageEnrichedMap_nonempty φ T S κ f g (Order.succ α)).some.map (Order.succ α) le_rfl ≫
      _ = _
  rw [h]
  congr 2
  exact stageEnrichedMapAt_eq φ T S κ (Order.le_succ α) _

theorem stageEnrichedMapAt_id (f : Arrow C) (α : WeightedIterIndex κ) :
    enrichedSquareId V f.hom ≫ stageEnrichedMapAt φ T S κ f f α =
      eId V (weightedIterObj φ T κ f α) := by
  induction α using SuccOrder.limitRecOn with
  | isMin α hα =>
    have hbot : α = ⊥ := le_antisymm (hα bot_le) bot_le
    subst hbot
    rw [stageEnrichedMapAt_bot, enrichedSquareId_fst_assoc, ← eHomEquiv_id,
      ← Category.assoc, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id,
      ← eHomEquiv_comp_eHomWhiskerLeft, Iso.hom_inv_id, eHomEquiv_id]
  | succ α hα ih =>
    have hstep := congrArg (enrichedSquareId V f.hom ≫ ·) (stageEnrichedMapAt_succ φ T S κ f f α hα)
    have hlhs : enrichedSquareId V f.hom ≫
        enrichedSquareLift V (stageEnrichedMapAt φ T S κ f f α) (enrichedSquareSnd V f.hom f.hom)
          (stageEnrichedMapAt_right φ T S κ f f α) =
        enrichedSquareId V (weightedIterRight φ T κ f α) := by
      apply enrichedSquareHom_ext V <;> simp [ih]
    rw [← Category.assoc (enrichedSquareId V f.hom) (enrichedSquareLift _ _ _ _),
      hlhs] at hstep
    have hwid := weightedStepEnrichedMap_id φ T S (Arrow.mk (weightedIterRight φ T κ f α))
    dsimp only [Arrow.mk_hom] at hwid
    rw [hwid] at hstep
    have hrhs : eId V (weightedIterObj φ T κ f (Order.succ α)) ≫
        eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).inv _ ≫
        eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ f α hα).hom =
        eId V (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α))) := by
      rw [← eHomEquiv_id, ← Category.assoc, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id,
        ← eHomEquiv_comp_eHomWhiskerLeft, Iso.inv_hom_id, eHomEquiv_id]
    rw [← hrhs] at hstep
    have hL : IsIso (eHomWhiskerLeft V
        (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
        (weightedIterSuccIso φ T κ f α hα).hom) :=
      ⟨⟨eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ f α hα).inv,
        by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id],
        by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id]⟩⟩
    have hR : IsIso (eHomWhiskerRight V
        (weightedIterSuccIso φ T κ f α hα).inv
        (weightedIterObj φ T κ f (Order.succ α))) :=
      ⟨⟨eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).hom _,
        by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id],
        by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id]⟩⟩
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at hstep
    exact (cancel_mono _).1 ((cancel_mono _).1 hstep)
  | isSuccLimit α hα ih =>
    let : ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ f α)).IsRightAdjoint :=
      (S.cotensorParameterAdjunction (weightedIterObj φ T κ f α)).isRightAdjoint
    have hcol : IsColimit ((Over.forget f.right).mapCocone
        ((Set.principalSegIio α).cocone (weightedIterDiagram φ T κ f))) :=
      isColimitOfPreserves (Over.forget f.right)
        ((weightedIterDiagram φ T κ f).isColimitOfIsWellOrderContinuous α hα)
    have hlim := isLimitOfPreserves
      ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ f α)) hcol.op
    apply hlim.hom_ext
    rintro ⟨⟨γ, hγ⟩⟩
    change (enrichedSquareId V f.hom ≫ stageEnrichedMapAt φ T S κ f f α) ≫
        eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _ =
      eId V (weightedIterObj φ T κ f α) ≫ eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _
    rw [Category.assoc, ← stageEnrichedMapAt_transition φ T S κ f f hγ.le, ← Category.assoc,
      ih γ hγ, ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp,
      ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]

theorem stageEnrichedMapAt_comp (f g k : Arrow C) (α : WeightedIterIndex κ) :
    enrichedSquareComp V f.hom g.hom k.hom ≫ stageEnrichedMapAt φ T S κ f k α =
      (stageEnrichedMapAt φ T S κ f g α ⊗ₘ stageEnrichedMapAt φ T S κ g k α) ≫
        eComp V (weightedIterObj φ T κ f α) (weightedIterObj φ T κ g α) (weightedIterObj φ T κ k α) := by
  induction α using SuccOrder.limitRecOn with
  | isMin α hα =>
    have hbot : α = ⊥ := le_antisymm (hα bot_le) bot_le
    subst hbot
    rw [stageEnrichedMapAt_bot, stageEnrichedMapAt_bot, stageEnrichedMapAt_bot,
      enrichedSquareComp_fst_assoc]
    calc
      (enrichedSquareFst V f.hom g.hom ⊗ₘ enrichedSquareFst V g.hom k.hom) ≫
          eComp V f.left g.left k.left ≫
          eHomWhiskerRight V (weightedIterBotIso φ T κ f).hom k.left ≫
          eHomWhiskerLeft V (weightedIterObj φ T κ f ⊥) (weightedIterBotIso φ T κ k).inv
          = ((enrichedSquareFst V f.hom g.hom ≫
                eHomWhiskerRight V (weightedIterBotIso φ T κ f).hom g.left) ⊗ₘ
              (enrichedSquareFst V g.hom k.hom ≫
                eHomWhiskerLeft V g.left (weightedIterBotIso φ T κ k).inv)) ≫
            eComp V (weightedIterObj φ T κ f ⊥) g.left (weightedIterObj φ T κ k ⊥) := by
            rw [eComp_eHomWhiskerRight_assoc, eComp_eHomWhiskerLeft,
              ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
              ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = ((enrichedSquareFst V f.hom g.hom ≫
              eHomWhiskerRight V (weightedIterBotIso φ T κ f).hom g.left ≫
              eHomWhiskerLeft V (weightedIterObj φ T κ f ⊥) (weightedIterBotIso φ T κ g).inv) ⊗ₘ
            (enrichedSquareFst V g.hom k.hom ≫
              eHomWhiskerRight V (weightedIterBotIso φ T κ g).hom k.left ≫
              eHomWhiskerLeft V (weightedIterObj φ T κ g ⊥) (weightedIterBotIso φ T κ k).inv)) ≫
          eComp V (weightedIterObj φ T κ f ⊥) (weightedIterObj φ T κ g ⊥)
            (weightedIterObj φ T κ k ⊥) := by
            have hmid : (eHomWhiskerLeft V (weightedIterObj φ T κ f ⊥) (weightedIterBotIso φ T κ g).inv ⊗ₘ
                  eHomWhiskerRight V (weightedIterBotIso φ T κ g).hom (weightedIterObj φ T κ k ⊥)) ≫
                eComp V (weightedIterObj φ T κ f ⊥) (weightedIterObj φ T κ g ⊥)
                  (weightedIterObj φ T κ k ⊥) =
                eComp V (weightedIterObj φ T κ f ⊥) g.left (weightedIterObj φ T κ k ⊥) := by
              rw [tensorHom_def_assoc, ← EnrichedFunctorCategory.eComp_middle,
                ← Category.assoc, ← comp_whiskerRight, ← eHomWhiskerLeft_comp,
                Iso.inv_hom_id, eHomWhiskerLeft_id, MonoidalCategory.id_whiskerRight,
                Category.id_comp]
            rw [← hmid]
            conv_rhs =>
              rw [← Category.assoc (enrichedSquareFst V f.hom g.hom),
                ← eHom_whisker_exchange, ← Category.assoc (enrichedSquareFst V g.hom k.hom),
                ← tensorHom_comp_tensorHom_assoc]
  | succ α hα ih =>
    have hstep := congrArg (enrichedSquareComp V f.hom g.hom k.hom ≫ ·)
      (stageEnrichedMapAt_succ φ T S κ f k α hα)
    have hlhs : enrichedSquareComp V f.hom g.hom k.hom ≫
        enrichedSquareLift V (stageEnrichedMapAt φ T S κ f k α) (enrichedSquareSnd V f.hom k.hom)
          (stageEnrichedMapAt_right φ T S κ f k α) =
        (enrichedSquareLift V (stageEnrichedMapAt φ T S κ f g α) (enrichedSquareSnd V f.hom g.hom)
            (stageEnrichedMapAt_right φ T S κ f g α) ⊗ₘ
          enrichedSquareLift V (stageEnrichedMapAt φ T S κ g k α) (enrichedSquareSnd V g.hom k.hom)
            (stageEnrichedMapAt_right φ T S κ g k α)) ≫
        enrichedSquareComp V (weightedIterRight φ T κ f α)
          (weightedIterRight φ T κ g α) (weightedIterRight φ T κ k α) := by
      apply enrichedSquareHom_ext V <;> simp [ih, tensorHom_comp_tensorHom_assoc]
    rw [← Category.assoc (enrichedSquareComp V f.hom g.hom k.hom) (enrichedSquareLift _ _ _ _),
      hlhs, Category.assoc] at hstep
    have hwcomp := weightedStepEnrichedMap_comp φ T S
      (Arrow.mk (weightedIterRight φ T κ f α))
      (Arrow.mk (weightedIterRight φ T κ g α))
      (Arrow.mk (weightedIterRight φ T κ k α))
    dsimp only [Arrow.mk_hom] at hwcomp
    rw [hwcomp, tensorHom_comp_tensorHom_assoc, ← stageEnrichedMapAt_succ φ T S κ f g α hα,
      ← stageEnrichedMapAt_succ φ T S κ g k α hα] at hstep
    have hrhs : ((stageEnrichedMapAt φ T S κ f g (Order.succ α) ≫
            eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).inv _ ≫
            eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g α hα).hom) ⊗ₘ
          (stageEnrichedMapAt φ T S κ g k (Order.succ α) ≫
            eHomWhiskerRight V (weightedIterSuccIso φ T κ g α hα).inv _ ≫
            eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ k α hα).hom)) ≫
          eComp V _ _ _ =
        ((stageEnrichedMapAt φ T S κ f g (Order.succ α) ⊗ₘ
            stageEnrichedMapAt φ T S κ g k (Order.succ α)) ≫
          eComp V (weightedIterObj φ T κ f (Order.succ α))
            (weightedIterObj φ T κ g (Order.succ α))
            (weightedIterObj φ T κ k (Order.succ α))) ≫
          eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).inv _ ≫
          eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ k α hα).hom := by
      rw [← tensorHom_comp_tensorHom_assoc]
      rw [Category.assoc, eComp_eHomWhiskerRight_assoc, eComp_eHomWhiskerLeft]
      congr 1
      rw [← eHom_whisker_exchange (V := V) (f := (weightedIterSuccIso φ T κ g α hα).inv)
        (g := (weightedIterSuccIso φ T κ k α hα).hom),
        ← tensorHom_comp_tensorHom_assoc]
      have hcancel : (eHomWhiskerLeft V (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
            (weightedIterSuccIso φ T κ g α hα).hom ⊗ₘ
          eHomWhiskerRight V (weightedIterSuccIso φ T κ g α hα).inv
            (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ k α)))) ≫
          eComp V (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
            (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ g α)))
            (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ k α))) =
          eComp V (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
            (weightedIterObj φ T κ g (Order.succ α))
            (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ k α))) := by
        rw [tensorHom_def_assoc, ← EnrichedFunctorCategory.eComp_middle,
          ← Category.assoc, ← comp_whiskerRight, ← eHomWhiskerLeft_comp,
          Iso.hom_inv_id, eHomWhiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
      rw [hcancel, tensorHom_def_assoc]
    rw [hrhs] at hstep
    have hL : IsIso (eHomWhiskerLeft V
        (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
        (weightedIterSuccIso φ T κ k α hα).hom) :=
      ⟨⟨eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ k α hα).inv,
        by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id],
        by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id]⟩⟩
    have hR : IsIso (eHomWhiskerRight V
        (weightedIterSuccIso φ T κ f α hα).inv
        (weightedIterObj φ T κ k (Order.succ α))) :=
      ⟨⟨eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).hom _,
        by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id],
        by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id]⟩⟩
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at hstep
    exact (cancel_mono _).1 ((cancel_mono _).1 hstep)
  | isSuccLimit α hα ih =>
    let : ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ k α)).IsRightAdjoint :=
      (S.cotensorParameterAdjunction (weightedIterObj φ T κ k α)).isRightAdjoint
    have hcol : IsColimit ((Over.forget f.right).mapCocone
        ((Set.principalSegIio α).cocone (weightedIterDiagram φ T κ f))) :=
      isColimitOfPreserves (Over.forget f.right)
        ((weightedIterDiagram φ T κ f).isColimitOfIsWellOrderContinuous α hα)
    have hlim := isLimitOfPreserves
      ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ k α)) hcol.op
    apply hlim.hom_ext
    rintro ⟨⟨γ, hγ⟩⟩
    change (enrichedSquareComp V f.hom g.hom k.hom ≫ stageEnrichedMapAt φ T S κ f k α) ≫
        eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _ =
      ((stageEnrichedMapAt φ T S κ f g α ⊗ₘ stageEnrichedMapAt φ T S κ g k α) ≫
        eComp V _ _ _) ≫ eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _
    rw [Category.assoc, ← stageEnrichedMapAt_transition φ T S κ f k hγ.le, ← Category.assoc,
      ih γ hγ, Category.assoc, eComp_eHomWhiskerLeft, Category.assoc, eComp_eHomWhiskerRight]
    calc
      (stageEnrichedMapAt φ T S κ f g γ ⊗ₘ stageEnrichedMapAt φ T S κ g k γ) ≫
          _ ◁ eHomWhiskerLeft V _ (weightedIterMap φ T κ k hγ.le) ≫ eComp V _ _ _
          = (stageEnrichedMapAt φ T S κ f g γ ⊗ₘ
              (stageEnrichedMapAt φ T S κ g k γ ≫
                eHomWhiskerLeft V _ (weightedIterMap φ T κ k hγ.le))) ≫ eComp V _ _ _ := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = (stageEnrichedMapAt φ T S κ f g γ ⊗ₘ
            (stageEnrichedMapAt φ T S κ g k α ≫
              eHomWhiskerRight V (weightedIterMap φ T κ g hγ.le) _)) ≫ eComp V _ _ _ := by
            rw [stageEnrichedMapAt_transition φ T S κ g k hγ.le]
      _ = (stageEnrichedMapAt φ T S κ f g γ ⊗ₘ stageEnrichedMapAt φ T S κ g k α) ≫
            (_ ◁ eHomWhiskerRight V (weightedIterMap φ T κ g hγ.le) _ ≫ eComp V _ _ _) := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = (stageEnrichedMapAt φ T S κ f g γ ⊗ₘ stageEnrichedMapAt φ T S κ g k α) ≫
            (eHomWhiskerLeft V _ (weightedIterMap φ T κ g hγ.le) ▷ _ ≫ eComp V _ _ _) := by
            rw [EnrichedFunctorCategory.eComp_middle]
      _ = ((stageEnrichedMapAt φ T S κ f g γ ≫
              eHomWhiskerLeft V _ (weightedIterMap φ T κ g hγ.le)) ⊗ₘ
            stageEnrichedMapAt φ T S κ g k α) ≫ eComp V _ _ _ := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = ((stageEnrichedMapAt φ T S κ f g α ≫
              eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _) ⊗ₘ
            stageEnrichedMapAt φ T S κ g k α) ≫ eComp V _ _ _ := by
            rw [stageEnrichedMapAt_transition φ T S κ f g hγ.le]
      _ = (stageEnrichedMapAt φ T S κ f g α ⊗ₘ stageEnrichedMapAt φ T S κ g k α) ≫
            eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _ ▷ _ ≫ eComp V _ _ _ := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-! #### Final colimit enriched map and enriched functorial factorization -/

/-- The enriched action `Sq(f, g) ⟶ [Y_κ(f), Y_κ(g)]` at the final colimit stage. -/
def weightedFactorEnrichedMap (f g : Arrow C) :
    enrichedSquareHom V f.hom g.hom ⟶
      (weightedFactorObj φ T κ f ⟶[V] weightedFactorObj φ T κ g) := by
  letI : ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ g)).IsRightAdjoint :=
    (S.cotensorParameterAdjunction (weightedFactorObj φ T κ g)).isRightAdjoint
  have hcol : IsColimit ((Over.forget f.right).mapCocone
      (colimit.cocone (weightedIterDiagram φ T κ f))) :=
    isColimitOfPreserves (Over.forget f.right) (colimit.isColimit _)
  have hlim := isLimitOfPreserves
    ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ g)) hcol.op
  exact hlim.lift
    { pt := enrichedSquareHom V f.hom g.hom
      π :=
        { app α := stageEnrichedMapAt φ T S κ f g α.unop ≫
            eHomWhiskerLeft V _ (weightedIterIncl φ T κ g α.unop)
          naturality α₁ α₂ u := by
            have hle : α₂.unop ≤ α₁.unop := leOfHom u.unop
            change 𝟙 _ ≫ _ = (stageEnrichedMapAt φ T S κ f g α₁.unop ≫
              eHomWhiskerLeft V _ (weightedIterIncl φ T κ g α₁.unop)) ≫
              eHomWhiskerRight V (weightedIterMap φ T κ f hle) _
            rw [Category.id_comp, Category.assoc, eHom_whisker_exchange, ← Category.assoc,
              ← stageEnrichedMapAt_transition φ T S κ f g hle, Category.assoc,
              ← eHomWhiskerLeft_comp, weightedIterMap_comp_incl] } }

@[reassoc]
theorem weightedFactorEnrichedMap_incl (f g : Arrow C) (α : WeightedIterIndex κ) :
    weightedFactorEnrichedMap φ T S κ f g ≫
      eHomWhiskerRight V (weightedIterIncl φ T κ f α) (weightedFactorObj φ T κ g) =
    stageEnrichedMapAt φ T S κ f g α ≫
      eHomWhiskerLeft V (weightedIterObj φ T κ f α) (weightedIterIncl φ T κ g α) := by
  let : ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ g)).IsRightAdjoint :=
    (S.cotensorParameterAdjunction (weightedFactorObj φ T κ g)).isRightAdjoint
  dsimp only [weightedFactorEnrichedMap, weightedIterIncl]
  exact (isLimitOfPreserves
    ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ g))
    (isColimitOfPreserves (Over.forget f.right)
      (colimit.isColimit (weightedIterDiagram φ T κ f))).op).fac _ (op α)

@[reassoc]
theorem weightedFactorEnrichedMap_left (f g : Arrow C) :
    weightedFactorEnrichedMap φ T S κ f g ≫
      eHomWhiskerRight V (weightedFactorLeft φ T κ f) (weightedFactorObj φ T κ g) =
    enrichedSquareFst V f.hom g.hom ≫
      eHomWhiskerLeft V f.left (weightedFactorLeft φ T κ g) := by
  have hL (k : Arrow C) : weightedFactorLeft φ T κ k =
      (weightedIterBotIso φ T κ k).inv ≫ weightedIterIncl φ T κ k ⊥ := rfl
  rw [hL f, hL g, eHomWhiskerRight_comp, ← Category.assoc,
    weightedFactorEnrichedMap_incl φ T S κ f g ⊥, Category.assoc, eHom_whisker_exchange,
    ← Category.assoc, stageEnrichedMapAt_bot, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (eHomWhiskerLeft V (weightedIterObj φ T κ f ⊥) (weightedIterBotIso φ T κ g).inv),
    eHom_whisker_exchange, Category.assoc,
    ← Category.assoc (eHomWhiskerRight V (weightedIterBotIso φ T κ f).hom _),
    ← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id, Category.id_comp,
    ← eHomWhiskerLeft_comp]

@[reassoc]
theorem weightedFactorEnrichedMap_right (f g : Arrow C) :
    weightedFactorEnrichedMap φ T S κ f g ≫
      eHomWhiskerLeft V (weightedFactorObj φ T κ f) (weightedFactorRight φ T κ g) =
    enrichedSquareSnd V f.hom g.hom ≫
      eHomWhiskerRight V (weightedFactorRight φ T κ f) g.right := by
  let : ((eHomFunctor V C).flip.obj g.right).IsRightAdjoint :=
    (S.cotensorParameterAdjunction g.right).isRightAdjoint
  have hcol : IsColimit ((Over.forget f.right).mapCocone
      (colimit.cocone (weightedIterDiagram φ T κ f))) :=
    isColimitOfPreserves (Over.forget f.right) (colimit.isColimit _)
  have hlim := isLimitOfPreserves ((eHomFunctor V C).flip.obj g.right) hcol.op
  apply hlim.hom_ext
  rintro ⟨α⟩
  change (weightedFactorEnrichedMap φ T S κ f g ≫
      eHomWhiskerLeft V _ (weightedFactorRight φ T κ g)) ≫
      eHomWhiskerRight V (weightedIterIncl φ T κ f α) g.right =
    (enrichedSquareSnd V f.hom g.hom ≫ eHomWhiskerRight V (weightedFactorRight φ T κ f) g.right) ≫
      eHomWhiskerRight V (weightedIterIncl φ T κ f α) g.right
  rw [Category.assoc, eHom_whisker_exchange, ← Category.assoc,
    weightedFactorEnrichedMap_incl φ T S κ f g α, Category.assoc, ← eHomWhiskerLeft_comp,
    weightedIterIncl_comp_right, stageEnrichedMapAt_right,
    Category.assoc, ← eHomWhiskerRight_comp, weightedIterIncl_comp_right]

@[reassoc]
theorem weightedFactorEnrichedMap_id (f : Arrow C) :
    enrichedSquareId V f.hom ≫ weightedFactorEnrichedMap φ T S κ f f =
      eId V (weightedFactorObj φ T κ f) := by
  let : ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ f)).IsRightAdjoint :=
    (S.cotensorParameterAdjunction (weightedFactorObj φ T κ f)).isRightAdjoint
  have hcol : IsColimit ((Over.forget f.right).mapCocone
      (colimit.cocone (weightedIterDiagram φ T κ f))) :=
    isColimitOfPreserves (Over.forget f.right) (colimit.isColimit _)
  have hlim := isLimitOfPreserves
    ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ f)) hcol.op
  apply hlim.hom_ext
  rintro ⟨α⟩
  change (enrichedSquareId V f.hom ≫ weightedFactorEnrichedMap φ T S κ f f) ≫
      eHomWhiskerRight V (weightedIterIncl φ T κ f α) _ =
    eId V (weightedFactorObj φ T κ f) ≫ eHomWhiskerRight V (weightedIterIncl φ T κ f α) _
  rw [Category.assoc, weightedFactorEnrichedMap_incl φ T S κ f f α, ← Category.assoc,
    stageEnrichedMapAt_id, ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp,
    ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]

@[reassoc]
theorem weightedFactorEnrichedMap_comp (f g k : Arrow C) :
    enrichedSquareComp V f.hom g.hom k.hom ≫ weightedFactorEnrichedMap φ T S κ f k =
      (weightedFactorEnrichedMap φ T S κ f g ⊗ₘ weightedFactorEnrichedMap φ T S κ g k) ≫
        eComp V (weightedFactorObj φ T κ f) (weightedFactorObj φ T κ g) (weightedFactorObj φ T κ k) := by
  let : ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ k)).IsRightAdjoint :=
    (S.cotensorParameterAdjunction (weightedFactorObj φ T κ k)).isRightAdjoint
  have hcol : IsColimit ((Over.forget f.right).mapCocone
      (colimit.cocone (weightedIterDiagram φ T κ f))) :=
    isColimitOfPreserves (Over.forget f.right) (colimit.isColimit _)
  have hlim := isLimitOfPreserves
    ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ k)) hcol.op
  apply hlim.hom_ext
  rintro ⟨α⟩
  change (enrichedSquareComp V f.hom g.hom k.hom ≫ weightedFactorEnrichedMap φ T S κ f k) ≫
      eHomWhiskerRight V (weightedIterIncl φ T κ f α) _ =
    ((weightedFactorEnrichedMap φ T S κ f g ⊗ₘ weightedFactorEnrichedMap φ T S κ g k) ≫
      eComp V _ _ _) ≫ eHomWhiskerRight V (weightedIterIncl φ T κ f α) _
  rw [Category.assoc, weightedFactorEnrichedMap_incl φ T S κ f k α, ← Category.assoc,
    stageEnrichedMapAt_comp, Category.assoc, eComp_eHomWhiskerLeft,
    Category.assoc, eComp_eHomWhiskerRight]
  calc
    (stageEnrichedMapAt φ T S κ f g α ⊗ₘ stageEnrichedMapAt φ T S κ g k α) ≫
        _ ◁ eHomWhiskerLeft V _ (weightedIterIncl φ T κ k α) ≫ eComp V _ _ _
        = (stageEnrichedMapAt φ T S κ f g α ⊗ₘ
            (stageEnrichedMapAt φ T S κ g k α ≫
              eHomWhiskerLeft V _ (weightedIterIncl φ T κ k α))) ≫ eComp V _ _ _ := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (stageEnrichedMapAt φ T S κ f g α ⊗ₘ
          (weightedFactorEnrichedMap φ T S κ g k ≫
            eHomWhiskerRight V (weightedIterIncl φ T κ g α) _)) ≫ eComp V _ _ _ := by
          rw [weightedFactorEnrichedMap_incl φ T S κ g k α]
    _ = (stageEnrichedMapAt φ T S κ f g α ⊗ₘ weightedFactorEnrichedMap φ T S κ g k) ≫
          (_ ◁ eHomWhiskerRight V (weightedIterIncl φ T κ g α) _ ≫ eComp V _ _ _) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (stageEnrichedMapAt φ T S κ f g α ⊗ₘ weightedFactorEnrichedMap φ T S κ g k) ≫
          (eHomWhiskerLeft V _ (weightedIterIncl φ T κ g α) ▷ _ ≫ eComp V _ _ _) := by
          rw [EnrichedFunctorCategory.eComp_middle]
    _ = ((stageEnrichedMapAt φ T S κ f g α ≫
            eHomWhiskerLeft V _ (weightedIterIncl φ T κ g α)) ⊗ₘ
          weightedFactorEnrichedMap φ T S κ g k) ≫ eComp V _ _ _ := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ((weightedFactorEnrichedMap φ T S κ f g ≫
            eHomWhiskerRight V (weightedIterIncl φ T κ f α) _) ⊗ₘ
          weightedFactorEnrichedMap φ T S κ g k) ≫ eComp V _ _ _ := by
          rw [weightedFactorEnrichedMap_incl φ T S κ f g α]
    _ = (weightedFactorEnrichedMap φ T S κ f g ⊗ₘ weightedFactorEnrichedMap φ T S κ g k) ≫
          eHomWhiskerRight V (weightedIterIncl φ T κ f α) _ ▷ _ ≫ eComp V _ _ _ := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The weighted enriched small-object factorization functor
`(Fin 2 ⥤ C) ⟶ (Fin 3 ⥤ C)` as a genuine `V`-enriched functor. -/
def weightedEnrichedFactorizationFunctor :
    EnrichedFactorizationFunctor V C := by
  letI : ∀ f g : Fin 2 ⥤ C, HasEnrichedHom V f g := hasEnrichedHom_fin2 V
  letI : ∀ d₁ d₂ : Fin 3 ⥤ C, HasEnrichedHom V d₁ d₂ := hasEnrichedHom_fin3 V
  letI := fin2EnrichedCategory (V := V) (C := C)
  letI := fin3EnrichedCategory (V := V) (C := C)
  let Fobj (f : Fin 2 ⥤ C) : Fin 3 ⥤ C :=
    pairOfHoms (weightedFactorLeft φ T κ (Arrow.mk (arrowHom f)))
      (weightedFactorRight φ T κ (Arrow.mk (arrowHom f)))
  let Fmap (f g : Fin 2 ⥤ C) : enrichedHom V f g ⟶ enrichedHom V (Fobj f) (Fobj g) :=
    end_.lift
      (fun j ↦ match j with
        | ⟨0, _⟩ => enrichedHomπ V f g 0
        | ⟨1, _⟩ => (enrichedSquareHomIsoFunctorHom V f g).inv ≫
            weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom g))
        | ⟨2, _⟩ => enrichedHomπ V f g 1)
      (fun i j u ↦ by
        fin_cases i <;> fin_cases j
        · change enrichedHomπ V f g 0 ≫ eHomWhiskerLeft V _ ((Fobj g).map (𝟙 0)) =
            enrichedHomπ V f g 0 ≫ eHomWhiskerRight V ((Fobj f).map (𝟙 0)) _
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
          rfl
        · change enrichedHomπ V f g 0 ≫ eHomWhiskerLeft V _ (leftFactor (Fobj g)) =
            ((enrichedSquareHomIsoFunctorHom V f g).inv ≫
              weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom g))) ≫
            eHomWhiskerRight V (leftFactor (Fobj f)) _
          simp only [Fobj, leftFactor_pairOfHoms, Category.assoc, weightedFactorEnrichedMap_left]
          dsimp only [Arrow.mk_left, Arrow.mk_hom]
          rw [← Category.assoc, enrichedSquareHomIsoFunctorHom_inv_fst]
        · change enrichedHomπ V f g 0 ≫ eHomWhiskerLeft V _ (compositeFactor (Fobj g)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V (compositeFactor (Fobj f)) _
          simp only [Fobj, compositeFactor_pairOfHoms, weightedFactor_fac]
          exact enrichedHom_condition V f g (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        · exact (by omega : ¬ (1 : ℕ) ≤ 0) (leOfHom u) |>.elim
        · dsimp only
          change ((enrichedSquareHomIsoFunctorHom V f g).inv ≫
              weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom g))) ≫
              eHomWhiskerLeft V _ ((Fobj g).map (𝟙 1)) =
            ((enrichedSquareHomIsoFunctorHom V f g).inv ≫
              weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom g))) ≫
              eHomWhiskerRight V ((Fobj f).map (𝟙 1)) _
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
          rfl
        · change ((enrichedSquareHomIsoFunctorHom V f g).inv ≫
              weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom g))) ≫
            eHomWhiskerLeft V _ (rightFactor (Fobj g)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V (rightFactor (Fobj f)) _
          simp only [Fobj, rightFactor_pairOfHoms, Category.assoc, weightedFactorEnrichedMap_right]
          dsimp only [Arrow.mk_right, Arrow.mk_hom]
          rw [← Category.assoc, enrichedSquareHomIsoFunctorHom_inv_snd]
        · exact (by omega : ¬ (2 : ℕ) ≤ 0) (leOfHom u) |>.elim
        · exact (by omega : ¬ (2 : ℕ) ≤ 1) (leOfHom u) |>.elim
        · change enrichedHomπ V f g 1 ≫ eHomWhiskerLeft V _ ((Fobj g).map (𝟙 2)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V ((Fobj f).map (𝟙 2)) _
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
          rfl)
  exact
    { obj := Fobj
      map := Fmap
      map_id f := by
        apply end_.hom_ext
        intro j
        fin_cases j
        · change (enrichedId V f ≫ Fmap f f) ≫ enrichedHomπ V (Fobj f) (Fobj f) 0 =
            enrichedId V (Fobj f) ≫ enrichedHomπ V (Fobj f) (Fobj f) 0
          rw [Category.assoc, end_.lift_π, enrichedId_π, enrichedId_π]
          rfl
        · change (enrichedId V f ≫ Fmap f f) ≫ enrichedHomπ V (Fobj f) (Fobj f) 1 =
            enrichedId V (Fobj f) ≫ enrichedHomπ V (Fobj f) (Fobj f) 1
          rw [Category.assoc, end_.lift_π, enrichedId_π]
          change enrichedId V f ≫ (enrichedSquareHomIsoFunctorHom V f f).inv ≫
              weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom f)) =
            eId V (weightedFactorObj φ T κ (Arrow.mk (arrowHom f)))
          have hid : enrichedId V f ≫ (enrichedSquareHomIsoFunctorHom V f f).inv =
              enrichedSquareId V (arrowHom f) := by
            apply enrichedSquareHom_ext V <;> simp
          rw [← Category.assoc, hid]
          exact weightedFactorEnrichedMap_id φ T S κ (Arrow.mk (arrowHom f))
        · change (enrichedId V f ≫ Fmap f f) ≫ enrichedHomπ V (Fobj f) (Fobj f) 2 =
            enrichedId V (Fobj f) ≫ enrichedHomπ V (Fobj f) (Fobj f) 2
          rw [Category.assoc, end_.lift_π, enrichedId_π, enrichedId_π]
          rfl
      map_comp f g k := by
        apply end_.hom_ext
        intro j
        fin_cases j
        · change (enrichedComp V f g k ≫ Fmap f k) ≫ enrichedHomπ V (Fobj f) (Fobj k) 0 =
            ((Fmap f g ⊗ₘ Fmap g k) ≫ enrichedComp V (Fobj f) (Fobj g) (Fobj k)) ≫
              enrichedHomπ V (Fobj f) (Fobj k) 0
          rw [Category.assoc, end_.lift_π, enrichedComp_π, Category.assoc, enrichedComp_π,
            tensorHom_comp_tensorHom_assoc, end_.lift_π, end_.lift_π]
          rfl
        · change (enrichedComp V f g k ≫ Fmap f k) ≫ enrichedHomπ V (Fobj f) (Fobj k) 1 =
            ((Fmap f g ⊗ₘ Fmap g k) ≫ enrichedComp V (Fobj f) (Fobj g) (Fobj k)) ≫
              enrichedHomπ V (Fobj f) (Fobj k) 1
          rw [Category.assoc, end_.lift_π, Category.assoc, enrichedComp_π,
            tensorHom_comp_tensorHom_assoc, end_.lift_π, end_.lift_π]
          change enrichedComp V f g k ≫ (enrichedSquareHomIsoFunctorHom V f k).inv ≫
              weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom k)) =
            (((enrichedSquareHomIsoFunctorHom V f g).inv ≫
                weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom f)) (Arrow.mk (arrowHom g))) ⊗ₘ
              ((enrichedSquareHomIsoFunctorHom V g k).inv ≫
                weightedFactorEnrichedMap φ T S κ (Arrow.mk (arrowHom g)) (Arrow.mk (arrowHom k)))) ≫
            eComp V _ _ _
          have hcomp : enrichedComp V f g k ≫ (enrichedSquareHomIsoFunctorHom V f k).inv =
              ((enrichedSquareHomIsoFunctorHom V f g).inv ⊗ₘ
                (enrichedSquareHomIsoFunctorHom V g k).inv) ≫
              enrichedSquareComp V (arrowHom f) (arrowHom g) (arrowHom k) := by
            apply enrichedSquareHom_ext V <;> simp [tensorHom_comp_tensorHom_assoc]
          rw [← Category.assoc, hcomp, Category.assoc]
          erw [weightedFactorEnrichedMap_comp φ T S κ (Arrow.mk (arrowHom f))
            (Arrow.mk (arrowHom g)) (Arrow.mk (arrowHom k))]
          rw [tensorHom_comp_tensorHom_assoc]
        · change (enrichedComp V f g k ≫ Fmap f k) ≫ enrichedHomπ V (Fobj f) (Fobj k) 2 =
            ((Fmap f g ⊗ₘ Fmap g k) ≫ enrichedComp V (Fobj f) (Fobj g) (Fobj k)) ≫
              enrichedHomπ V (Fobj f) (Fobj k) 2
          rw [Category.assoc, end_.lift_π, enrichedComp_π, Category.assoc, enrichedComp_π,
            tensorHom_comp_tensorHom_assoc, end_.lift_π, end_.lift_π]
          rfl }

/-- `(3) ⇒ (1)`: Under tensor closure on generators and `κ`-presentability of
generator domains, `weightedEnrichedFactorizationFunctor` is an
endpoint-preserving `V`-enriched functorial factorization of
`(weakSaturation (ofHoms φ), (ofHoms φ).rlp)`. -/
theorem isEnrichedFunctorialFactorization_weighted
    (hTensor : ∀ (W : V) (i : ι),
      weakSaturation.{w} (MorphismProperty.ofHoms φ) ((T.tensorCoefficient W).map (φ i)))
    (hA : ∀ i : ι, IsCardinalPresentable (A i) κ) :
    IsEnrichedFunctorialFactorization V
      (weakSaturation.{w} (MorphismProperty.ofHoms φ))
      (MorphismProperty.ofHoms φ).rlp
      (weightedEnrichedFactorizationFunctor φ T S κ) where
  obj_zero _ := rfl
  obj_two _ := rfl
  composite_eq f := by
    simp [weightedEnrichedFactorizationFunctor]
  map_π_zero f g := by
    let : ∀ p q : Fin 2 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin2 V
    let : ∀ p q : Fin 3 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin3 V
    dsimp only [weightedEnrichedFactorizationFunctor]
    rw [end_.lift_π, eqToHom_refl, Category.comp_id]
  map_π_two f g := by
    let : ∀ p q : Fin 2 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin2 V
    let : ∀ p q : Fin 3 ⥤ C, HasEnrichedHom V p q := hasEnrichedHom_fin3 V
    dsimp only [weightedEnrichedFactorizationFunctor]
    rw [end_.lift_π, eqToHom_refl, Category.comp_id]
  left_mem f := by
    simpa [weightedEnrichedFactorizationFunctor] using
      weightedFactorLeft_mem_weakSaturation φ T κ hTensor (Arrow.mk (arrowHom f))
  right_mem f := by
    simpa [weightedEnrichedFactorizationFunctor] using
      weightedFactorRight_mem_rlp φ T κ hA (Arrow.mk (arrowHom f))

end Transfinite

end WeightedSmallObject

/-! ### Section 5: Main sharp tensor-closure equivalence (Riehl Thm. 13.2.1 / Hub #3427) -/

section SharpEquivalence

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasPullbacks V]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory V C]
  [IsLocallyPresentable.{w} C]

/-- Sharp tensor-closure criterion for HTT Remark A.1.2.6 (Hub #3427; prior art:
Riehl, *Categorical Homotopy Theory*, Theorem 13.2.1 & Proposition 13.4.2;
non-algebraic endpoint-natural formulation adapted from `@Yonoha`,
`#3427#issuecomment-8026579602`).

For a small generating family `I` in a locally presentable `V`-enriched,
tensored, and cotensored category `C`, with `L = weakSaturation I` and
`R = I.rlp`, the following four conditions are equivalent:
1. Existence of an endpoint-preserving `V`-enriched functorial factorization
   `F : EnrichedFunctor V (Fin 2 ⥤ C) (Fin 3 ⥤ C)` of `(L, R)`.
2. For every `ℓ ∈ L` and `r ∈ R`, the canonical enriched lifting comparison
   `[B_ℓ, X_r] ⟶ Sq(ℓ, r)` is a split epimorphism in `V`.
3. `L` is closed under tensoring by all objects `W : V`.
4. Every tensored generator `W ⊙ i` (`i ∈ I`, `W : V`) belongs to `L`. -/
theorem enrichedSmallObjectFactorization_tfae
    (T : EnrichedTensors V C) (S : EnrichedCotensors V C)
    (I : MorphismProperty C) [IsSmall.{w} I] :
    List.TFAE
      [ ∃ F : EnrichedFactorizationFunctor V C,
          IsEnrichedFunctorialFactorization V (weakSaturation.{w} I) I.rlp F,
        ∀ ⦃A B X Z : C⦄ (ℓ : A ⟶ B) (r : X ⟶ Z),
          weakSaturation.{w} I ℓ → I.rlp r → IsSplitEpi (enrichedLiftingComparison V ℓ r),
        ∀ (W : V) ⦃A B : C⦄ (ℓ : A ⟶ B),
          weakSaturation.{w} I ℓ → weakSaturation.{w} I ((T.tensorCoefficient W).map ℓ),
        ∀ (W : V) ⦃A B : C⦄ (i : A ⟶ B),
          I i → weakSaturation.{w} I ((T.tensorCoefficient W).map i) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨F, hF⟩ A B X Z ℓ r hℓ hr
    exact isSplitEpi_enrichedLiftingComparison_of_enrichedFactorization V
      (weakSaturation_le_llp_rlp I) hF hℓ hr
  tfae_have 2 → 3 := by
    intro h2 W A B ℓ hℓ
    have hW := weakSaturation_eq_llp_rlp_of_isLocallyPresentable.{a, h, w} I
    rw [hW]
    intro X Z r hr
    exact hasLiftingProperty_tensorCoefficient_of_section T (h2 ℓ r hℓ hr) W
  tfae_have 3 → 4 := (tensorClosed_weakSaturation_iff_generators T S I).1
  tfae_have 4 → 1 := by
    intro h4
    -- Reindex `I` as `ofHoms φ` over a `Type w` small index `ι`
    let ι := Shrink.{w} I.toSet
    let e : ι ≃ I.toSet := equivShrink.{w} I.toSet |>.symm
    let φ : ∀ i : ι, (e i).1.left ⟶ (e i).1.right := fun i ↦ (e i).1.hom
    have hIeq : MorphismProperty.ofHoms φ = I := by
      ext X Y f
      constructor
      · rintro ⟨i⟩
        exact (e i).2
      · intro hf
        change Arrow.mk f ∈ (MorphismProperty.ofHoms φ).toSet
        have hmem : (e (e.symm ⟨Arrow.mk f, hf⟩)).1 = Arrow.mk f :=
          congrArg Subtype.val (e.apply_symm_apply ⟨Arrow.mk f, hf⟩)
        rw [← hmem]
        exact MorphismProperty.ofHoms.mk (f := φ) (e.symm ⟨Arrow.mk f, hf⟩)
    obtain ⟨κ, hκ, hA⟩ := (ObjectProperty.ofObj (fun i : ι ↦ (e i).1.left)).le_isCardinalPresentable
    have hA' : ∀ i : ι, IsCardinalPresentable (e i).1.left κ := fun i ↦ hA _ ⟨i⟩
    have hT : ∀ (W : V) (i : ι),
        weakSaturation.{w} (MorphismProperty.ofHoms φ) ((T.tensorCoefficient W).map (φ i)) := by
      intro W i
      rw [hIeq]
      exact h4 W (φ i) (e i).2
    refine ⟨weightedEnrichedFactorizationFunctor φ T S κ, ?_⟩
    have hfac := isEnrichedFunctorialFactorization_weighted φ T S κ hT hA'
    rwa [hIeq] at hfac
  tfae_finish

end SharpEquivalence

/-! ### Section 6: Boolean powerset family sharp criterion (Hub #3427 comment 7946069499) -/

section BooleanPowerset

open scoped CategoryTheory.SemilatticeInf CategoryTheory.MonoidalClosed

/-- The powerset lattice of `Ω` viewed as a complete Boolean algebra and
self-enriched thin category (generalizing `BooleanSquare` in
`EnrichedSmallObjectObstruction`). -/
def PowersetCat (Ω : Type) := Set Ω

instance (Ω : Type) : CompleteBooleanAlgebra (PowersetCat Ω) :=
  inferInstanceAs (CompleteBooleanAlgebra (Set Ω))

instance (Ω : Type) : EmptyCollection (PowersetCat Ω) :=
  inferInstanceAs (EmptyCollection (Set Ω))

instance (Ω : Type) : Membership Ω (PowersetCat Ω) :=
  inferInstanceAs (Membership Ω (Set Ω))

instance (Ω : Type) : SmallCategory (PowersetCat Ω) :=
  Preorder.smallCategory (PowersetCat Ω)

instance (Ω : Type) : MonoidalClosed (PowersetCat Ω) where
  closed a :=
    { rightAdj := (show Monotone (fun b : PowersetCat Ω ↦ a ⇨ b) from
          fun _ _ h ↦ himp_le_himp_left h).functor
      adj := Adjunction.mkOfHomEquiv
        { homEquiv _ _ :=
            { toFun f := homOfLE (le_himp_iff'.2 (leOfHom f))
              invFun f := homOfLE (le_himp_iff'.1 (leOfHom f))
              left_inv _ := Subsingleton.elim _ _
              right_inv _ := Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
          homEquiv_naturality_right _ _ := Subsingleton.elim _ _ } }

/-- Chosen enriched tensors (meet) on `PowersetCat Ω`. -/
def powersetEnrichedTensors (Ω : Type) : EnrichedTensors (PowersetCat Ω) (PowersetCat Ω) where
  tensor X K := X ⊓ K
  unit X K :=
    show (K : PowersetCat Ω) ⟶ (X ⇨ (X ⊓ K)) from
      homOfLE (le_himp_iff.2 (inf_comm (a := K) (b := X)).le)
  represents X Y K L := by
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun f ↦ ?_⟩
    have hf : (K ⊓ L : PowersetCat Ω) ≤ X ⇨ Y := leOfHom (f : (K ⊓ L : PowersetCat Ω) ⟶ (X ⇨ Y))
    have h : (L : PowersetCat Ω) ≤ (X ⊓ K) ⇨ Y := by
      rw [le_himp_iff] at hf ⊢
      calc
        L ⊓ (X ⊓ K) = (K ⊓ L) ⊓ X := by simp [inf_left_comm, inf_comm]
        _ ≤ Y := hf
    exact ⟨show (L : PowersetCat Ω) ⟶ ((X ⊓ K) ⇨ Y) from homOfLE h, Subsingleton.elim _ _⟩

/-- Chosen enriched cotensors (implication) on `PowersetCat Ω`. -/
def powersetEnrichedCotensors (Ω : Type) : EnrichedCotensors (PowersetCat Ω) (PowersetCat Ω) where
  cotensor Y K := K ⇨ Y
  counit Y K :=
    show (K : PowersetCat Ω) ⟶ ((K ⇨ Y) ⇨ Y) from
      homOfLE (le_himp_iff.2 (inf_himp_le (a := K) (b := Y)))
  represents Y X K L := by
    refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun f ↦ ?_⟩
    have hf : (L ⊓ K : PowersetCat Ω) ≤ X ⇨ Y := leOfHom (f : (L ⊓ K : PowersetCat Ω) ⟶ (X ⇨ Y))
    have h : (L : PowersetCat Ω) ≤ X ⇨ (K ⇨ Y) := by
      rw [le_himp_iff] at hf
      rw [le_himp_iff, le_himp_iff]
      calc
        (L ⊓ X) ⊓ K = (L ⊓ K) ⊓ X := by simp [inf_left_comm, inf_comm]
        _ ≤ Y := hf
    exact ⟨show (L : PowersetCat Ω) ⟶ (X ⇨ (K ⇨ Y)) from homOfLE h, Subsingleton.elim _ _⟩

/-- The `PowersetCat Ω`-enrichment on diagram categories `Fin n ⥤ PowersetCat Ω`. -/
instance powersetDiagramEnrichment (Ω : Type) (n : ℕ) :
    EnrichedOrdinaryCategory (PowersetCat Ω) (Fin n ⥤ PowersetCat Ω) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory (PowersetCat Ω) (PowersetCat Ω) (Fin n)

/-- Generators `∅ ⟶ g` indexed by `g ∈ G` in `PowersetCat Ω`. -/
abbrev powersetGenerators {Ω : Type} (G : Set (Set Ω)) : MorphismProperty (PowersetCat Ω) :=
  MorphismProperty.ofHoms (fun g : G ↦ (homOfLE (Set.empty_subset g.1) : (∅ : PowersetCat Ω) ⟶ g.1))

/-- The support operator `d_G(B) = ⋃ {g ∈ G | g ⊆ B}` of `@Yonoha` (`#3427#issuecomment-7946069499`). -/
def powersetSupport {Ω : Type} (G : Set (Set Ω)) (B : Set Ω) : Set Ω :=
  ⋃ g ∈ G, ⋃ (_ : g ⊆ B), g

theorem mem_powersetSupport_iff {Ω : Type} {G : Set (Set Ω)} {B : Set Ω} {x : Ω} :
    x ∈ powersetSupport G B ↔ ∃ g ∈ G, g ⊆ B ∧ x ∈ g := by
  simp only [powersetSupport, Set.mem_iUnion, exists_prop]

theorem powersetSupport_subset {Ω : Type} (G : Set (Set Ω)) (B : Set Ω) :
    powersetSupport G B ⊆ B := by
  intro x hx
  obtain ⟨g, _, hB, hxg⟩ := mem_powersetSupport_iff.1 hx
  exact hB hxg

theorem powersetSupport_mono {Ω : Type} (G : Set (Set Ω)) {B₁ B₂ : Set Ω} (h : B₁ ⊆ B₂) :
    powersetSupport G B₁ ⊆ powersetSupport G B₂ := by
  intro x hx
  obtain ⟨g, hg, hB₁, hxg⟩ := mem_powersetSupport_iff.1 hx
  exact mem_powersetSupport_iff.2 ⟨g, hg, hB₁.trans h, hxg⟩

/-- Ordinary right lifting property characterization (`#3427#issuecomment-7946069499`):
`M ⊆ B` lifts on the right against `powersetGenerators G` iff `d_G(B) ⊆ M`. -/
theorem powerset_rlp_iff {Ω : Type} (G : Set (Set Ω)) {M B : PowersetCat Ω} (f : M ⟶ B) :
    (powersetGenerators G).rlp f ↔ powersetSupport G B ⊆ M := by
  constructor
  · intro hrlp x hx
    obtain ⟨g, hg, hB, hxg⟩ := mem_powersetSupport_iff.1 hx
    have hLift := hrlp _ (MorphismProperty.ofHoms.mk (⟨g, hg⟩ : G))
    let sq : CommSq (homOfLE (Set.empty_subset M) : (∅ : PowersetCat Ω) ⟶ M)
        (homOfLE (Set.empty_subset g) : (∅ : PowersetCat Ω) ⟶ g) f
        (homOfLE hB : (g : PowersetCat Ω) ⟶ B) := ⟨Subsingleton.elim _ _⟩
    have : sq.HasLift := hLift.sq_hasLift sq
    exact (leOfHom sq.lift) hxg
  · intro hd U V i hi
    cases hi with
    | mk g =>
      constructor
      intro u v sq
      have hsub : (g.1 : Set Ω) ⊆ M := fun x hx ↦
        hd (mem_powersetSupport_iff.2 ⟨g.1, g.2, leOfHom v, hx⟩)
      exact ⟨⟨{ l := homOfLE hsub, fac_left := Subsingleton.elim _ _,
                fac_right := Subsingleton.elim _ _ }⟩⟩

/-- Admissible ordinary factorization of a diagram `Fin 2 ⥤ PowersetCat Ω`
with respect to `powersetGenerators G`. -/
structure IsOriginalPowersetFactorization {Ω : Type} (G : Set (Set Ω))
    (f : Fin 2 ⥤ PowersetCat Ω) (d : Fin 3 ⥤ PowersetCat Ω) : Prop where
  source_eq : d.obj 0 = f.obj 0
  target_eq : d.obj 2 = f.obj 1
  left_mem : weakSaturation.{0} (powersetGenerators G) (leftFactor d)
  right_mem : (powersetGenerators G).rlp (rightFactor d)

/-- Every admissible ordinary factorization of `A ⊆ B` has forced middle
`A ∪ d_G(B)` (`#3427#issuecomment-7946069499`). -/
theorem powerset_forced_middle {Ω : Type} (G : Set (Set Ω))
    {f : Fin 2 ⥤ PowersetCat Ω} {d : Fin 3 ⥤ PowersetCat Ω}
    (hd : IsOriginalPowersetFactorization G f d) :
    d.obj 1 = ((f.obj 0 : Set Ω) ∪ powersetSupport G (f.obj 1) : Set Ω) := by
  have hMsub : (d.obj 1 : PowersetCat Ω) ≤ f.obj 1 := by
    simpa [hd.target_eq] using leOfHom (rightFactor d)
  have hAsub : (f.obj 0 : PowersetCat Ω) ≤ d.obj 1 := by
    simpa [hd.source_eq] using leOfHom (leftFactor d)
  have hdsub : powersetSupport G (f.obj 1) ⊆ (d.obj 1 : Set Ω) := by
    have hr := (powerset_rlp_iff G (rightFactor d)).1 hd.right_mem
    simpa [hd.target_eq] using hr
  apply Set.Subset.antisymm
  · let mid : PowersetCat Ω := ((f.obj 0 : Set Ω) ∪ powersetSupport G (f.obj 1) : Set Ω)
    have hmidB : mid ≤ f.obj 1 :=
      Set.union_subset (leOfHom (arrowHom f)) (powersetSupport_subset G (f.obj 1))
    have hrlp : (powersetGenerators G).rlp (homOfLE hmidB : mid ⟶ f.obj 1) :=
      (powerset_rlp_iff G _).2 Set.subset_union_right
    have hLift := weakSaturation_le_llp_rlp (powersetGenerators G) _ hd.left_mem _ hrlp
    let sq : CommSq (homOfLE (by
          rw [hd.source_eq]
          exact (le_sup_left : (f.obj 0 : PowersetCat Ω) ≤ f.obj 0 ⊔ powersetSupport G (f.obj 1))) :
          d.obj 0 ⟶ mid)
        (leftFactor d) (homOfLE hmidB : mid ⟶ f.obj 1)
        (homOfLE hMsub : d.obj 1 ⟶ f.obj 1) := ⟨Subsingleton.elim _ _⟩
    have : sq.HasLift := hLift.sq_hasLift sq
    exact leOfHom sq.lift
  · exact Set.union_subset (show (f.obj 0 : PowersetCat Ω) ≤ d.obj 1 from hAsub) hdsub

/-- The forced factorization `A ⊆ A ∪ d_G(B) ⊆ B` is always an admissible
ordinary factorization (exhibiting `A ⊆ A ∪ d_G(B)` as a pushout of a coproduct
of generators `∅ ⟶ g`). -/
theorem powerset_canonical_isOriginalFactorization {Ω : Type} (G : Set (Set Ω))
    (f : Fin 2 ⥤ PowersetCat Ω) :
    IsOriginalPowersetFactorization G f
      (pairOfHoms
        (homOfLE (le_sup_left : (f.obj 0 : PowersetCat Ω) ≤ f.obj 0 ⊔ powersetSupport G (f.obj 1)) :
          f.obj 0 ⟶ (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω))
        (homOfLE (sup_le (leOfHom (arrowHom f)) (powersetSupport_subset G (f.obj 1)) :
            (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ≤ f.obj 1) :
          (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ⟶ f.obj 1)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · let idx := {g : G // (g.1 : Set Ω) ⊆ f.obj 1}
    let W := weakSaturation.{0} (powersetGenerators G)
    have : HasColimitsOfSize.{0, 0} (PowersetCat Ω) :=
      { has_colimits_of_shape J _ := ⟨fun D ↦
          ⟨⟨Preorder.coconeOfUpperBound D (isLUB_sSup (Set.range D.obj)).1,
            Preorder.isColimitOfIsLUB D _ (isLUB_sSup (Set.range D.obj))⟩⟩⟩ }
    have hcop : W (homOfLE (Set.empty_subset (powersetSupport G (f.obj 1))) :
        (∅ : PowersetCat Ω) ⟶ powersetSupport G (f.obj 1)) := by
      have : W.IsStableUnderCoproductsOfShape idx :=
        IsStableUnderCoproducts.isStableUnderCoproductsOfShape idx
      have hmap : W (Limits.Sigma.map (fun k : idx ↦
          (homOfLE (Set.empty_subset k.1.1) : (∅ : PowersetCat Ω) ⟶ k.1.1))) :=
        MorphismProperty.colimMap _ (fun ⟨k⟩ ↦
          le_weakSaturation _ _ (MorphismProperty.ofHoms.mk k.1))
      have hsrc : (∐ fun _ : idx ↦ (∅ : PowersetCat Ω)) = (∅ : PowersetCat Ω) := by
        apply le_antisymm
        · exact leOfHom (Sigma.desc (fun _ ↦ 𝟙 (∅ : PowersetCat Ω)))
        · exact Set.empty_subset _
      have htgt : (∐ fun k : idx ↦ (k.1.1 : PowersetCat Ω)) = powersetSupport G (f.obj 1) := by
        apply Set.Subset.antisymm
        · exact leOfHom (Sigma.desc (fun k : idx ↦
            homOfLE (fun x hx ↦ mem_powersetSupport_iff.2 ⟨k.1.1, k.1.2, k.2, hx⟩)))
        · intro x hx
          obtain ⟨g, hg, hB, hxg⟩ := mem_powersetSupport_iff.1 hx
          exact (leOfHom (Sigma.ι (fun k : idx ↦ (k.1.1 : PowersetCat Ω)) ⟨⟨g, hg⟩, hB⟩)) hxg
      let hiso : Arrow.mk (Limits.Sigma.map (fun k : idx ↦
            (homOfLE (Set.empty_subset k.1.1) : (∅ : PowersetCat Ω) ⟶ k.1.1))) ≅
          Arrow.mk (homOfLE (Set.empty_subset (powersetSupport G (f.obj 1))) :
            (∅ : PowersetCat Ω) ⟶ powersetSupport G (f.obj 1)) :=
        Arrow.isoMk (eqToIso hsrc) (eqToIso htgt) (Subsingleton.elim _ _)
      exact (W.arrow_iso_iff hiso).1 hmap
    have hpo : IsPushout
        (homOfLE (Set.empty_subset (f.obj 0)) : (∅ : PowersetCat Ω) ⟶ f.obj 0)
        (homOfLE (Set.empty_subset (powersetSupport G (f.obj 1))) :
          (∅ : PowersetCat Ω) ⟶ powersetSupport G (f.obj 1))
        (homOfLE (le_sup_left : (f.obj 0 : PowersetCat Ω) ≤ f.obj 0 ⊔ powersetSupport G (f.obj 1)) :
          f.obj 0 ⟶ (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω))
        (homOfLE (le_sup_right : (powersetSupport G (f.obj 1) : PowersetCat Ω) ≤
            f.obj 0 ⊔ powersetSupport G (f.obj 1)) :
          powersetSupport G (f.obj 1) ⟶
            (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω)) := by
      let t : PushoutCocone
          (homOfLE (Set.empty_subset (f.obj 0)) : (∅ : PowersetCat Ω) ⟶ f.obj 0)
          (homOfLE (Set.empty_subset (powersetSupport G (f.obj 1))) :
            (∅ : PowersetCat Ω) ⟶ powersetSupport G (f.obj 1)) :=
        PushoutCocone.mk
          (homOfLE (le_sup_left : (f.obj 0 : PowersetCat Ω) ≤ f.obj 0 ⊔ powersetSupport G (f.obj 1)))
          (homOfLE (le_sup_right : (powersetSupport G (f.obj 1) : PowersetCat Ω) ≤
            f.obj 0 ⊔ powersetSupport G (f.obj 1)))
          (Subsingleton.elim _ _)
      exact IsPushout.of_isColimit (c := t) (PushoutCocone.IsColimit.mk (Subsingleton.elim _ _)
        (fun s ↦ homOfLE (sup_le (leOfHom s.inl) (leOfHom s.inr)))
        (fun _ ↦ Subsingleton.elim _ _)
        (fun _ ↦ Subsingleton.elim _ _)
        (fun _ _ _ _ ↦ Subsingleton.elim _ _))
    simpa [leftFactor_pairOfHoms] using W.of_isPushout hpo hcop
  · simpa [rightFactor_pairOfHoms] using
      (powerset_rlp_iff G (homOfLE (sup_le (leOfHom (arrowHom f))
        (powersetSupport_subset G (f.obj 1)) :
          (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ≤ f.obj 1) :
        (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ⟶ f.obj 1)).2
        le_sup_right

/-- Sharp Boolean powerset repair criterion (`@Yonoha`,
`#3427#issuecomment-7946069499`): for any set `Ω` and generator family
`G : Set (Set Ω)`, the following are equivalent:
1. Existence of an enriched functor `T : EnrichedFunctor (PowersetCat Ω) (Fin 2 ⥤ PowersetCat Ω) (Fin 3 ⥤ PowersetCat Ω)` carrying every arrow to an admissible ordinary factorization.
2. `d_G(B) = B ∩ d_G(univ)` for every `B ⊆ Ω`.
3. Every supported singleton belongs to `G`: `∀ x ∈ d_G(univ), {x} ∈ G`.
4. `weakSaturation (powersetGenerators G)` is closed under tensoring (meet) by
   every `W ⊆ Ω`. -/
theorem powerset_enrichedFactorization_tfae (Ω : Type) (G : Set (Set Ω)) :
    List.TFAE
      [ ∃ T : EnrichedFunctor (PowersetCat Ω) (Fin 2 ⥤ PowersetCat Ω) (Fin 3 ⥤ PowersetCat Ω),
          ∀ f, IsOriginalPowersetFactorization G f (T.obj f),
        ∀ B : Set Ω, powersetSupport G B = B ∩ powersetSupport G Set.univ,
        ∀ x : Ω, x ∈ powersetSupport G Set.univ → ({x} : Set Ω) ∈ G,
        ∀ (W : PowersetCat Ω) ⦃A B : PowersetCat Ω⦄ (ℓ : A ⟶ B),
          weakSaturation.{0} (powersetGenerators G) ℓ →
          weakSaturation.{0} (powersetGenerators G)
            (((powersetEnrichedTensors Ω).tensorCoefficient W).map ℓ) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨T, hT⟩ B
    apply Set.Subset.antisymm
    · exact Set.subset_inter (powersetSupport_subset G B)
        (powersetSupport_mono G (Set.subset_univ B))
    · intro x ⟨hxB, hxu⟩
      let q : Fin 2 ⥤ PowersetCat Ω := arrowOfHom (homOfLE (Set.empty_subset Set.univ) :
        (∅ : PowersetCat Ω) ⟶ Set.univ)
      let p : Fin 2 ⥤ PowersetCat Ω := arrowOfHom (homOfLE (Set.empty_subset B) :
        (∅ : PowersetCat Ω) ⟶ B)
      have hqp : B ⟶ (q ⟶[PowersetCat Ω] p) := by
        change (B : PowersetCat Ω) ⟶ Enriched.FunctorCategory.enrichedHom (PowersetCat Ω) q p
        refine end_.lift (fun i ↦ homOfLE ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        fin_cases i
        · show (B : PowersetCat Ω) ≤ (∅ : PowersetCat Ω) ⇨ (∅ : PowersetCat Ω)
          rw [le_himp_iff]
          exact Set.inter_subset_right
        · show (B : PowersetCat Ω) ≤ (Set.univ : PowersetCat Ω) ⇨ (B : PowersetCat Ω)
          rw [le_himp_iff]
          exact Set.inter_subset_left
      let midMap : (B : PowersetCat Ω) ⟶ ((T.obj q).obj 1 ⇨ (T.obj p).obj 1) :=
        hqp ≫ T.map q p ≫ Enriched.FunctorCategory.enrichedHomπ (PowersetCat Ω) (T.obj q) (T.obj p) 1
      have hmid := leOfHom midMap
      rw [powerset_forced_middle G (hT q), powerset_forced_middle G (hT p)] at hmid
      simp only [q, p, arrowOfHom_obj_zero, arrowOfHom_obj_one, le_himp_iff] at hmid
      have hmem : x ∈ ((∅ : Set Ω) ∪ powersetSupport G B) := hmid ⟨hxB, Or.inr hxu⟩
      exact hmem.resolve_left (Set.notMem_empty x)
  tfae_have 2 → 3 := by
    intro h2 x hx
    have hsing := h2 {x}
    have hmem : x ∈ powersetSupport G {x} := by
      rw [hsing]
      exact ⟨Set.mem_singleton x, hx⟩
    obtain ⟨g, hg, hsub, hxg⟩ := mem_powersetSupport_iff.1 hmem
    have heq : g = {x} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hxg)
    exact heq ▸ hg
  tfae_have 3 → 4 := by
    intro h3
    have hgen : ∀ (W : PowersetCat Ω) ⦃A B : PowersetCat Ω⦄ (i : A ⟶ B),
        powersetGenerators G i →
        weakSaturation.{0} (powersetGenerators G)
          (((powersetEnrichedTensors Ω).tensorCoefficient W).map i) := by
      intro W A B i hi
      cases hi with
      | mk g =>
        have hsrc : ((powersetEnrichedTensors Ω).tensor (∅ : PowersetCat Ω) W : PowersetCat Ω) = ∅ := by
          dsimp only [powersetEnrichedTensors]
          exact Set.empty_inter (W : Set Ω)
        have hsub : ((g.1 ∩ W : Set Ω)) ⊆ powersetSupport G (g.1 ∩ W) := by
          intro x ⟨hxg, hxW⟩
          have hxsupp : x ∈ powersetSupport G Set.univ :=
            mem_powersetSupport_iff.2 ⟨g.1, g.2, Set.subset_univ _, hxg⟩
          exact mem_powersetSupport_iff.2
            ⟨{x}, h3 x hxsupp, Set.singleton_subset_iff.2 ⟨hxg, hxW⟩, Set.mem_singleton x⟩
        have hfact := powerset_canonical_isOriginalFactorization G
          (arrowOfHom (homOfLE (Set.empty_subset (g.1 ∩ W)) : (∅ : PowersetCat Ω) ⟶ (g.1 ∩ W : Set Ω)))
        have hmidEq : ((∅ : PowersetCat Ω) ⊔ powersetSupport G (g.1 ∩ W) : PowersetCat Ω) =
            (g.1 ∩ W : Set Ω) := by
          change ((∅ : Set Ω) ∪ powersetSupport G (g.1 ∩ W) : Set Ω) = g.1 ∩ W
          rw [Set.empty_union]
          exact Set.Subset.antisymm (powersetSupport_subset G _) hsub
        have hleft := hfact.left_mem
        rw [leftFactor_pairOfHoms] at hleft
        have hiso : Arrow.mk (((powersetEnrichedTensors Ω).tensorCoefficient W).map
            (homOfLE (Set.empty_subset g.1) : (∅ : PowersetCat Ω) ⟶ g.1)) ≅
            Arrow.mk (homOfLE (le_sup_left :
              (∅ : PowersetCat Ω) ≤ (∅ : PowersetCat Ω) ⊔ powersetSupport G (g.1 ∩ W)) :
              (∅ : PowersetCat Ω) ⟶
                ((∅ : PowersetCat Ω) ⊔ powersetSupport G (g.1 ∩ W) : PowersetCat Ω)) :=
          Arrow.isoMk (eqToIso hsrc) (eqToIso (by
            dsimp only [Arrow.mk_right, EnrichedTensors.tensorCoefficient, powersetEnrichedTensors]
            exact hmidEq.symm)) (Subsingleton.elim _ _)
        exact ((weakSaturation.{0} (powersetGenerators G)).arrow_iso_iff hiso).2 hleft
    intro W A B ℓ hℓ
    let P := powersetGenerators G
    have hllp : P.rlp.llp (((powersetEnrichedTensors Ω).tensorCoefficient W).map ℓ) := by
      have hgen_llp : ∀ (W' : PowersetCat Ω) ⦃X Y : PowersetCat Ω⦄ (i : X ⟶ Y),
          P i → P.rlp.llp (((powersetEnrichedTensors Ω).tensorCoefficient W').map i) :=
        fun W' _ _ i hi ↦ weakSaturation_le_llp_rlp P _ (hgen W' i hi)
      exact (tensorClosed_llp_rlp_iff_generators (powersetEnrichedTensors Ω)
        (powersetEnrichedCotensors Ω) P).2 hgen_llp W ℓ (weakSaturation_le_llp_rlp P ℓ hℓ)
    let f := arrowOfHom (((powersetEnrichedTensors Ω).tensorCoefficient W).map ℓ)
    let df : Fin 3 ⥤ PowersetCat Ω :=
      pairOfHoms
        (homOfLE (le_sup_left : (f.obj 0 : PowersetCat Ω) ≤ f.obj 0 ⊔ powersetSupport G (f.obj 1)) :
          f.obj 0 ⟶ (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω))
        (homOfLE (sup_le (leOfHom (arrowHom f)) (powersetSupport_subset G (f.obj 1)) :
            (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ≤ f.obj 1) :
          (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ⟶ f.obj 1)
    have hcf : IsOriginalPowersetFactorization G f df :=
      powerset_canonical_isOriginalFactorization G f
    have hsq : CommSq (leftFactor df) (((powersetEnrichedTensors Ω).tensorCoefficient W).map ℓ)
        (rightFactor df) (𝟙 _) := ⟨Subsingleton.elim _ _⟩
    have : hsq.HasLift := (hllp _ hcf.right_mem).sq_hasLift hsq
    let ret : Retract (Arrow.mk (((powersetEnrichedTensors Ω).tensorCoefficient W).map ℓ))
        (Arrow.mk (leftFactor df)) :=
      { i := Arrow.homMk (f := Arrow.mk (((powersetEnrichedTensors Ω).tensorCoefficient W).map ℓ))
          (g := Arrow.mk (leftFactor df)) (𝟙 _) hsq.lift
        r := Arrow.homMk (f := Arrow.mk (leftFactor df))
          (g := Arrow.mk (((powersetEnrichedTensors Ω).tensorCoefficient W).map ℓ))
          (𝟙 _) (rightFactor df)
        retract := by
          ext <;> exact Subsingleton.elim _ _ }
    exact (weakSaturation.{0} P).of_retract ret hcf.left_mem
  tfae_have 4 → 1 := by
    intro h4
    have h2 : ∀ B : Set Ω, powersetSupport G B = B ∩ powersetSupport G Set.univ := by
      intro B
      apply Set.Subset.antisymm
      · exact Set.subset_inter (powersetSupport_subset G B)
          (powersetSupport_mono G (Set.subset_univ B))
      · intro x ⟨hxB, hxu⟩
        obtain ⟨g, hg, _, hxg⟩ := mem_powersetSupport_iff.1 hxu
        have hmem := h4 B (homOfLE (Set.empty_subset g) : (∅ : PowersetCat Ω) ⟶ g)
          (le_weakSaturation _ _ (MorphismProperty.ofHoms.mk (⟨g, hg⟩ : G)))
        have hrlp : (powersetGenerators G).rlp
            (homOfLE (powersetSupport_subset G B) : (powersetSupport G B : PowersetCat Ω) ⟶ B) :=
          (powerset_rlp_iff G _).2 le_rfl
        have hLift := weakSaturation_le_llp_rlp (powersetGenerators G) _ hmem _ hrlp
        let sq : CommSq
            (homOfLE (by
              dsimp only [powersetEnrichedTensors]
              exact Set.inter_subset_left.trans (Set.empty_subset _)) :
              (powersetEnrichedTensors Ω).tensor ∅ B ⟶ powersetSupport G B)
            (((powersetEnrichedTensors Ω).tensorCoefficient B).map
              (homOfLE (Set.empty_subset g) : (∅ : PowersetCat Ω) ⟶ g))
            (homOfLE (powersetSupport_subset G B) : (powersetSupport G B : PowersetCat Ω) ⟶ B)
            (homOfLE (by dsimp only [powersetEnrichedTensors]; exact Set.inter_subset_right) :
              (powersetEnrichedTensors Ω).tensor g B ⟶ B) := ⟨Subsingleton.elim _ _⟩
        have : sq.HasLift := hLift.sq_hasLift sq
        exact (leOfHom sq.lift) (by dsimp only [EnrichedTensors.tensorCoefficient, powersetEnrichedTensors]; exact ⟨hxg, hxB⟩)
    let Tobj (f : Fin 2 ⥤ PowersetCat Ω) : Fin 3 ⥤ PowersetCat Ω :=
      pairOfHoms
        (homOfLE (le_sup_left : (f.obj 0 : PowersetCat Ω) ≤ f.obj 0 ⊔ powersetSupport G (f.obj 1)) :
          f.obj 0 ⟶ (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω))
        (homOfLE (sup_le (leOfHom (arrowHom f)) (powersetSupport_subset G (f.obj 1)) :
            (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ≤ f.obj 1) :
          (f.obj 0 ⊔ powersetSupport G (f.obj 1) : PowersetCat Ω) ⟶ f.obj 1)
    refine ⟨{
      obj := Tobj
      map f g := by
        change Enriched.FunctorCategory.enrichedHom (PowersetCat Ω) f g ⟶
          Enriched.FunctorCategory.enrichedHom (PowersetCat Ω) (Tobj f) (Tobj g)
        refine end_.lift (fun j ↦ match j with
          | ⟨0, _⟩ => Enriched.FunctorCategory.enrichedHomπ (PowersetCat Ω) f g 0
          | ⟨1, _⟩ => by
            apply homOfLE
            have h0 : (Enriched.FunctorCategory.enrichedHom (PowersetCat Ω) f g : PowersetCat Ω) ≤
                f.obj 0 ⇨ g.obj 0 :=
              leOfHom (Enriched.FunctorCategory.enrichedHomπ (PowersetCat Ω) f g 0)
            have h1 : (Enriched.FunctorCategory.enrichedHom (PowersetCat Ω) f g : PowersetCat Ω) ≤
                f.obj 1 ⇨ g.obj 1 :=
              leOfHom (Enriched.FunctorCategory.enrichedHomπ (PowersetCat Ω) f g 1)
            change (Enriched.FunctorCategory.enrichedHom (PowersetCat Ω) f g : PowersetCat Ω) ≤
              (f.obj 0 ⊔ powersetSupport G (f.obj 1)) ⇨
                (g.obj 0 ⊔ powersetSupport G (g.obj 1))
            rw [le_himp_iff] at h0 h1 ⊢
            intro x ⟨hxW, hxMid⟩
            rcases hxMid with hx0 | hxd
            · exact Or.inl (h0 ⟨hxW, hx0⟩)
            · right
              rw [h2] at hxd ⊢
              exact ⟨h1 ⟨hxW, hxd.1⟩, hxd.2⟩
          | ⟨2, _⟩ => Enriched.FunctorCategory.enrichedHomπ (PowersetCat Ω) f g 1)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ _ := Subsingleton.elim _ _ },
      fun f ↦ powerset_canonical_isOriginalFactorization G f⟩
  tfae_finish

/-! #### Sharp concrete witnesses on `Ω = Bool` (`#3427#issuecomment-7946069499`) -/

/-- The singleton-generator family `G = {{false}}` on `Ω = Bool`. -/
abbrev boolFalseSingletonFamily : Set (Set Bool) := {{false}}

/-- The mixed family `G' = {{false}, univ}` on `Ω = Bool`. -/
abbrev boolMixedFamily : Set (Set Bool) := {{false}, Set.univ}

/-- `G = {{false}}` on `Ω = Bool` satisfies the sharp criterion and admits an
enriched functorial factorization, even though `G` itself is NOT closed under
meet-tensoring (`{true} ∩ {false} = ∅ ∉ G`). -/
theorem boolFalseSingletonFamily_enrichedFactorization :
    (∃ T : EnrichedFunctor (PowersetCat Bool) (Fin 2 ⥤ PowersetCat Bool) (Fin 3 ⥤ PowersetCat Bool),
      ∀ f, IsOriginalPowersetFactorization boolFalseSingletonFamily f (T.obj f)) ∧
    (({true} : Set Bool) ∩ {false} ∉ boolFalseSingletonFamily) := by
  constructor
  · have hiff := (powerset_enrichedFactorization_tfae Bool boolFalseSingletonFamily).out 1 3
    rw [hiff]
    intro x hx
    obtain ⟨g, hg, _, hxg⟩ := mem_powersetSupport_iff.1 hx
    simp only [boolFalseSingletonFamily, Set.mem_singleton_iff] at hg
    subst hg
    have hxf : x = false := Set.mem_singleton_iff.1 hxg
    subst hxf
    exact Set.mem_singleton _
  · intro h
    simp only [boolFalseSingletonFamily, Set.mem_singleton_iff] at h
    have hf : false ∈ ({true} ∩ {false} : Set Bool) := by
      rw [h]; exact Set.mem_singleton false
    exact Bool.false_ne_true (Set.mem_singleton_iff.1 hf.1)

/-- Merely adjoining `{false}` to `{univ}` (`G' = {{false}, univ}`) still fails
to admit an enriched functorial factorization: `{true}` is supported in
`d_{G'}(univ) = univ` yet `{true} ∉ G'`, obstructing the `{true}`-weighted
comparison between `{false} ⟶ univ` and `∅ ⟶ {true}`. -/
theorem boolMixedFamily_no_enrichedFactorization :
    ¬ ∃ T : EnrichedFunctor (PowersetCat Bool) (Fin 2 ⥤ PowersetCat Bool) (Fin 3 ⥤ PowersetCat Bool),
      ∀ f, IsOriginalPowersetFactorization boolMixedFamily f (T.obj f) := by
  have hiff := (powerset_enrichedFactorization_tfae Bool boolMixedFamily).out 1 3
  rw [hiff]
  intro h
  have htrue : true ∈ powersetSupport boolMixedFamily Set.univ :=
    mem_powersetSupport_iff.2 ⟨Set.univ, Or.inr rfl, le_rfl, trivial⟩
  have hmem := h true htrue
  simp only [boolMixedFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2
  · have : true ∈ ({false} : Set Bool) := by rw [← h1]; exact Set.mem_singleton true
    exact Bool.false_ne_true (Set.mem_singleton_iff.1 this).symm
  · have : false ∈ ({true} : Set Bool) := by rw [h2]; trivial
    exact Bool.false_ne_true (Set.mem_singleton_iff.1 this)

end BooleanPowerset

/-! ### Section 7: Weighted compactness for `κ`-filtered colimit preservation and `ℤ`-Set rank control -/

section WeightedCompactness

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasPullbacks V]
  {C : Type a} [Category.{h} C] [EnrichedOrdinaryCategory V C]

omit [MonoidalCategory V] [HasPullbacks V] in
/-- A morphism in `V` that induces a bijection on `Hom_V(g, -)` for every
object `g` in a strong generator `G` is an isomorphism. -/
theorem isIso_of_isStrongGenerator_hom_bijective {G : ObjectProperty V}
    (hG : G.IsStrongGenerator) {U W : V} (α : U ⟶ W)
    (hbij : ∀ (g : V), G g → Function.Bijective (fun (f : g ⟶ U) ↦ f ≫ α)) :
    IsIso α := by
  have : Mono α := ⟨fun {Z} h₁ h₂ h ↦ hG.isSeparating h₁ h₂ (fun g hg f ↦
    (hbij g hg).1 (by simp only [Category.assoc, h]))⟩
  exact hG.isIso_of_mono α (fun g hg ↦ (hbij g hg).2)

/-- The equivalence `(Fin 2 ⥤ C) ≌ Arrow C` used to transport colimit
preservation between arrow categories and `Fin 2`-shaped diagrams. -/
def fin2EquivArrow : (Fin 2 ⥤ C) ≌ Arrow C where
  functor :=
    { obj f := Arrow.mk (arrowHom f)
      map m := Arrow.homMk (m.app 0) (m.app 1) (m.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))).symm
      map_id _ := by ext <;> rfl
      map_comp _ _ := by ext <;> rfl }
  inverse :=
    { obj f := arrowOfHom f.hom
      map m :=
        { app j := match j with
            | ⟨0, _⟩ => m.left
            | ⟨1, _⟩ => m.right
          naturality i j u := by
            fin_cases i <;> fin_cases j
            · simp [arrowOfHom, ComposableArrows.mk₁]
            · simp [arrowOfHom, ComposableArrows.mk₁]
            · exact (by omega : ¬ (1 : ℕ) ≤ 0) (leOfHom u) |>.elim
            · simp [arrowOfHom, ComposableArrows.mk₁] }
      map_id _ := by
        apply NatTrans.ext
        funext j
        fin_cases j <;> rfl
      map_comp _ _ := by
        apply NatTrans.ext
        funext j
        fin_cases j <;> rfl }
  unitIso := NatIso.ofComponents (fun f ↦ NatIso.ofComponents (fun j ↦ match j with
      | ⟨0, _⟩ => Iso.refl _
      | ⟨1, _⟩ => Iso.refl _) (fun {i j} u ↦ by
      fin_cases i <;> fin_cases j
      · have hu : u = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
        subst hu
        simp [arrowOfHom, ComposableArrows.mk₁]
      · have hu : u = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
        subst hu
        simp [arrowOfHom, ComposableArrows.mk₁]
      · exact (by omega : ¬ (1 : ℕ) ≤ 0) (leOfHom u) |>.elim
      · have hu : u = 𝟙 (1 : Fin 2) := Subsingleton.elim _ _
        subst hu
        simp [arrowOfHom, ComposableArrows.mk₁])) (fun {f g} m ↦ by
    apply NatTrans.ext
    funext j
    fin_cases j <;> simp)
  counitIso := NatIso.ofComponents (fun f ↦ Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
    simp [arrowOfHom, ComposableArrows.mk₁])) (fun {f g} m ↦ by
    ext <;> simp)
  functor_unitIso_comp f := by
    ext
    · change 𝟙 (f.obj 0) ≫ 𝟙 (f.obj 0) = 𝟙 (f.obj 0)
      exact Category.id_comp _
    · change 𝟙 (f.obj 1) ≫ 𝟙 (f.obj 1) = 𝟙 (f.obj 1)
      exact Category.id_comp _

/-- Underlying ordinary functor `(Fin 2 ⥤ C) ⥤ (Fin 3 ⥤ C)` of an enriched
factorization functor `F : EnrichedFactorizationFunctor V C`. -/
def underlyingOrdinaryFunctor (F : EnrichedFactorizationFunctor V C) :
    (Fin 2 ⥤ C) ⥤ (Fin 3 ⥤ C) := by
  letI := fin2EnrichedCategory (V := V) (C := C)
  letI := fin3EnrichedCategory (V := V) (C := C)
  exact
    { obj := F.obj
      map {f g} m := (eHomEquiv V).symm (eHomEquiv V m ≫ F.map f g)
      map_id f := by
        apply (eHomEquiv V).injective
        rw [Equiv.apply_symm_apply, eHomEquiv_id, eHomEquiv_id, F.map_id]
      map_comp {f g k} m n := by
        apply (eHomEquiv V).injective
        rw [Equiv.apply_symm_apply, eHomEquiv_comp, Category.assoc, Category.assoc, F.map_comp,
          eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          tensorHom_comp_tensorHom_assoc] }

/-- For a fixed morphism `φ : A ⟶ B`, the enriched square functor
`f ↦ Sq(φ, f)` from `Arrow C` to `V`. -/
def weightedSquareFunctor {A B : C} (φ : A ⟶ B) : Arrow C ⥤ V where
  obj f := enrichedSquareHom V φ f.hom
  map {f g} m :=
    enrichedSquareLift V
      (enrichedSquareFst V φ f.hom ≫ eHomWhiskerLeft V A m.left)
      (enrichedSquareSnd V φ f.hom ≫ eHomWhiskerLeft V B m.right)
      (by
        rw [Category.assoc, ← eHomWhiskerLeft_comp, m.w, eHomWhiskerLeft_comp,
          ← Category.assoc, enrichedSquareHom_condition,
          Category.assoc, ← eHom_whisker_exchange, ← Category.assoc])
  map_id f := by
    apply enrichedSquareHom_ext V <;> simp
  map_comp {f g k} m n := by
    apply enrichedSquareHom_ext V <;> simp [eHomWhiskerLeft_comp]

@[simp]
theorem weightedSquareFunctor_map_fst {A B : C} (φ : A ⟶ B) {f g : Arrow C} (m : f ⟶ g) :
    (weightedSquareFunctor (V := V) φ).map m ≫ enrichedSquareFst V φ g.hom =
      enrichedSquareFst V φ f.hom ≫ eHomWhiskerLeft V A m.left :=
  enrichedSquareLift_fst V _ _ _

@[simp]
theorem weightedSquareFunctor_map_snd {A B : C} (φ : A ⟶ B) {f g : Arrow C} (m : f ⟶ g) :
    (weightedSquareFunctor (V := V) φ).map m ≫ enrichedSquareSnd V φ g.hom =
      enrichedSquareSnd V φ f.hom ≫ eHomWhiskerLeft V B m.right :=
  enrichedSquareLift_snd V _ _ _

/-- Tensor-square transposition as an explicit equivalence of hom-sets
`(g ⟶ Sq(φ, f)) ≃ (Arrow.mk (φ ⊙ g) ⟶ f)`, natural in `f : Arrow C`. -/
def weightedSquareHomEquiv (T : EnrichedTensors V C) {A B : C} (φ : A ⟶ B) (g : V) (f : Arrow C) :
    (g ⟶ (weightedSquareFunctor (V := V) φ).obj f) ≃
      (Arrow.mk ((T.tensorCoefficient g).map φ) ⟶ f) where
  toFun α := Arrow.homMk
    ((T.homEquiv A g f.left).symm (α ≫ enrichedSquareFst V φ f.hom))
    ((T.homEquiv B g f.right).symm (α ≫ enrichedSquareSnd V φ f.hom))
    (tensorSquareCommSq T α).w
  invFun m := ofTensorCommSq T (CommSq.mk m.w)
  left_inv α := by
    apply enrichedSquareHom_ext V
    · simp [ofTensorCommSq]
    · simp [ofTensorCommSq]
  right_inv m := by
    ext
    · simp [ofTensorCommSq]
    · simp [ofTensorCommSq]

theorem weightedSquareHomEquiv_naturality (T : EnrichedTensors V C) {A B : C} (φ : A ⟶ B)
    (g : V) {f₁ f₂ : Arrow C} (α : g ⟶ (weightedSquareFunctor (V := V) φ).obj f₁) (m : f₁ ⟶ f₂) :
    weightedSquareHomEquiv T φ g f₂ (α ≫ (weightedSquareFunctor (V := V) φ).map m) =
      weightedSquareHomEquiv T φ g f₁ α ≫ m := by
  ext
  · dsimp only [weightedSquareHomEquiv, Equiv.coe_fn_mk, Arrow.comp_left, Arrow.homMk_left]
    apply (T.homEquiv A g f₂.left).injective
    rw [Equiv.apply_symm_apply, T.homEquiv_naturality, Equiv.apply_symm_apply,
      Category.assoc, weightedSquareFunctor_map_fst, ← Category.assoc]
    rfl
  · dsimp only [weightedSquareHomEquiv, Equiv.coe_fn_mk, Arrow.comp_right, Arrow.homMk_right]
    apply (T.homEquiv B g f₂.right).injective
    rw [Equiv.apply_symm_apply, T.homEquiv_naturality, Equiv.apply_symm_apply,
      Category.assoc, weightedSquareFunctor_map_snd, ← Category.assoc]
    rfl

/-- Weighted compactness for `Sq(φ, -)` (adapted from `@Yonoha`,
`#3427#issuecomment-8026579602`): if `G` is a strong generator of
`κ`-presentable objects in `V` and both `A ⊙ g` and `B ⊙ g` are `κ`-presentable
in `C` for every `g ∈ G`, then `weightedSquareFunctor φ : Arrow C ⥤ V` is
`κ`-accessible (`Functor.IsCardinalAccessible κ`). -/
theorem isCardinalAccessible_weightedSquareFunctor
    [HasColimitsOfSize.{w, w} V] [HasColimitsOfSize.{w, w} C]
    [LocallySmall.{w} V] [LocallySmall.{w} C]
    (T : EnrichedTensors V C) {A B : C} (φ : A ⟶ B)
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (G : ObjectProperty V) (hG : G.IsStrongGenerator)
    (hGκ : G ≤ isCardinalPresentable V κ)
    (hTA : ∀ g : V, G g → IsCardinalPresentable (T.tensor A g) κ)
    (hTB : ∀ g : V, G g → IsCardinalPresentable (T.tensor B g) κ) :
    (weightedSquareFunctor (V := V) φ).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    constructor
    intro D
    constructor
    intro c hc
    let F := weightedSquareFunctor (V := V) φ
    let hcol := colimit.isColimit (D ⋙ F)
    let α : colimit (D ⋙ F) ⟶ F.obj c.pt := hcol.desc (F.mapCocone c)
    have hα_fac (j : J) : colimit.ι (D ⋙ F) j ≫ α = F.map (c.ι.app j) :=
      hcol.fac (F.mapCocone c) j
    have hIso : IsIso α := by
      refine isIso_of_isStrongGenerator_hom_bijective hG α (fun g hg ↦ ?_)
      have : IsCardinalPresentable g κ := hGκ g hg
      have : IsCardinalPresentable (T.tensor A g) κ := hTA g hg
      have : IsCardinalPresentable (T.tensor B g) κ := hTB g hg
      have : IsCardinalPresentable (Arrow.mk ((T.tensorCoefficient g).map φ)) κ :=
        Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) ((T.tensorCoefficient g).map φ)
      constructor
      · intro u₁ u₂ hu
        obtain ⟨j₁, v₁, hv₁⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcol u₁
        obtain ⟨j₂, v₂, hv₂⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcol u₂
        let j := IsFiltered.max j₁ j₂
        let w₁ : g ⟶ F.obj (D.obj j) := v₁ ≫ F.map (D.map (IsFiltered.leftToMax j₁ j₂))
        let w₂ : g ⟶ F.obj (D.obj j) := v₂ ≫ F.map (D.map (IsFiltered.rightToMax j₁ j₂))
        have hw₁ : w₁ ≫ colimit.ι (D ⋙ F) j = u₁ := by
          dsimp only [w₁]
          rw [Category.assoc]
          have hι : F.map (D.map (IsFiltered.leftToMax j₁ j₂)) ≫ colimit.ι (D ⋙ F) j =
              colimit.ι (D ⋙ F) j₁ := colimit.w (D ⋙ F) (IsFiltered.leftToMax j₁ j₂)
          rw [hι]
          exact hv₁
        have hw₂ : w₂ ≫ colimit.ι (D ⋙ F) j = u₂ := by
          dsimp only [w₂]
          rw [Category.assoc]
          have hι : F.map (D.map (IsFiltered.rightToMax j₁ j₂)) ≫ colimit.ι (D ⋙ F) j =
              colimit.ι (D ⋙ F) j₂ := colimit.w (D ⋙ F) (IsFiltered.rightToMax j₁ j₂)
          rw [hι]
          exact hv₂
        have hcomp : w₁ ≫ F.map (c.ι.app j) = w₂ ≫ F.map (c.ι.app j) := by
          rw [← hα_fac j, ← Category.assoc, ← Category.assoc, hw₁, hw₂]
          exact hu
        have hm : weightedSquareHomEquiv T φ g (D.obj j) w₁ ≫ c.ι.app j =
            weightedSquareHomEquiv T φ g (D.obj j) w₂ ≫ c.ι.app j := by
          rw [← weightedSquareHomEquiv_naturality, ← weightedSquareHomEquiv_naturality, hcomp]
        obtain ⟨k, e, he⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc _ _ hm
        have hwk : w₁ ≫ F.map (D.map e) = w₂ ≫ F.map (D.map e) := by
          apply (weightedSquareHomEquiv T φ g (D.obj k)).injective
          rw [weightedSquareHomEquiv_naturality T φ g w₁ (D.map e),
            weightedSquareHomEquiv_naturality T φ g w₂ (D.map e)]
          exact he
        have hιk : F.map (D.map e) ≫ colimit.ι (D ⋙ F) k = colimit.ι (D ⋙ F) j :=
          colimit.w (D ⋙ F) e
        rw [← hw₁, ← hw₂, ← hιk, ← Category.assoc, ← Category.assoc, hwk]
      · intro v
        obtain ⟨j, m, hm⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc
          (weightedSquareHomEquiv T φ g c.pt v)
        let vj : g ⟶ F.obj (D.obj j) := (weightedSquareHomEquiv T φ g (D.obj j)).symm m
        refine ⟨vj ≫ colimit.ι (D ⋙ F) j, ?_⟩
        dsimp only
        rw [Category.assoc, hα_fac j]
        apply (weightedSquareHomEquiv T φ g c.pt).injective
        rw [weightedSquareHomEquiv_naturality, Equiv.apply_symm_apply, hm]
    exact ⟨IsColimit.ofIsoColimit hcol (Cocone.ext (asIso α) hα_fac)⟩

section WeightedIterationAccessibility

attribute [local instance] cardOrderBot

variable [HasColimitsOfSize.{w, w} C]
  {ι : Type w} {A B : ι → C} (φ : ∀ i : ι, A i ⟶ B i)
  (T : EnrichedTensors V C)

/-- Ordinary action of one weighted small-object step on a morphism of arrows. -/
def weightedStepOrdinaryMap {f g : Arrow C} (m : f ⟶ g) :
    weightedStepObj φ T f ⟶ weightedStepObj φ T g :=
  pushout.desc
    (m.left ≫ weightedStepLeft φ T g)
    (Limits.Sigma.map (fun i : ι ↦
        (T.tensorParameter (B i)).map ((weightedSquareFunctor (V := V) (φ i)).map m)) ≫
      pushout.inr (Sigma.desc (fun i ↦ wTop φ T i g)) (Limits.Sigma.map (fun i ↦ wAtt φ T i g)))
    (by
      ext i
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_map_assoc]
      have hcomm : wTop φ T i f ≫ m.left =
          (T.tensorParameter (A i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
            wTop φ T i g := by
        apply (T.homEquiv (A i) _ _).injective
        rw [T.homEquiv_naturality, wTop, Equiv.apply_symm_apply,
          T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc,
          ← T.homEquiv_apply, wTop]
        erw [Equiv.apply_symm_apply]
        exact (weightedSquareFunctor_map_fst (V := V) (φ i) m).symm
      have hnat : wAtt φ T i f ≫
            (T.tensorParameter (B i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) =
          (T.tensorParameter (A i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
            wAtt φ T i g := by
        exact ((T.tensorBifunctor.map (φ i)).naturality
          ((weightedSquareFunctor (V := V) (φ i)).map m)).symm
      rw [← Category.assoc, hcomm, Category.assoc, ← Sigma.ι_comp_desc (fun j ↦ wTop φ T j g) i,
        Category.assoc]
      dsimp only [weightedStepLeft]
      rw [pushout.condition]
      have hmap_i : Sigma.ι (fun j ↦ T.tensor (A j) (enrichedSquareHom V (φ j) g.hom)) i ≫
            Limits.Sigma.map (fun j ↦ wAtt φ T j g) =
          wAtt φ T i g ≫ Sigma.ι (fun j ↦ T.tensor (B j) (enrichedSquareHom V (φ j) g.hom)) i :=
        Sigma.ι_map (fun j ↦ wAtt φ T j g) i
      rw [← Category.assoc (Sigma.ι _ i), hmap_i, Category.assoc, ← Category.assoc, ← hnat,
        Category.assoc]
      rfl)

@[reassoc (attr := simp)]
theorem weightedStepLeft_naturality {f g : Arrow C} (m : f ⟶ g) :
    weightedStepLeft φ T f ≫ weightedStepOrdinaryMap φ T m =
      m.left ≫ weightedStepLeft φ T g := by
  exact pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem weightedStepCell_naturality (i : ι) {f g : Arrow C} (m : f ⟶ g) :
    weightedStepCell φ T i f ≫ weightedStepOrdinaryMap φ T m =
      (T.tensorParameter (B i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
        weightedStepCell φ T i g := by
  dsimp only [weightedStepCell, weightedStepOrdinaryMap]
  rw [Category.assoc, pushout.inr_desc, Sigma.ι_map_assoc]
  rfl

@[reassoc (attr := simp)]
theorem weightedStepRight_naturality {f g : Arrow C} (m : f ⟶ g) :
    weightedStepOrdinaryMap φ T m ≫ weightedStepRight φ T g =
      weightedStepRight φ T f ≫ m.right := by
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc]
    change (weightedStepLeft φ T f ≫ weightedStepOrdinaryMap φ T m) ≫ weightedStepRight φ T g =
      (weightedStepLeft φ T f ≫ weightedStepRight φ T f) ≫ m.right
    rw [weightedStepLeft_naturality, Category.assoc, weightedStepLeft_comp_right,
      weightedStepLeft_comp_right, m.w]
  · ext i
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    change (weightedStepCell φ T i f ≫ weightedStepOrdinaryMap φ T m) ≫ weightedStepRight φ T g =
      (weightedStepCell φ T i f ≫ weightedStepRight φ T f) ≫ m.right
    rw [weightedStepCell_naturality, Category.assoc, weightedStepCell_comp_right,
      weightedStepCell_comp_right]
    apply (T.homEquiv (B i) _ _).injective
    have hL : T.homEquiv (B i) (enrichedSquareHom V (φ i) f.hom) g.right
          ((T.tensorParameter (B i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
            wBot φ T i g) =
        (weightedSquareFunctor (V := V) (φ i)).map m ≫ enrichedSquareSnd V (φ i) g.hom := by
      rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc,
        ← T.homEquiv_apply]
      change (weightedSquareFunctor (V := V) (φ i)).map m ≫
          (T.homEquiv (B i) (enrichedSquareHom V (φ i) g.hom) g.right)
            ((T.homEquiv (B i) (enrichedSquareHom V (φ i) g.hom) g.right).symm
              (enrichedSquareSnd V (φ i) g.hom)) = _
      rw [Equiv.apply_symm_apply]
    have hR : T.homEquiv (B i) (enrichedSquareHom V (φ i) f.hom) g.right
          (wBot φ T i f ≫ m.right) =
        enrichedSquareSnd V (φ i) f.hom ≫ eHomWhiskerLeft V (B i) m.right := by
      rw [T.homEquiv_naturality, wBot, Equiv.apply_symm_apply]
      rfl
    rw [hL, hR]
    exact weightedSquareFunctor_map_snd (V := V) (φ i) m

/-- One weighted small-object step as an endofunctor `Arrow C ⥤ Arrow C`. -/
def weightedStepArrowFunctor : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (weightedStepRight φ T f)
  map m := Arrow.homMk (weightedStepOrdinaryMap φ T m) m.right (weightedStepRight_naturality φ T m)
  map_id f := by
    ext
    · apply pushout.hom_ext
      · change weightedStepLeft φ T f ≫ weightedStepOrdinaryMap φ T (𝟙 f) =
          weightedStepLeft φ T f ≫ 𝟙 _
        rw [weightedStepLeft_naturality, Arrow.id_left, Category.id_comp, Category.comp_id]
      · ext i
        rw [← Category.assoc, ← Category.assoc]
        change weightedStepCell φ T i f ≫ weightedStepOrdinaryMap φ T (𝟙 f) =
          weightedStepCell φ T i f ≫ 𝟙 _
        rw [weightedStepCell_naturality, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    · rfl
  map_comp {f g k} m n := by
    ext
    · apply pushout.hom_ext
      · change weightedStepLeft φ T f ≫ weightedStepOrdinaryMap φ T (m ≫ n) =
          weightedStepLeft φ T f ≫ weightedStepOrdinaryMap φ T m ≫ weightedStepOrdinaryMap φ T n
        rw [weightedStepLeft_naturality, ← Category.assoc, weightedStepLeft_naturality,
          Category.assoc, weightedStepLeft_naturality, Arrow.comp_left, Category.assoc]
      · ext i
        rw [← Category.assoc, ← Category.assoc]
        change weightedStepCell φ T i f ≫ weightedStepOrdinaryMap φ T (m ≫ n) =
          weightedStepCell φ T i f ≫ weightedStepOrdinaryMap φ T m ≫ weightedStepOrdinaryMap φ T n
        rw [weightedStepCell_naturality, ← Category.assoc, weightedStepCell_naturality,
          Category.assoc, weightedStepCell_naturality, ← Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp]
    · rfl

/-- The natural transformation `𝟭 (Arrow C) ⟶ weightedStepArrowFunctor φ T`. -/
def weightedStepNatTrans : 𝟭 (Arrow C) ⟶ weightedStepArrowFunctor φ T where
  app f := Arrow.homMk (weightedStepLeft φ T f) (𝟙 f.right) (by
    dsimp only [weightedStepArrowFunctor, Arrow.mk_hom]
    rw [weightedStepLeft_comp_right]
    exact (Category.comp_id _).symm)
  naturality _ _ m := by
    ext
    · exact (weightedStepLeft_naturality φ T m).symm
    · dsimp only [weightedStepArrowFunctor, Arrow.homMk_right, Arrow.comp_right, Functor.id_map]
      exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem preservesColimit_colimit_functors {J K : Type w} [SmallCategory J] [SmallCategory K]
    {D₀ : Type*} [Category* D₀] [HasColimitsOfShape K D₀]
    (D : J ⥤ D₀) (F : K ⥤ D₀ ⥤ D₀) (h : ∀ k, PreservesColimit D (F.obj k)) :
    PreservesColimit D (colimit F) := by
  let : PreservesColimit D F.flip := preservesColimit_of_evaluation F.flip D h
  let : PreservesColimit D (F.flip ⋙ colim) := inferInstance
  exact preservesColimit_of_natIso D (colimitFlipIsoCompColim F.flip).symm

private theorem preservesColimit_colimit_functors_het {J : Type w} [SmallCategory J]
    {K : Type*} [SmallCategory K] {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [HasColimitsOfShape K D₂]
    (D : J ⥤ D₁) (F : K ⥤ D₁ ⥤ D₂) (h : ∀ k, PreservesColimit D (F.obj k)) :
    PreservesColimit D (colimit F) := by
  let : PreservesColimit D F.flip := preservesColimit_of_evaluation F.flip D h
  let : PreservesColimit D (F.flip ⋙ colim) := inferInstance
  exact preservesColimit_of_natIso D (colimitFlipIsoCompColim F.flip).symm

/-- If every `weightedSquareFunctor (φ i)` preserves `J`-colimits, then the
one-step weighted attachment functor `weightedStepArrowFunctor φ T` preserves
`J`-colimits. -/
theorem preservesColimitsOfShape_weightedStepArrowFunctor {J : Type w} [SmallCategory J]
    (hSq : ∀ i : ι, PreservesColimitsOfShape J (weightedSquareFunctor (V := V) (φ i))) :
    PreservesColimitsOfShape J (weightedStepArrowFunctor φ T) := by
  have hStepLeft : ∀ D : J ⥤ Arrow C, PreservesColimit D (weightedStepArrowFunctor φ T ⋙ Arrow.leftFunc) := by
    intro D
    -- Express `weightedStepObj φ T` as a pushout of `Arrow.leftFunc` and the two coproduct functors
    let Fsrc : Discrete ι ⥤ Arrow C ⥤ C :=
      Discrete.functor (fun i ↦ weightedSquareFunctor (V := V) (φ i) ⋙ T.tensorParameter (A i))
    let Ftgt : Discrete ι ⥤ Arrow C ⥤ C :=
      Discrete.functor (fun i ↦ weightedSquareFunctor (V := V) (φ i) ⋙ T.tensorParameter (B i))
    have hFsrc : PreservesColimit D (colimit Fsrc) := by
      refine preservesColimit_colimit_functors_het D Fsrc (fun ⟨i⟩ ↦ ?_)
      let : PreservesColimitsOfShape J (weightedSquareFunctor (V := V) (φ i)) := hSq i
      let : (T.tensorParameter (A i)).IsLeftAdjoint := (T.tensorParameterAdjunction (A i)).isLeftAdjoint
      dsimp only [Fsrc, Discrete.functor_obj]
      exact inferInstance
    have hFtgt : PreservesColimit D (colimit Ftgt) := by
      refine preservesColimit_colimit_functors_het D Ftgt (fun ⟨i⟩ ↦ ?_)
      let : PreservesColimitsOfShape J (weightedSquareFunctor (V := V) (φ i)) := hSq i
      let : (T.tensorParameter (B i)).IsLeftAdjoint := (T.tensorParameterAdjunction (B i)).isLeftAdjoint
      dsimp only [Ftgt, Discrete.functor_obj]
      exact inferInstance
    let srcIso (f : Arrow C) : (colimit Fsrc).obj f ≅ ∐ fun i : ι ↦ T.tensor (A i) (enrichedSquareHom V (φ i) f.hom) :=
      (colimitObjIsoColimitCompEvaluation Fsrc f) ≪≫
        HasColimit.isoOfNatIso (Discrete.natIso (fun _ ↦ Iso.refl _))
    let tgtIso (f : Arrow C) : (colimit Ftgt).obj f ≅ ∐ fun i : ι ↦ T.tensor (B i) (enrichedSquareHom V (φ i) f.hom) :=
      (colimitObjIsoColimitCompEvaluation Ftgt f) ≪≫
        HasColimit.isoOfNatIso (Discrete.natIso (fun _ ↦ Iso.refl _))
    have hιs (i : ι) (k : Arrow C) : (colimit.ι Fsrc ⟨i⟩).app k ≫ (srcIso k).hom =
        Sigma.ι (fun j ↦ T.tensor (A j) (enrichedSquareHom V (φ j) k.hom)) i := by
      dsimp only [srcIso]
      rw [Iso.trans_hom, ← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom,
        HasColimit.ι_isoOfNatIso_hom]
      exact Category.id_comp _
    have hιt (i : ι) (k : Arrow C) : (colimit.ι Ftgt ⟨i⟩).app k ≫ (tgtIso k).hom =
        Sigma.ι (fun j ↦ T.tensor (B j) (enrichedSquareHom V (φ j) k.hom)) i := by
      dsimp only [tgtIso]
      rw [Iso.trans_hom, ← Category.assoc, colimitObjIsoColimitCompEvaluation_ι_app_hom,
        HasColimit.ι_isoOfNatIso_hom]
      exact Category.id_comp _
    let α₁ : colimit Fsrc ⟶ Arrow.leftFunc :=
      { app f := (srcIso f).hom ≫ Sigma.desc (fun i ↦ wTop φ T i f)
        naturality f g m := by
          apply (isColimitOfPreserves ((evaluation _ _).obj f) (colimit.isColimit Fsrc)).hom_ext
          rintro ⟨i⟩
          dsimp only [Functor.mapCocone_ι_app, evaluation_obj_map, colimit.cocone_ι]
          have hnat := NatTrans.naturality (colimit.ι Fsrc ⟨i⟩) m
          dsimp only [Fsrc, Discrete.functor_obj, Functor.comp_obj, Functor.comp_map] at hnat ⊢
          rw [← Category.assoc ((colimit.ι Fsrc ⟨i⟩).app f), ← hnat, Category.assoc, Category.assoc,
            ← Category.assoc ((colimit.ι Fsrc ⟨i⟩).app g), hιs i g, Sigma.ι_comp_desc,
            ← Category.assoc ((colimit.ι Fsrc ⟨i⟩).app f), hιs i f, Sigma.ι_comp_desc_assoc]
          apply (T.homEquiv (A i) _ _).injective
          have hL : T.homEquiv (A i) (enrichedSquareHom V (φ i) f.hom) g.left
                ((T.tensorParameter (A i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
                  wTop φ T i g) =
              (weightedSquareFunctor (V := V) (φ i)).map m ≫ enrichedSquareFst V (φ i) g.hom := by
            rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc,
              ← T.homEquiv_apply]
            change (weightedSquareFunctor (V := V) (φ i)).map m ≫
                (T.homEquiv (A i) (enrichedSquareHom V (φ i) g.hom) g.left)
                  ((T.homEquiv (A i) (enrichedSquareHom V (φ i) g.hom) g.left).symm
                    (enrichedSquareFst V (φ i) g.hom)) = _
            rw [Equiv.apply_symm_apply]
          have hR : T.homEquiv (A i) (enrichedSquareHom V (φ i) f.hom) g.left
                (wTop φ T i f ≫ m.left) =
              enrichedSquareFst V (φ i) f.hom ≫ eHomWhiskerLeft V (A i) m.left := by
            rw [T.homEquiv_naturality, wTop, Equiv.apply_symm_apply]
            rfl
          change T.homEquiv (A i) (enrichedSquareHom V (φ i) f.hom) g.left
                ((T.tensorParameter (A i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
                  wTop φ T i g) =
              T.homEquiv (A i) (enrichedSquareHom V (φ i) f.hom) g.left
                (wTop φ T i f ≫ m.left)
          rw [hL, hR]
          exact weightedSquareFunctor_map_fst (V := V) (φ i) m }
    let α₂ : colimit Fsrc ⟶ colimit Ftgt :=
      { app f := (srcIso f).hom ≫ Limits.Sigma.map (fun i ↦ wAtt φ T i f) ≫ (tgtIso f).inv
        naturality f g m := by
          apply (isColimitOfPreserves ((evaluation _ _).obj f) (colimit.isColimit Fsrc)).hom_ext
          rintro ⟨i⟩
          dsimp only [Functor.mapCocone_ι_app, evaluation_obj_map, colimit.cocone_ι]
          have hιtInv (k : Arrow C) : Sigma.ι (fun j ↦ T.tensor (B j) (enrichedSquareHom V (φ j) k.hom)) i ≫
              (tgtIso k).inv = (colimit.ι Ftgt ⟨i⟩).app k :=
            (Iso.comp_inv_eq _).2 (hιt i k).symm
          have hnat1 := NatTrans.naturality (colimit.ι Fsrc ⟨i⟩) m
          have hnat2 := NatTrans.naturality (colimit.ι Ftgt ⟨i⟩) m
          dsimp only [Fsrc, Ftgt, Discrete.functor_obj, Functor.comp_obj, Functor.comp_map] at hnat1 hnat2 ⊢
          simp only [Category.assoc]
          rw [← Category.assoc ((colimit.ι Fsrc ⟨i⟩).app f) ((colimit Fsrc).map m), ← hnat1,
            Category.assoc, ← Category.assoc ((colimit.ι Fsrc ⟨i⟩).app g), hιs i g,
            Sigma.ι_map_assoc, hιtInv g,
            ← Category.assoc ((colimit.ι Fsrc ⟨i⟩).app f) (srcIso f).hom, hιs i f,
            Sigma.ι_map_assoc, ← Category.assoc _ (tgtIso f).inv, hιtInv f, ← hnat2,
            ← Category.assoc, ← Category.assoc]
          congr 1
          exact ((T.tensorBifunctor.map (φ i)).naturality
            ((weightedSquareFunctor (V := V) (φ i)).map m)) }
    let spanF : WalkingSpan ⥤ Arrow C ⥤ C := span α₁ α₂
    have hSpan : PreservesColimit D (colimit spanF) := by
      refine preservesColimit_colimit_functors_het D spanF (fun j ↦ ?_)
      cases j with
      | none => exact hFsrc
      | some p =>
        cases p with
        | left =>
          change PreservesColimit D Arrow.leftFunc
          exact inferInstance
        | right => exact hFtgt
    let spanIso (f : Arrow C) :
        spanF ⋙ (evaluation (Arrow C) C).obj f ≅
          span (Sigma.desc (fun i ↦ wTop φ T i f)) (Limits.Sigma.map (fun i ↦ wAtt φ T i f)) :=
      NatIso.ofComponents (fun j ↦ match j with
        | none => srcIso f
        | some WalkingPair.left => Iso.refl _
        | some WalkingPair.right => tgtIso f) (fun {j₁ j₂} u ↦ by
        cases u with
        | id => simp
        | init p =>
          cases p with
          | left => simp [spanF, α₁]
          | right => simp [spanF, α₂])
    let stepCompIso (f : Arrow C) :
        (colimit spanF).obj f ≅ (weightedStepArrowFunctor φ T ⋙ Arrow.leftFunc).obj f :=
      (colimitObjIsoColimitCompEvaluation spanF f) ≪≫ HasColimit.isoOfNatIso (spanIso f)
    have hNatIso : colimit spanF ≅ weightedStepArrowFunctor φ T ⋙ Arrow.leftFunc :=
      NatIso.ofComponents stepCompIso (fun {f g} m ↦ by
        apply (isColimitOfPreserves ((evaluation _ _).obj f) (colimit.isColimit spanF)).hom_ext
        intro j
        dsimp only [Functor.mapCocone_ι_app, evaluation_obj_map, colimit.cocone_ι]
        cases j with
        | none =>
          have hnat := NatTrans.naturality (colimit.ι spanF none) m
          rw [← Category.assoc ((colimit.ι spanF none).app f), ← hnat, Category.assoc]
          dsimp only [stepCompIso, Iso.trans_hom]
          rw [← Category.assoc ((colimit.ι spanF none).app g),
            colimitObjIsoColimitCompEvaluation_ι_app_hom,
            ← Category.assoc ((colimit.ι spanF none).app f),
            ← Category.assoc ((colimit.ι spanF none).app f),
            colimitObjIsoColimitCompEvaluation_ι_app_hom,
            Category.assoc (colimit.ι (spanF ⋙ (evaluation _ _).obj f) none),
            HasColimit.ι_isoOfNatIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom]
          dsimp only [spanIso, NatIso.ofComponents_hom_app]
          have hnl (k : Arrow C) : colimit.ι (span (Sigma.desc (fun i ↦ wTop φ T i k))
              (Limits.Sigma.map (fun i ↦ wAtt φ T i k))) none =
              Sigma.desc (fun i ↦ wTop φ T i k) ≫ weightedStepLeft φ T k := by
            simpa [weightedStepLeft, pushout.inl] using
              (colimit.w (span (Sigma.desc (fun i ↦ wTop φ T i k))
                (Limits.Sigma.map (fun i ↦ wAtt φ T i k))) WalkingSpan.Hom.fst).symm
          rw [hnl f, hnl g, Category.assoc]
          dsimp only [spanF, Functor.comp_map, Arrow.leftFunc_map, weightedStepArrowFunctor, Arrow.homMk_left]
          rw [weightedStepLeft_naturality]
          have hα₁ := congrArg (· ≫ weightedStepLeft φ T g) (NatTrans.naturality α₁ m)
          dsimp only [α₁, Arrow.leftFunc_map] at hα₁
          simp only [Category.assoc] at hα₁
          exact hα₁
        | some p =>
          cases p with
          | left =>
            have hnat := NatTrans.naturality (colimit.ι spanF (some WalkingPair.left)) m
            rw [← Category.assoc ((colimit.ι spanF (some WalkingPair.left)).app f), ← hnat, Category.assoc]
            dsimp only [stepCompIso, Iso.trans_hom]
            rw [← Category.assoc ((colimit.ι spanF (some WalkingPair.left)).app g),
              colimitObjIsoColimitCompEvaluation_ι_app_hom,
              ← Category.assoc ((colimit.ι spanF (some WalkingPair.left)).app f),
              ← Category.assoc ((colimit.ι spanF (some WalkingPair.left)).app f),
              colimitObjIsoColimitCompEvaluation_ι_app_hom,
              Category.assoc (colimit.ι (spanF ⋙ (evaluation _ _).obj f) (some WalkingPair.left)),
              HasColimit.ι_isoOfNatIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom]
            dsimp only [spanIso, NatIso.ofComponents_hom_app, Iso.refl_hom,
              Functor.comp_map, Arrow.leftFunc_map, weightedStepArrowFunctor, Arrow.homMk_left]
            rw [Category.id_comp, Category.id_comp]
            exact (weightedStepLeft_naturality φ T m).symm
          | right =>
            have hnat := NatTrans.naturality (colimit.ι spanF (some WalkingPair.right)) m
            rw [← Category.assoc ((colimit.ι spanF (some WalkingPair.right)).app f), ← hnat, Category.assoc]
            dsimp only [stepCompIso, Iso.trans_hom]
            rw [← Category.assoc ((colimit.ι spanF (some WalkingPair.right)).app g),
              colimitObjIsoColimitCompEvaluation_ι_app_hom,
              ← Category.assoc ((colimit.ι spanF (some WalkingPair.right)).app f),
              ← Category.assoc ((colimit.ι spanF (some WalkingPair.right)).app f),
              colimitObjIsoColimitCompEvaluation_ι_app_hom,
              Category.assoc (colimit.ι (spanF ⋙ (evaluation _ _).obj f) (some WalkingPair.right)),
              HasColimit.ι_isoOfNatIso_hom_assoc, HasColimit.ι_isoOfNatIso_hom]
            dsimp only [spanIso, spanF, NatIso.ofComponents_hom_app,
              Functor.comp_map, Arrow.leftFunc_map, weightedStepArrowFunctor, Arrow.homMk_left]
            apply (isColimitOfPreserves ((evaluation _ _).obj f) (colimit.isColimit Ftgt)).hom_ext
            rintro ⟨i⟩
            dsimp only [Functor.mapCocone_ι_app, evaluation_obj_map, colimit.cocone_ι]
            have hnt := NatTrans.naturality (colimit.ι Ftgt ⟨i⟩) m
            dsimp only [Ftgt, Discrete.functor_obj, Functor.comp_obj, Functor.comp_map] at hnt ⊢
            change (colimit.ι Ftgt ⟨i⟩).app f ≫ (colimit Ftgt).map m ≫
                (tgtIso g).hom ≫ colimit.ι (span (Sigma.desc fun i ↦ wTop φ T i g)
                  (Limits.Sigma.map fun i ↦ wAtt φ T i g)) (some WalkingPair.right) =
              (colimit.ι Ftgt ⟨i⟩).app f ≫ (tgtIso f).hom ≫
                colimit.ι (span (Sigma.desc fun i ↦ wTop φ T i f)
                  (Limits.Sigma.map fun i ↦ wAtt φ T i f)) (some WalkingPair.right) ≫
                weightedStepOrdinaryMap φ T m
            rw [← Category.assoc ((colimit.ι Ftgt ⟨i⟩).app f) ((colimit Ftgt).map m),
              ← hnt, Category.assoc, ← Category.assoc ((colimit.ι Ftgt ⟨i⟩).app g), hιt i g,
              ← Category.assoc ((colimit.ι Ftgt ⟨i⟩).app f), hιt i f,
              ← Category.assoc (Sigma.ι _ i)]
            exact (weightedStepCell_naturality φ T i m).symm)
    exact preservesColimit_of_natIso D hNatIso
  constructor
  intro D
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit (L := 𝟭 C) (R := 𝟭 C) ?_ ?_⟩
  · have : PreservesColimit D (weightedStepArrowFunctor φ T ⋙ Arrow.leftFunc) := hStepLeft D
    exact isColimitOfPreserves (weightedStepArrowFunctor φ T ⋙ Arrow.leftFunc) hc
  · let cR : Cocone (D ⋙ Arrow.rightFunc) := Arrow.rightFunc.mapCocone c
    have hcR : IsColimit cR := isColimitOfPreserves Arrow.rightFunc hc
    exact IsColimit.ofIsoColimit hcR (Cocone.ext (Iso.refl _) (fun _ ↦ by simp [cR, weightedStepArrowFunctor]))

/-- Transfinite iteration of `weightedStepArrowFunctor φ T` along `WeightedIterIndex κ`
as an endofunctor `Arrow C ⥤ Arrow C`. -/
def weightedIterArrowFunctor (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    WeightedIterIndex κ ⥤ Arrow C ⥤ Arrow C :=
  (SuccStruct.ofNatTrans (weightedStepNatTrans φ T)).iterationFunctor (WeightedIterIndex κ)

/-- The resulting `κ`-stage iterated functor `Arrow C ⥤ Arrow C`. -/
def weightedFactorArrowFunctor (κ : Cardinal.{w}) [Fact κ.IsRegular] : Arrow C ⥤ Arrow C :=
  (SuccStruct.ofNatTrans (weightedStepNatTrans φ T)).iteration (WeightedIterIndex κ)

/-- `weightedFactorArrowFunctor φ T κ` preserves `J`-colimits whenever every
`weightedSquareFunctor (φ i)` does. -/
theorem preservesColimitsOfShape_weightedFactorArrowFunctor (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {J : Type w} [SmallCategory J]
    (hSq : ∀ i : ι, PreservesColimitsOfShape J (weightedSquareFunctor (V := V) (φ i))) :
    PreservesColimitsOfShape J (weightedFactorArrowFunctor φ T κ) := by
  have hStep : PreservesColimitsOfShape J (weightedStepArrowFunctor φ T) :=
    preservesColimitsOfShape_weightedStepArrowFunctor φ T hSq
  constructor
  intro D
  let Φ := SuccStruct.ofNatTrans (weightedStepNatTrans φ T)
  have h (α : WeightedIterIndex κ) : PreservesColimit D ((Φ.iterationFunctor (WeightedIterIndex κ)).obj α) := by
    induction α using SuccOrder.limitRecOn with
    | isMin α hα =>
      rw [show α = ⊥ from le_antisymm (hα bot_le) bot_le]
      let : PreservesColimit D Φ.X₀ := inferInstanceAs (PreservesColimit D (𝟭 (Arrow C)))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).symm
    | succ α hα ih =>
      let := ih
      have : PreservesColimit D (Φ.succ ((Φ.iterationFunctor (WeightedIterIndex κ)).obj α)) :=
        inferInstanceAs (PreservesColimit D
          (((Φ.iterationFunctor (WeightedIterIndex κ)).obj α) ⋙ weightedStepArrowFunctor φ T))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjSuccIso α hα).symm
    | isSuccLimit α hα ih =>
      let := hasColimitsOfShape_of_isSuccLimit (Arrow C) α hα
      let G := (Set.principalSegIio α).monotone.functor ⋙ Φ.iterationFunctor (WeightedIterIndex κ)
      let c := (Set.principalSegIio α).cocone (Φ.iterationFunctor (WeightedIterIndex κ))
      let hc := (Φ.iterationFunctor (WeightedIterIndex κ)).isColimitOfIsWellOrderContinuous α hα
      let := preservesColimit_colimit_functors D G (fun j ↦ ih j.1 j.2)
      exact preservesColimit_of_natIso D (colimit.isoColimitCocone ⟨c, hc⟩)
  exact preservesColimit_colimit_functors D (Φ.iterationFunctor (WeightedIterIndex κ)) h

/-- Compatibility between the ordinary one-step map `weightedStepOrdinaryMap`
and the enriched one-step map `weightedStepEnrichedMap`. -/
theorem eHomEquiv_weightedStepOrdinaryMap (S : EnrichedCotensors V C)
    {f g : Arrow C} (m : f ⟶ g) :
    eHomEquiv V (weightedStepOrdinaryMap φ T m) =
      enrichedSquareLift V (eHomEquiv V m.left) (eHomEquiv V m.right) (by
        rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, m.w]) ≫
      weightedStepEnrichedMap φ T S f g := by
  apply weightedStepEHom_ext φ T S
  · rw [← eHomEquiv_comp_eHomWhiskerRight, weightedStepLeft_naturality,
      eHomEquiv_comp_eHomWhiskerLeft, Category.assoc, weightedStepEnrichedMap_left,
      enrichedSquareLift_fst_assoc]
  · intro i
    rw [← eHomEquiv_comp_eHomWhiskerRight, weightedStepCell_naturality,
      Category.assoc, weightedStepEnrichedMap_cell]
    apply (T.equiv (B i)).injective
    have heqL : T.equiv (B i) (eHomEquiv V
          ((T.tensorParameter (B i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
            weightedStepCell φ T i g)) =
        (ρ_ (enrichedSquareHom V (φ i) f.hom)).hom ≫
          (weightedSquareFunctor (V := V) (φ i)).map m ≫
          T.unit (B i) (enrichedSquareHom V (φ i) g.hom) ≫
          eHomWhiskerLeft V (B i) (weightedStepCell φ T i g) := by
      have hρ : (ρ_ (enrichedSquareHom V (φ i) f.hom)).inv ≫
            T.equiv (B i) (eHomEquiv V
              ((T.tensorParameter (B i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
                weightedStepCell φ T i g)) =
          T.homEquiv (B i) (enrichedSquareHom V (φ i) f.hom) (weightedStepObj φ T g)
            ((T.tensorParameter (B i)).map ((weightedSquareFunctor (V := V) (φ i)).map m) ≫
              weightedStepCell φ T i g) := rfl
      rw [← Iso.inv_comp_eq]
      erw [hρ]
      rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc]
      rfl
    erw [heqL]
    rw [T.equiv_natural_parameter, Equiv.apply_symm_apply]
    have hsq : (enrichedSquareHom V (φ i) f.hom ◁
          enrichedSquareLift V (eHomEquiv V m.left) (eHomEquiv V m.right) (by
            rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, m.w])) ≫
          enrichedSquareComp V (φ i) f.hom g.hom =
        (ρ_ (enrichedSquareHom V (φ i) f.hom)).hom ≫
          (weightedSquareFunctor (V := V) (φ i)).map m := by
      apply enrichedSquareHom_ext V
      · simp only [Category.assoc, enrichedSquareComp_fst, weightedSquareFunctor_map_fst]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          enrichedSquareLift_fst]
        dsimp only [eHomWhiskerLeft]
        rw [tensorHom_def_assoc, ← Category.assoc (ρ_ _).hom, ← rightUnitor_naturality,
          Category.assoc, Iso.hom_inv_id_assoc]
      · simp only [Category.assoc, enrichedSquareComp_snd, weightedSquareFunctor_map_snd]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          enrichedSquareLift_snd]
        dsimp only [eHomWhiskerLeft]
        rw [tensorHom_def_assoc, ← Category.assoc (ρ_ _).hom, ← rightUnitor_naturality,
          Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc]
    erw [← hsq]
    rw [Category.assoc]

/-- For any preorder `K` with a least element `k₀` (`∀ k, k₀ ≤ k`), the constant
cocone at `X` with identity legs is a colimit cocone. -/
private def isColimitConstCoconeOfBot {K : Type w} [Preorder K] (k₀ : K) (hk₀ : ∀ k : K, k₀ ≤ k)
    (X : C) :
    IsColimit (Cocone.mk X
      { app := fun _ ↦ 𝟙 X
        naturality := fun _ _ _ ↦ by simp } : Cocone ((Functor.const K).obj X)) where
  desc s := s.ι.app k₀
  fac s k := by
    dsimp
    rw [Category.id_comp]
    have hw := s.w (homOfLE (hk₀ k))
    dsimp only [Functor.const_obj_map] at hw
    erw [Category.id_comp] at hw
    exact hw.symm
  uniq s m hm := by
    simpa using hm k₀

/-- Functor `Over X ⥤ Arrow C` sending `u : Over X` to `Arrow.mk u.hom`. -/
private def overToArrow (X : C) : Over X ⥤ Arrow C where
  obj u := Arrow.mk u.hom
  map f := Arrow.homMk f.left (𝟙 X) (by simp)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

/-- `overToArrow X` preserves colimits indexed by any preorder `K` with a least element. -/
private def isColimitMapCoconeOverToArrow {K : Type w} [Preorder K] (k₀ : K) (hk₀ : ∀ k : K, k₀ ≤ k)
    {X : C} {D : K ⥤ Over X} {c : Cocone D} (hc : IsColimit c) :
    IsColimit ((overToArrow X).mapCocone c) := by
  refine Comma.fstSndJointlyReflectColimit (L := 𝟭 C) (R := 𝟭 C) ?_ ?_
  · have hF : IsColimit ((Over.forget X).mapCocone c) :=
      isColimitOfPreserves (Over.forget X) hc
    exact IsColimit.ofIsoColimit hF (Cocone.ext (Iso.refl _) (fun _ ↦ by simp [overToArrow]))
  · exact IsColimit.ofIsoColimit (isColimitConstCoconeOfBot k₀ hk₀ X)
      (Cocone.ext (Iso.refl _) (fun _ ↦ by simp [overToArrow]))

/-- Coherent comparison between the `Arrow C`-valued transfinite iteration
`weightedIterArrowFunctor` and the `Over f.right`-valued iteration
`weightedIterDiagram` up to stage `α`. -/
private structure IterArrowBridge (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (f : Arrow C) (α : WeightedIterIndex κ) where
  iso (β : WeightedIterIndex κ) (hβ : β ≤ α) :
    ((weightedIterArrowFunctor φ T κ).obj β).obj f ≅ Arrow.mk (weightedIterRight φ T κ f β)
  iso_bot :
    (iso ⊥ bot_le).hom =
      (((SuccStruct.ofNatTrans (weightedStepNatTrans φ T)).iterationFunctorObjBotIso
          (WeightedIterIndex κ)).app f).hom ≫
        (Arrow.isoMk (f := f) (g := Arrow.mk (weightedIterRight φ T κ f ⊥))
          (weightedIterBotIso φ T κ f).symm (Iso.refl f.right)
          (by simp [weightedIterBotIso_inv_comp])).hom
  iso_succ (β : WeightedIterIndex κ) (hβ : ¬ IsMax β) (hsucc : Order.succ β ≤ α) :
    (iso (Order.succ β) hsucc).hom =
      (((SuccStruct.ofNatTrans (weightedStepNatTrans φ T)).iterationFunctorObjSuccIso
          β hβ).app f).hom ≫
        (weightedStepArrowFunctor φ T).map (iso β ((Order.le_succ β).trans hsucc)).hom ≫
        (Arrow.isoMk (f := Arrow.mk (weightedStepRight φ T (Arrow.mk (weightedIterRight φ T κ f β))))
          (g := Arrow.mk (weightedIterRight φ T κ f (Order.succ β)))
          (weightedIterSuccIso φ T κ f β hβ).symm (Iso.refl f.right)
          (by simp [weightedIterSuccIso_inv_comp])).hom
  compat {β₁ β₂ : WeightedIterIndex κ} (h₁₂ : β₁ ≤ β₂) (h₂ : β₂ ≤ α) :
    (((weightedIterArrowFunctor φ T κ).map (homOfLE h₁₂)).app f) ≫ (iso β₂ h₂).hom =
      (iso β₁ (h₁₂.trans h₂)).hom ≫
        Arrow.homMk (f := Arrow.mk (weightedIterRight φ T κ f β₁))
          (g := Arrow.mk (weightedIterRight φ T κ f β₂))
          (weightedIterMap φ T κ f h₁₂) (𝟙 f.right) (by simp)

private theorem iterArrowBridge_unique {κ : Cardinal.{w}} [Fact κ.IsRegular]
    {f : Arrow C} {α₁ α₂ : WeightedIterIndex κ}
    (b₁ : IterArrowBridge φ T κ f α₁) (b₂ : IterArrowBridge φ T κ f α₂)
    (β : WeightedIterIndex κ) (h₁ : β ≤ α₁) (h₂ : β ≤ α₂) :
    (b₁.iso β h₁).hom = (b₂.iso β h₂).hom := by
  induction β using SuccOrder.limitRecOn with
  | isMin β hβ =>
    have hbot : β = ⊥ := le_antisymm (hβ bot_le) bot_le
    subst hbot
    rw [b₁.iso_bot, b₂.iso_bot]
  | succ β hβ ih =>
    rw [b₁.iso_succ β hβ h₁, b₂.iso_succ β hβ h₂,
      ih ((Order.le_succ β).trans h₁) ((Order.le_succ β).trans h₂)]
  | isSuccLimit β hβ ih =>
    let Φ := SuccStruct.ofNatTrans (weightedStepNatTrans φ T)
    have hcol : IsColimit (((evaluation (Arrow C) (Arrow C)).obj f).mapCocone
        ((Set.principalSegIio β).cocone (Φ.iterationFunctor (WeightedIterIndex κ)))) :=
      isColimitOfPreserves ((evaluation (Arrow C) (Arrow C)).obj f)
        ((Φ.iterationFunctor (WeightedIterIndex κ)).isColimitOfIsWellOrderContinuous β hβ)
    apply hcol.hom_ext
    rintro ⟨γ, hγ⟩
    change (((weightedIterArrowFunctor φ T κ).map (homOfLE hγ.le)).app f) ≫ (b₁.iso β h₁).hom =
      (((weightedIterArrowFunctor φ T κ).map (homOfLE hγ.le)).app f) ≫ (b₂.iso β h₂).hom
    rw [b₁.compat hγ.le h₁, b₂.compat hγ.le h₂, ih γ hγ (hγ.le.trans h₁) (hγ.le.trans h₂)]

private theorem iterArrowBridge_exists (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (f : Arrow C) (α : WeightedIterIndex κ) :
    Nonempty (IterArrowBridge φ T κ f α) := by
  let Φ := SuccStruct.ofNatTrans (weightedStepNatTrans φ T)
  induction α using SuccOrder.limitRecOn with
  | isMin α hα =>
    have hbot : α = ⊥ := le_antisymm (hα bot_le) bot_le
    subst hbot
    refine ⟨{
      iso β hβ := by
        have hβ' : β = ⊥ := le_antisymm hβ bot_le
        subst hβ'
        exact ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).app f) ≪≫
          Arrow.isoMk (f := f) (g := Arrow.mk (weightedIterRight φ T κ f ⊥))
            (weightedIterBotIso φ T κ f).symm (Iso.refl f.right) (by
            simp [weightedIterBotIso_inv_comp])
      iso_bot := rfl
      iso_succ β hβ hsucc :=
        absurd (lt_of_lt_of_le (Order.lt_succ_of_not_isMax hβ) hsucc) (not_lt_of_ge bot_le)
      compat {β₁ β₂} h₁₂ h₂ := by
        have h1 : β₁ = ⊥ := le_antisymm (h₁₂.trans h₂) bot_le
        have h2 : β₂ = ⊥ := le_antisymm h₂ bot_le
        subst h1 h2
        have hhom : homOfLE h₁₂ = 𝟙 ⊥ := Subsingleton.elim _ _
        rw [hhom, CategoryTheory.Functor.map_id]
        ext <;> simp [weightedIterMap_refl] }⟩
  | succ α hα ih =>
    obtain ⟨b⟩ := ih
    let isoSucc : ((weightedIterArrowFunctor φ T κ).obj (Order.succ α)).obj f ≅
        Arrow.mk (weightedIterRight φ T κ f (Order.succ α)) :=
      ((Φ.iterationFunctorObjSuccIso α hα).app f) ≪≫
        (weightedStepArrowFunctor φ T).mapIso (b.iso α le_rfl) ≪≫
        Arrow.isoMk (f := Arrow.mk (weightedStepRight φ T (Arrow.mk (weightedIterRight φ T κ f α))))
          (g := Arrow.mk (weightedIterRight φ T κ f (Order.succ α)))
          (weightedIterSuccIso φ T κ f α hα).symm (Iso.refl f.right) (by
          simp [weightedIterSuccIso_inv_comp])
    have hstep : (((weightedIterArrowFunctor φ T κ).map (homOfLE (Order.le_succ α))).app f) ≫
        isoSucc.hom =
        (b.iso α le_rfl).hom ≫
          Arrow.homMk (f := Arrow.mk (weightedIterRight φ T κ f α))
            (g := Arrow.mk (weightedIterRight φ T κ f (Order.succ α)))
            (weightedIterMap φ T κ f (Order.le_succ α)) (𝟙 f.right) (by simp) := by
      have hsuccMap : (((weightedIterArrowFunctor φ T κ).map (homOfLE (Order.le_succ α))).app f) ≫
            (Φ.iterationFunctorObjSuccIso α hα).hom.app f =
          (weightedStepNatTrans φ T).app (((weightedIterArrowFunctor φ T κ).obj α).obj f) := by
        have h1 := congrArg (fun η ↦ η.app f ≫ (Φ.iterationFunctorObjSuccIso α hα).hom.app f)
          (Φ.iterationFunctor_map_succ α hα)
        simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h1
        exact h1
      dsimp only [isoSucc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
      rw [← Category.assoc, ← Category.assoc, hsuccMap]
      ext
      · dsimp only [weightedStepNatTrans, weightedStepArrowFunctor,
          Functor.comp_obj, Functor.comp_map, Arrow.comp_left, Arrow.homMk_left]
        simp only [Arrow.isoMk_hom_left, Iso.symm_hom]
        rw [Category.assoc, ← Category.assoc (weightedStepLeft φ T _),
          weightedStepLeft_naturality, Category.assoc, ← weightedIterMap_succ φ T κ f α hα]
      · simp [weightedStepNatTrans, weightedStepArrowFunctor]
    refine ⟨{
      iso β hβ :=
        if h : β ≤ α then b.iso β h
        else eqToIso (congrArg (fun γ ↦ ((weightedIterArrowFunctor φ T κ).obj γ).obj f)
          (le_antisymm hβ (Order.succ_le_of_lt (not_le.1 h)))) ≪≫ isoSucc ≪≫
          eqToIso (congrArg (fun γ ↦ Arrow.mk (weightedIterRight φ T κ f γ))
            (le_antisymm hβ (Order.succ_le_of_lt (not_le.1 h))).symm)
      iso_bot := by
        simp only [bot_le, ↓reduceDIte]
        exact b.iso_bot
      iso_succ β hβ hsucc := by
        by_cases hs : Order.succ β ≤ α
        · have hβα : β ≤ α := (Order.le_succ β).trans hs
          simp only [hs, hβα, ↓reduceDIte]
          exact b.iso_succ β hβ hs
        · have hβα : β = α := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hs (Order.succ_le_of_lt hlt)
            · exact not_lt_of_ge (Order.succ_le_of_lt hgt)
                (lt_of_lt_of_le (Order.lt_succ_of_not_isMax hβ) hsucc)
          subst hβα
          simp only [hs, le_rfl, ↓reduceDIte, eqToIso_refl, Iso.refl_trans, Iso.trans_refl,
            isoSucc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
          rfl
      compat {β₁ β₂} h₁₂ h₂ := by
        by_cases h2 : β₂ ≤ α
        · have h1 : β₁ ≤ α := h₁₂.trans h2
          simp only [h2, h1, ↓reduceDIte]
          exact b.compat h₁₂ h2
        · have hβ₂ : β₂ = Order.succ α := le_antisymm h₂ (Order.succ_le_of_lt (not_le.1 h2))
          subst hβ₂
          by_cases h1 : β₁ ≤ α
          · simp only [h2, h1, ↓reduceDIte, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
            have hfac : homOfLE h₁₂ = homOfLE h1 ≫ homOfLE (Order.le_succ α) :=
              Subsingleton.elim _ _
            rw [hfac, Functor.map_comp, NatTrans.comp_app, Category.assoc, hstep,
              ← Category.assoc, b.compat h1 le_rfl, Category.assoc]
            ext
            · simp [weightedIterMap_comp]
            · simp
          · have hβ₁ : β₁ = Order.succ α := le_antisymm h₁₂ (Order.succ_le_of_lt (not_le.1 h1))
            subst hβ₁
            simp only [h2, ↓reduceDIte, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
            have hhom : homOfLE h₁₂ = 𝟙 _ := Subsingleton.elim _ _
            rw [hhom, CategoryTheory.Functor.map_id]
            ext <;> simp [weightedIterMap_refl] }⟩
  | isSuccLimit α hα ih =>
    let br (γ : WeightedIterIndex κ) (hγ : γ < α) : IterArrowBridge φ T κ f γ := (ih γ hγ).some
    have hbotLt : (⊥ : WeightedIterIndex κ) < α :=
      lt_of_le_of_ne bot_le (fun h ↦ hα.1 (by rw [← h]; exact isMin_bot))
    let D₁ : Set.Iio α ⥤ Arrow C :=
      (Set.principalSegIio α).monotone.functor ⋙ weightedIterArrowFunctor φ T κ ⋙
        (evaluation (Arrow C) (Arrow C)).obj f
    let D₂ : Set.Iio α ⥤ Arrow C :=
      (Set.principalSegIio α).monotone.functor ⋙ weightedIterDiagram φ T κ f ⋙
        overToArrow f.right
    let eD : D₁ ≅ D₂ :=
      NatIso.ofComponents (fun γ ↦ (br γ.1 γ.2).iso γ.1 le_rfl) (fun {γ₁ γ₂} u ↦ by
        have hle : γ₁.1 ≤ γ₂.1 := leOfHom u
        have hbr : ((br γ₁.1 γ₁.2).iso γ₁.1 le_rfl).hom = ((br γ₂.1 γ₂.2).iso γ₁.1 hle).hom :=
          iterArrowBridge_unique φ T (br γ₁.1 γ₁.2) (br γ₂.1 γ₂.2) γ₁.1 le_rfl hle
        rw [hbr]
        exact (br γ₂.1 γ₂.2).compat hle le_rfl)
    let c₁ : Cocone D₁ :=
      ((evaluation (Arrow C) (Arrow C)).obj f).mapCocone
        ((Set.principalSegIio α).cocone (Φ.iterationFunctor (WeightedIterIndex κ)))
    have hc₁ : IsColimit c₁ :=
      isColimitOfPreserves ((evaluation (Arrow C) (Arrow C)).obj f)
        ((Φ.iterationFunctor (WeightedIterIndex κ)).isColimitOfIsWellOrderContinuous α hα)
    let c₂ : Cocone D₂ :=
      (overToArrow f.right).mapCocone
        ((Set.principalSegIio α).cocone (weightedIterDiagram φ T κ f))
    have hc₂ : IsColimit c₂ :=
      isColimitMapCoconeOverToArrow ⟨⊥, hbotLt⟩ (fun γ ↦ show (⊥ : WeightedIterIndex κ) ≤ γ.1 from bot_le)
        ((weightedIterDiagram φ T κ f).isColimitOfIsWellOrderContinuous α hα)
    let c₁' : Cocone D₂ := (Cocone.precompose eD.inv).obj c₁
    have hc₁' : IsColimit c₁' := (IsColimit.precomposeInvEquiv eD c₁).symm hc₁
    let isoLim : ((weightedIterArrowFunctor φ T κ).obj α).obj f ≅
        Arrow.mk (weightedIterRight φ T κ f α) :=
      IsColimit.coconePointUniqueUpToIso hc₁' hc₂
    have hlimCompat (γ : WeightedIterIndex κ) (hγ : γ < α) :
        (((weightedIterArrowFunctor φ T κ).map (homOfLE hγ.le)).app f) ≫ isoLim.hom =
          ((br γ hγ).iso γ le_rfl).hom ≫
            Arrow.homMk (f := Arrow.mk (weightedIterRight φ T κ f γ))
              (g := Arrow.mk (weightedIterRight φ T κ f α))
              (weightedIterMap φ T κ f hγ.le) (𝟙 f.right) (by simp) := by
      have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom hc₁' hc₂ ⟨γ, hγ⟩
      have hfac' := congrArg (eD.hom.app ⟨γ, hγ⟩ ≫ ·) hfac
      dsimp only [c₁', c₁, c₂, eD, Cocone.precompose, NatTrans.comp_app,
        NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
        Functor.mapCocone_ι_app, evaluation_obj_map] at hfac'
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hfac'
      exact hfac'
    refine ⟨{
      iso β hβ :=
        if h : β < α then (br β h).iso β le_rfl
        else eqToIso (congrArg (fun γ ↦ ((weightedIterArrowFunctor φ T κ).obj γ).obj f)
          (le_antisymm hβ (not_lt.1 h))) ≪≫ isoLim ≪≫
          eqToIso (congrArg (fun γ ↦ Arrow.mk (weightedIterRight φ T κ f γ))
            (le_antisymm hβ (not_lt.1 h)).symm)
      iso_bot := by
        simp only [hbotLt, ↓reduceDIte]
        exact (br ⊥ hbotLt).iso_bot
      iso_succ β hβ hsucc := by
        have hlt : Order.succ β < α := by
          rcases lt_or_eq_of_le hsucc with h | h
          · exact h
          · exact ((hα.succ_lt ((Order.lt_succ_of_not_isMax hβ).trans_eq h)).ne h).elim
        have hβlt : β < α := lt_of_le_of_lt (Order.le_succ β) hlt
        simp only [hlt, hβlt, ↓reduceDIte]
        rw [(br (Order.succ β) hlt).iso_succ β hβ le_rfl]
        congr 3
        exact iterArrowBridge_unique φ T (br (Order.succ β) hlt) (br β hβlt) β
          (Order.le_succ β) le_rfl
      compat {β₁ β₂} h₁₂ h₂ := by
        by_cases h2 : β₂ < α
        · have h1 : β₁ < α := lt_of_le_of_lt h₁₂ h2
          simp only [h2, h1, ↓reduceDIte]
          rw [iterArrowBridge_unique φ T (br β₁ h1) (br β₂ h2) β₁ le_rfl h₁₂]
          exact (br β₂ h2).compat h₁₂ le_rfl
        · have hβ₂ : β₂ = α := le_antisymm h₂ (not_lt.1 h2)
          subst β₂
          simp only [lt_irrefl, ↓reduceDIte, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
          by_cases h1 : β₁ < α
          · simp only [h1, ↓reduceDIte]
            exact hlimCompat β₁ h1
          · have hβ₁ : β₁ = α := le_antisymm h₁₂ (not_lt.1 h1)
            subst β₁
            simp only [lt_irrefl, ↓reduceDIte, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
            have hhom : homOfLE h₁₂ = 𝟙 α := Subsingleton.elim _ _
            rw [hhom, CategoryTheory.Functor.map_id]
            ext <;> simp [weightedIterMap_refl] }⟩

/-- Canonical isomorphism at stage `α` between the `Arrow C`-valued iteration
and `Arrow.mk (weightedIterRight φ T κ f α)`. -/
private def iterArrowIso (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (f : Arrow C) (α : WeightedIterIndex κ) :
    ((weightedIterArrowFunctor φ T κ).obj α).obj f ≅ Arrow.mk (weightedIterRight φ T κ f α) :=
  (iterArrowBridge_exists φ T κ f α).some.iso α le_rfl

private theorem iterArrowIso_bot (κ : Cardinal.{w}) [Fact κ.IsRegular] (f : Arrow C) :
    (iterArrowIso φ T κ f ⊥).hom =
      (((SuccStruct.ofNatTrans (weightedStepNatTrans φ T)).iterationFunctorObjBotIso
          (WeightedIterIndex κ)).app f).hom ≫
        (Arrow.isoMk (f := f) (g := Arrow.mk (weightedIterRight φ T κ f ⊥))
          (weightedIterBotIso φ T κ f).symm (Iso.refl f.right)
          (by simp [weightedIterBotIso_inv_comp])).hom :=
  (iterArrowBridge_exists φ T κ f ⊥).some.iso_bot

private theorem iterArrowIso_succ (κ : Cardinal.{w}) [Fact κ.IsRegular] (f : Arrow C)
    (α : WeightedIterIndex κ) (hα : ¬ IsMax α) :
    (iterArrowIso φ T κ f (Order.succ α)).hom =
      (((SuccStruct.ofNatTrans (weightedStepNatTrans φ T)).iterationFunctorObjSuccIso
          α hα).app f).hom ≫
        (weightedStepArrowFunctor φ T).map (iterArrowIso φ T κ f α).hom ≫
        (Arrow.isoMk (f := Arrow.mk (weightedStepRight φ T (Arrow.mk (weightedIterRight φ T κ f α))))
          (g := Arrow.mk (weightedIterRight φ T κ f (Order.succ α)))
          (weightedIterSuccIso φ T κ f α hα).symm (Iso.refl f.right)
          (by simp [weightedIterSuccIso_inv_comp])).hom := by
  rw [iterArrowIso, (iterArrowBridge_exists φ T κ f (Order.succ α)).some.iso_succ α hα le_rfl]
  congr 3
  exact iterArrowBridge_unique φ T
    (iterArrowBridge_exists φ T κ f (Order.succ α)).some
    (iterArrowBridge_exists φ T κ f α).some α (Order.le_succ α) le_rfl

private theorem iterArrowIso_compat (κ : Cardinal.{w}) [Fact κ.IsRegular] (f : Arrow C)
    {α₁ α₂ : WeightedIterIndex κ} (h : α₁ ≤ α₂) :
    (((weightedIterArrowFunctor φ T κ).map (homOfLE h)).app f) ≫ (iterArrowIso φ T κ f α₂).hom =
      (iterArrowIso φ T κ f α₁).hom ≫
        Arrow.homMk (f := Arrow.mk (weightedIterRight φ T κ f α₁))
          (g := Arrow.mk (weightedIterRight φ T κ f α₂))
          (weightedIterMap φ T κ f h) (𝟙 f.right) (by simp) := by
  have heq := iterArrowBridge_unique φ T
    (iterArrowBridge_exists φ T κ f α₁).some
    (iterArrowBridge_exists φ T κ f α₂).some α₁ le_rfl h
  rw [iterArrowIso, iterArrowIso, heq]
  exact (iterArrowBridge_exists φ T κ f α₂).some.compat h le_rfl

/-- Canonical isomorphism at the final colimit between
`(weightedFactorArrowFunctor φ T κ).obj f` and `Arrow.mk (weightedFactorRight φ T κ f)`. -/
private def weightedFactorArrowObjIso (κ : Cardinal.{w}) [Fact κ.IsRegular] (f : Arrow C) :
    (weightedFactorArrowFunctor φ T κ).obj f ≅ Arrow.mk (weightedFactorRight φ T κ f) := by
  let D₁ : WeightedIterIndex κ ⥤ Arrow C :=
    weightedIterArrowFunctor φ T κ ⋙ (evaluation (Arrow C) (Arrow C)).obj f
  let D₂ : WeightedIterIndex κ ⥤ Arrow C :=
    weightedIterDiagram φ T κ f ⋙ overToArrow f.right
  let eD : D₁ ≅ D₂ :=
    NatIso.ofComponents (fun α ↦ iterArrowIso φ T κ f α) (fun {α₁ α₂} u ↦
      iterArrowIso_compat φ T κ f (leOfHom u))
  let hc₁ : IsColimit (((evaluation (Arrow C) (Arrow C)).obj f).mapCocone
      (colimit.cocone (weightedIterArrowFunctor φ T κ))) :=
    isColimitOfPreserves ((evaluation (Arrow C) (Arrow C)).obj f)
      (colimit.isColimit (weightedIterArrowFunctor φ T κ))
  let hc₂ : IsColimit ((overToArrow f.right).mapCocone
      (colimit.cocone (weightedIterDiagram φ T κ f))) :=
    isColimitMapCoconeOverToArrow (⊥ : WeightedIterIndex κ) (fun _ ↦ bot_le)
      (colimit.isColimit (weightedIterDiagram φ T κ f))
  exact IsColimit.coconePointUniqueUpToIso
    ((IsColimit.precomposeInvEquiv eD _).symm hc₁) hc₂

private theorem weightedFactorArrowObjIso_incl (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (f : Arrow C) (α : WeightedIterIndex κ) :
    ((colimit.ι (weightedIterArrowFunctor φ T κ) α).app f) ≫
        (weightedFactorArrowObjIso φ T κ f).hom =
      (iterArrowIso φ T κ f α).hom ≫
        Arrow.homMk (f := Arrow.mk (weightedIterRight φ T κ f α))
          (g := Arrow.mk (weightedFactorRight φ T κ f))
          (weightedIterIncl φ T κ f α) (𝟙 f.right) (by simp) := by
  let D₁ : WeightedIterIndex κ ⥤ Arrow C :=
    weightedIterArrowFunctor φ T κ ⋙ (evaluation (Arrow C) (Arrow C)).obj f
  let D₂ : WeightedIterIndex κ ⥤ Arrow C :=
    weightedIterDiagram φ T κ f ⋙ overToArrow f.right
  let eD : D₁ ≅ D₂ :=
    NatIso.ofComponents (fun γ ↦ iterArrowIso φ T κ f γ) (fun {γ₁ γ₂} u ↦
      iterArrowIso_compat φ T κ f (leOfHom u))
  let hc₁ : IsColimit (((evaluation (Arrow C) (Arrow C)).obj f).mapCocone
      (colimit.cocone (weightedIterArrowFunctor φ T κ))) :=
    isColimitOfPreserves ((evaluation (Arrow C) (Arrow C)).obj f)
      (colimit.isColimit (weightedIterArrowFunctor φ T κ))
  let hc₂ : IsColimit ((overToArrow f.right).mapCocone
      (colimit.cocone (weightedIterDiagram φ T κ f))) :=
    isColimitMapCoconeOverToArrow (⊥ : WeightedIterIndex κ) (fun _ ↦ bot_le)
      (colimit.isColimit (weightedIterDiagram φ T κ f))
  dsimp only [weightedFactorArrowObjIso]
  have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeInvEquiv eD _).symm hc₁) hc₂ α
  have hfac' := congrArg ((iterArrowIso φ T κ f α).hom ≫ ·) hfac
  dsimp only [Cocone.precompose, NatTrans.comp_app, Functor.mapCocone_ι_app, evaluation_obj_map,
    colimit.cocone_ι, overToArrow, eD, NatIso.ofComponents_inv_app] at hfac'
  rw [← Category.assoc (iterArrowIso φ T κ f α).hom, Iso.hom_inv_id_assoc] at hfac'
  exact hfac'

/-- Right-leg naturality of `iterArrowIso`: the `.right` component of the
transfinite arrow iteration is canonically `m.right` at every ordinal stage `α`. -/
private theorem iterArrowIso_right_natural (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {f g : Arrow C} (m : f ⟶ g) (α : WeightedIterIndex κ) :
    (iterArrowIso φ T κ f α).inv.right ≫
        (((weightedIterArrowFunctor φ T κ).obj α).map m).right ≫
        (iterArrowIso φ T κ g α).hom.right = m.right := by
  let Φ := SuccStruct.ofNatTrans (weightedStepNatTrans φ T)
  induction α using SuccOrder.limitRecOn with
  | isMin β hβ =>
    have hb : β = ⊥ := le_antisymm (hβ bot_le) bot_le
    subst hb
    have hnat : (((weightedIterArrowFunctor φ T κ).obj ⊥).map m).right ≫
          ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).hom.app g).right =
        ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).hom.app f).right ≫ m.right :=
      congrArg Arrow.Hom.right ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).hom.naturality m)
    have hbot_f : (iterArrowIso φ T κ f ⊥).hom.right =
        ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).hom.app f).right := by
      have h := congrArg Arrow.Hom.right (iterArrowIso_bot φ T κ f)
      simp only [Arrow.comp_right, Arrow.isoMk_hom_right, Iso.refl_hom, Iso.app_hom] at h
      erw [Category.comp_id] at h
      exact h
    have hbot_g : (iterArrowIso φ T κ g ⊥).hom.right =
        ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).hom.app g).right := by
      have h := congrArg Arrow.Hom.right (iterArrowIso_bot φ T κ g)
      simp only [Arrow.comp_right, Arrow.isoMk_hom_right, Iso.refl_hom, Iso.app_hom] at h
      erw [Category.comp_id] at h
      exact h
    have hinv_f : (iterArrowIso φ T κ f ⊥).inv.right ≫
        ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).hom.app f).right = 𝟙 f.right := by
      rw [← hbot_f]
      exact congrArg Arrow.Hom.right (iterArrowIso φ T κ f ⊥).inv_hom_id
    rw [hbot_g, ← Category.assoc, Category.assoc (iterArrowIso φ T κ f ⊥).inv.right,
      hnat, ← Category.assoc, hinv_f]
    erw [Category.id_comp]
  | succ β hβ ihβ =>
    have hnat : (((weightedIterArrowFunctor φ T κ).obj (Order.succ β)).map m).right ≫
          ((Φ.iterationFunctorObjSuccIso β hβ).hom.app g).right =
        ((Φ.iterationFunctorObjSuccIso β hβ).hom.app f).right ≫
          (((weightedIterArrowFunctor φ T κ).obj β).map m).right :=
      congrArg Arrow.Hom.right ((Φ.iterationFunctorObjSuccIso β hβ).hom.naturality m)
    have hs_f : (iterArrowIso φ T κ f (Order.succ β)).hom.right =
        ((Φ.iterationFunctorObjSuccIso β hβ).hom.app f).right ≫
          (iterArrowIso φ T κ f β).hom.right := by
      have h := congrArg Arrow.Hom.right (iterArrowIso_succ φ T κ f β hβ)
      simp only [Arrow.comp_right, Arrow.isoMk_hom_right, Iso.refl_hom, Iso.app_hom,
        weightedStepArrowFunctor, Arrow.homMk_right] at h
      erw [Category.comp_id] at h
      exact h
    have hs_g : (iterArrowIso φ T κ g (Order.succ β)).hom.right =
        ((Φ.iterationFunctorObjSuccIso β hβ).hom.app g).right ≫
          (iterArrowIso φ T κ g β).hom.right := by
      have h := congrArg Arrow.Hom.right (iterArrowIso_succ φ T κ g β hβ)
      simp only [Arrow.comp_right, Arrow.isoMk_hom_right, Iso.refl_hom, Iso.app_hom,
        weightedStepArrowFunctor, Arrow.homMk_right] at h
      erw [Category.comp_id] at h
      exact h
    have hinv_f : (iterArrowIso φ T κ f (Order.succ β)).inv.right ≫
        ((Φ.iterationFunctorObjSuccIso β hβ).hom.app f).right =
        (iterArrowIso φ T κ f β).inv.right := by
      have h1 : (iterArrowIso φ T κ f (Order.succ β)).inv.right ≫
          ((Φ.iterationFunctorObjSuccIso β hβ).hom.app f).right ≫
          (iterArrowIso φ T κ f β).hom.right = 𝟙 f.right := by
        rw [← hs_f]
        exact congrArg Arrow.Hom.right (iterArrowIso φ T κ f (Order.succ β)).inv_hom_id
      have h2 := congrArg (· ≫ (iterArrowIso φ T κ f β).inv.right) h1
      have hhi : (iterArrowIso φ T κ f β).hom.right ≫ (iterArrowIso φ T κ f β).inv.right =
          𝟙 (((weightedIterArrowFunctor φ T κ).obj β).obj f).right :=
        congrArg Arrow.Hom.right (iterArrowIso φ T κ f β).hom_inv_id
      rw [Category.assoc, Category.assoc, hhi] at h2
      erw [Category.comp_id, Category.id_comp] at h2
      exact h2
    rw [hs_g, ← Category.assoc, ← Category.assoc, Category.assoc (iterArrowIso φ T κ f (Order.succ β)).inv.right,
      hnat, ← Category.assoc, hinv_f, Category.assoc]
    exact ihβ
  | isSuccLimit β hβ ihβ =>
    have hbotLt : (⊥ : WeightedIterIndex κ) < β :=
      lt_of_le_of_ne bot_le (fun h ↦ hβ.1 (by rw [← h]; exact isMin_bot))
    have hcf : (((weightedIterArrowFunctor φ T κ).map (homOfLE hbotLt.le)).app f).right ≫
        (iterArrowIso φ T κ f β).hom.right = (iterArrowIso φ T κ f ⊥).hom.right := by
      have h := congrArg Arrow.Hom.right (iterArrowIso_compat φ T κ f hbotLt.le)
      simp only [Arrow.comp_right, Arrow.homMk_right] at h
      erw [Category.comp_id] at h
      exact h
    have hcg : (((weightedIterArrowFunctor φ T κ).map (homOfLE hbotLt.le)).app g).right ≫
        (iterArrowIso φ T κ g β).hom.right = (iterArrowIso φ T κ g ⊥).hom.right := by
      have h := congrArg Arrow.Hom.right (iterArrowIso_compat φ T κ g hbotLt.le)
      simp only [Arrow.comp_right, Arrow.homMk_right] at h
      erw [Category.comp_id] at h
      exact h
    have hnat : (((weightedIterArrowFunctor φ T κ).map (homOfLE hbotLt.le)).app f).right ≫
        (((weightedIterArrowFunctor φ T κ).obj β).map m).right =
        (((weightedIterArrowFunctor φ T κ).obj ⊥).map m).right ≫
        (((weightedIterArrowFunctor φ T κ).map (homOfLE hbotLt.le)).app g).right :=
      (congrArg Arrow.Hom.right
        (((weightedIterArrowFunctor φ T κ).map (homOfLE hbotLt.le)).naturality m)).symm
    have hinv_f : (iterArrowIso φ T κ f ⊥).inv.right ≫
        (((weightedIterArrowFunctor φ T κ).map (homOfLE hbotLt.le)).app f).right =
        (iterArrowIso φ T κ f β).inv.right := by
      have h1 := congrArg ((iterArrowIso φ T κ f ⊥).inv.right ≫ ·) hcf
      have hih : (iterArrowIso φ T κ f ⊥).inv.right ≫ (iterArrowIso φ T κ f ⊥).hom.right = 𝟙 f.right :=
        congrArg Arrow.Hom.right (iterArrowIso φ T κ f ⊥).inv_hom_id
      rw [hih] at h1
      have h2 := congrArg (· ≫ (iterArrowIso φ T κ f β).inv.right) h1
      have hhi : (iterArrowIso φ T κ f β).hom.right ≫ (iterArrowIso φ T κ f β).inv.right =
          𝟙 (((weightedIterArrowFunctor φ T κ).obj β).obj f).right :=
        congrArg Arrow.Hom.right (iterArrowIso φ T κ f β).hom_inv_id
      rw [Category.assoc, Category.assoc, hhi] at h2
      erw [Category.comp_id, Category.id_comp] at h2
      exact h2
    rw [← hinv_f, Category.assoc, ← Category.assoc ((((weightedIterArrowFunctor φ T κ).map _).app f).right),
      hnat, Category.assoc, hcg]
    exact ihβ ⊥ hbotLt

/-- At every ordinal stage `α`, the ordinary arrow-iteration map agrees via
`eHomEquiv` with `stageEnrichedMapAt`. -/
private theorem eHomEquiv_iterArrowMap (S : EnrichedCotensors V C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] {f g : Arrow C} (m : f ⟶ g)
    (α : WeightedIterIndex κ) :
    eHomEquiv V ((iterArrowIso φ T κ f α).inv.left ≫
        (((weightedIterArrowFunctor φ T κ).obj α).map m).left ≫
        (iterArrowIso φ T κ g α).hom.left) =
      enrichedSquareLift V (eHomEquiv V m.left) (eHomEquiv V m.right) (by
        rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, m.w]) ≫
      stageEnrichedMapAt φ T S κ f g α := by
  let Φ := SuccStruct.ofNatTrans (weightedStepNatTrans φ T)
  let sqM : 𝟙_ V ⟶ enrichedSquareHom V f.hom g.hom :=
    enrichedSquareLift V (eHomEquiv V m.left) (eHomEquiv V m.right) (by
      rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, m.w])
  induction α using SuccOrder.limitRecOn with
  | isMin α hα =>
    have hbot : α = ⊥ := le_antisymm (hα bot_le) bot_le
    subst hbot
    have hmap : (iterArrowIso φ T κ f ⊥).inv.left ≫
          (((weightedIterArrowFunctor φ T κ).obj ⊥).map m).left ≫
          (iterArrowIso φ T κ g ⊥).hom.left =
        (weightedIterBotIso φ T κ f).hom ≫ m.left ≫ (weightedIterBotIso φ T κ g).inv := by
      have hfg : (iterArrowIso φ T κ f ⊥).hom ≫
            Arrow.homMk (f := Arrow.mk (weightedIterRight φ T κ f ⊥))
              (g := Arrow.mk (weightedIterRight φ T κ g ⊥))
              ((weightedIterBotIso φ T κ f).hom ≫ m.left ≫
                (weightedIterBotIso φ T κ g).inv) m.right (by
              dsimp only [Arrow.mk_hom]
              rw [Category.assoc, Category.assoc, weightedIterBotIso_inv_comp,
                m.w, ← Category.assoc, weightedIterBotIso_hom_comp]) =
          (((weightedIterArrowFunctor φ T κ).obj ⊥).map m) ≫ (iterArrowIso φ T κ g ⊥).hom := by
        rw [iterArrowIso_bot, iterArrowIso_bot, Category.assoc]
        have hnat := (Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).hom.naturality m
        have hnat' : (((weightedIterArrowFunctor φ T κ).obj ⊥).map m) ≫
              ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).app g).hom =
            ((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).app f).hom ≫ m := hnat
        rw [← Category.assoc (((weightedIterArrowFunctor φ T κ).obj ⊥).map m), hnat',
          Category.assoc (((Φ.iterationFunctorObjBotIso (WeightedIterIndex κ)).app f).hom)]
        congr 1
        ext
        · simp
        · simp only [Arrow.comp_right, Arrow.isoMk_hom_right, Iso.refl_hom, Arrow.homMk_right]
          erw [Category.id_comp, Category.comp_id]
      have hfgL := congrArg Arrow.Hom.left hfg
      have hcancel := congrArg ((iterArrowIso φ T κ f ⊥).inv.left ≫ ·) hfgL
      simpa only [← Category.assoc, ← Arrow.comp_left, Iso.inv_hom_id, Arrow.id_left,
        Category.id_comp, Arrow.homMk_left] using hcancel.symm
    rw [hmap, stageEnrichedMapAt_bot, enrichedSquareLift_fst_assoc,
      eHomEquiv_comp_eHomWhiskerRight, eHomEquiv_comp_eHomWhiskerLeft, Category.assoc,
      eHom_whisker_exchange]
    rfl
  | succ α hα ih =>
    let mapα : Arrow.mk (weightedIterRight φ T κ f α) ⟶
        Arrow.mk (weightedIterRight φ T κ g α) :=
      (iterArrowIso φ T κ f α).inv ≫
        (((weightedIterArrowFunctor φ T κ).obj α).map m) ≫
        (iterArrowIso φ T κ g α).hom
    have hmapα_right : mapα.right = m.right := iterArrowIso_right_natural φ T κ m α
    have hsuccRel : (weightedIterSuccIso φ T κ f α hα).inv ≫
          ((iterArrowIso φ T κ f (Order.succ α)).inv.left ≫
            (((weightedIterArrowFunctor φ T κ).obj (Order.succ α)).map m).left ≫
            (iterArrowIso φ T κ g (Order.succ α)).hom.left) ≫
          (weightedIterSuccIso φ T κ g α hα).hom =
        weightedStepOrdinaryMap φ T mapα := by
      have hnat := (Φ.iterationFunctorObjSuccIso α hα).hom.naturality m
      have hfg : (iterArrowIso φ T κ f (Order.succ α)).hom ≫
            Arrow.homMk (f := Arrow.mk (weightedIterRight φ T κ f (Order.succ α)))
              (g := Arrow.mk (weightedIterRight φ T κ g (Order.succ α)))
              ((weightedIterSuccIso φ T κ f α hα).hom ≫
                weightedStepOrdinaryMap φ T mapα ≫
                (weightedIterSuccIso φ T κ g α hα).inv) m.right (by
              dsimp only [Arrow.mk_hom]
              rw [Category.assoc, Category.assoc, weightedIterSuccIso_inv_comp,
                weightedStepRight_naturality, hmapα_right, ← Category.assoc,
                weightedIterSuccIso_hom_comp]) =
          (((weightedIterArrowFunctor φ T κ).obj (Order.succ α)).map m) ≫
            (iterArrowIso φ T κ g (Order.succ α)).hom := by
        have hnat' : (((weightedIterArrowFunctor φ T κ).obj (Order.succ α)).map m) ≫
              ((Φ.iterationFunctorObjSuccIso α hα).app g).hom =
            ((Φ.iterationFunctorObjSuccIso α hα).app f).hom ≫
              (Φ.succ ((Φ.iterationFunctor (WeightedIterIndex κ)).obj α)).map m := hnat
        rw [iterArrowIso_succ φ T κ f α hα, iterArrowIso_succ φ T κ g α hα, Category.assoc, Category.assoc,
          ← Category.assoc (((weightedIterArrowFunctor φ T κ).obj (Order.succ α)).map m),
          hnat', Category.assoc (((Φ.iterationFunctorObjSuccIso α hα).app f).hom)]
        congr 1
        have hstepMap : (weightedStepArrowFunctor φ T).map
              ((((weightedIterArrowFunctor φ T κ).obj α).map m) ≫ (iterArrowIso φ T κ g α).hom) =
            (weightedStepArrowFunctor φ T).map (iterArrowIso φ T κ f α).hom ≫
              (weightedStepArrowFunctor φ T).map mapα := by
          rw [← Functor.map_comp]
          congr 1
          simp [mapα]
        change (weightedStepArrowFunctor φ T).map (iterArrowIso φ T κ f α).hom ≫ _ =
          (weightedStepArrowFunctor φ T).map (((weightedIterArrowFunctor φ T κ).obj α).map m) ≫
            (weightedStepArrowFunctor φ T).map (iterArrowIso φ T κ g α).hom ≫ _
        rw [← Category.assoc ((weightedStepArrowFunctor φ T).map (((weightedIterArrowFunctor φ T κ).obj α).map m)),
          ← Functor.map_comp, hstepMap,
          Category.assoc ((weightedStepArrowFunctor φ T).map (iterArrowIso φ T κ f α).hom)]
        congr 1
        ext <;> simp [weightedStepArrowFunctor, hmapα_right]
      have hfgL := congrArg Arrow.Hom.left hfg
      have h1 := congrArg ((iterArrowIso φ T κ f (Order.succ α)).inv.left ≫ ·) hfgL
      simp only [← Category.assoc, ← Arrow.comp_left, Iso.inv_hom_id,
        Category.id_comp, Arrow.homMk_left] at h1
      have h2 := congrArg (fun x ↦ (weightedIterSuccIso φ T κ f α hα).inv ≫ x ≫
        (weightedIterSuccIso φ T κ g α hα).hom) h1.symm
      simpa only [Arrow.comp_left, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Iso.inv_hom_id_assoc] using h2
    have heqStep := congrArg (eHomEquiv V) hsuccRel
    rw [eHomEquiv_weightedStepOrdinaryMap φ T S mapα, eHomEquiv_comp_eHomWhiskerRight,
      eHomEquiv_comp_eHomWhiskerLeft, Category.assoc] at heqStep
    have hsqM : enrichedSquareLift V (eHomEquiv V mapα.left) (eHomEquiv V mapα.right) (by
          rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight]
          exact congrArg (eHomEquiv V) mapα.w) =
        sqM ≫ enrichedSquareLift V (stageEnrichedMapAt φ T S κ f g α)
          (enrichedSquareSnd V f.hom g.hom) (stageEnrichedMapAt_right φ T S κ f g α) := by
      apply enrichedSquareHom_ext V
      · simp only [enrichedSquareLift_fst, Category.assoc]
        exact ih
      · rw [enrichedSquareLift_snd, hmapα_right, Category.assoc, enrichedSquareLift_snd]
        dsimp only [sqM]
        rw [enrichedSquareLift_snd]
        rfl
    rw [hsqM, Category.assoc, ← stageEnrichedMapAt_succ φ T S κ f g α hα, ← Category.assoc] at heqStep
    rw [Category.assoc, eHom_whisker_exchange, ← Category.assoc] at heqStep
    have hL : IsIso (eHomWhiskerLeft V
        (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
        (weightedIterSuccIso φ T κ g α hα).hom) :=
      ⟨⟨eHomWhiskerLeft V _ (weightedIterSuccIso φ T κ g α hα).inv,
        by rw [← eHomWhiskerLeft_comp, Iso.hom_inv_id, eHomWhiskerLeft_id],
        by rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id]⟩⟩
    have hR : IsIso (eHomWhiskerRight V
        (weightedIterSuccIso φ T κ f α hα).inv
        (weightedIterObj φ T κ g (Order.succ α))) :=
      ⟨⟨eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).hom _,
        by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id],
        by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id]⟩⟩
    dsimp only [sqM, Arrow.mk_left] at heqStep
    have heqStep' : eHomEquiv V ((iterArrowIso φ T κ f (Order.succ α)).inv.left ≫
          (((weightedIterArrowFunctor φ T κ).obj (Order.succ α)).map m).left ≫
          (iterArrowIso φ T κ g (Order.succ α)).hom.left) ≫
        (eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).inv (weightedIterObj φ T κ g (Order.succ α)) ≫
        eHomWhiskerLeft V (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
          (weightedIterSuccIso φ T κ g α hα).hom) =
      (sqM ≫ stageEnrichedMapAt φ T S κ f g (Order.succ α)) ≫
        (eHomWhiskerRight V (weightedIterSuccIso φ T κ f α hα).inv (weightedIterObj φ T κ g (Order.succ α)) ≫
        eHomWhiskerLeft V (weightedStepObj φ T (Arrow.mk (weightedIterRight φ T κ f α)))
          (weightedIterSuccIso φ T κ g α hα).hom) := by
      simp only [sqM, Category.assoc] at heqStep ⊢
      exact heqStep
    exact (cancel_mono _).1 heqStep'
  | isSuccLimit α hα ih =>
    let : ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ g α)).IsRightAdjoint :=
      (S.cotensorParameterAdjunction (weightedIterObj φ T κ g α)).isRightAdjoint
    have hcol : IsColimit ((Over.forget f.right).mapCocone
        ((Set.principalSegIio α).cocone (weightedIterDiagram φ T κ f))) :=
      isColimitOfPreserves (Over.forget f.right)
        ((weightedIterDiagram φ T κ f).isColimitOfIsWellOrderContinuous α hα)
    have hlim := isLimitOfPreserves
      ((eHomFunctor V C).flip.obj (weightedIterObj φ T κ g α)) hcol.op
    apply hlim.hom_ext
    rintro ⟨⟨γ, hγ⟩⟩
    change eHomEquiv V ((iterArrowIso φ T κ f α).inv.left ≫
          (((weightedIterArrowFunctor φ T κ).obj α).map m).left ≫
          (iterArrowIso φ T κ g α).hom.left) ≫
        eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _ =
      (sqM ≫ stageEnrichedMapAt φ T S κ f g α) ≫
        eHomWhiskerRight V (weightedIterMap φ T κ f hγ.le) _
    rw [Category.assoc, ← stageEnrichedMapAt_transition φ T S κ f g hγ.le, ← Category.assoc sqM]
    dsimp only [sqM]
    rw [← ih γ hγ, ← eHomEquiv_comp_eHomWhiskerRight]
    erw [← eHomEquiv_comp_eHomWhiskerLeft]
    congr 1
    have hcf := congrArg Arrow.Hom.left (iterArrowIso_compat φ T κ f hγ.le)
    have hcg := congrArg Arrow.Hom.left (iterArrowIso_compat φ T κ g hγ.le)
    have hnat := congrArg Arrow.Hom.left
      (((weightedIterArrowFunctor φ T κ).map (homOfLE hγ.le)).naturality m)
    have hcf' : weightedIterMap φ T κ f hγ.le ≫ (iterArrowIso φ T κ f α).inv.left =
        (iterArrowIso φ T κ f γ).inv.left ≫
          (((weightedIterArrowFunctor φ T κ).map (homOfLE hγ.le)).app f).left := by
      have h1 := congrArg ((iterArrowIso φ T κ f γ).inv.left ≫ ·) hcf
      simp only [Arrow.homMk_left, ← Category.assoc, ← Arrow.comp_left,
        Iso.inv_hom_id, Category.id_comp] at h1
      have h2 := congrArg (· ≫ (iterArrowIso φ T κ f α).inv.left) h1
      simpa only [Category.assoc, ← Arrow.comp_left, Iso.hom_inv_id, Arrow.id_left,
        Category.comp_id] using h2.symm
    rw [← Category.assoc, hcf', Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Arrow.comp_left, ← hnat, Arrow.comp_left, Category.assoc]
    simpa only [Arrow.comp_left, Arrow.homMk_left, Category.assoc] using
      congrArg ((((weightedIterArrowFunctor φ T κ).obj γ).map m).left ≫ ·) hcg

/-- Natural isomorphism identifying `weightedFactorArrowFunctor φ T κ ⋙ Arrow.leftFunc`
with the middle-object component of `weightedEnrichedFactorizationFunctor φ T S κ`. -/
private def weightedFactorArrowLeftIso (S : EnrichedCotensors V C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    weightedFactorArrowFunctor φ T κ ⋙ Arrow.leftFunc ≅
      fin2EquivArrow.inverse ⋙
        underlyingOrdinaryFunctor (V := V) (weightedEnrichedFactorizationFunctor φ T S κ) ⋙
        (evaluation (Fin 3) C).obj 1 :=
  NatIso.ofComponents (fun f ↦
    { hom := (weightedFactorArrowObjIso φ T κ f).hom.left
      inv := (weightedFactorArrowObjIso φ T κ f).inv.left
      hom_inv_id := by
        dsimp only [Functor.comp_obj, Arrow.leftFunc_obj]
        have := congrArg Arrow.Hom.left (weightedFactorArrowObjIso φ T κ f).hom_inv_id
        simpa only [Arrow.comp_left, Arrow.id_left] using this
      inv_hom_id := by
        have := congrArg Arrow.Hom.left (weightedFactorArrowObjIso φ T κ f).inv_hom_id
        exact this }) (fun {f g} m ↦ by
    dsimp only [Functor.comp_obj, Functor.comp_map, Arrow.leftFunc_obj, Arrow.leftFunc_map,
      evaluation_obj_obj, evaluation_obj_map]
    let isoF : ((weightedFactorArrowFunctor φ T κ).obj f).left ≅ weightedFactorObj φ T κ f :=
      { hom := (weightedFactorArrowObjIso φ T κ f).hom.left
        inv := (weightedFactorArrowObjIso φ T κ f).inv.left
        hom_inv_id := by
          have := congrArg Arrow.Hom.left (weightedFactorArrowObjIso φ T κ f).hom_inv_id
          simpa only [Arrow.comp_left, Arrow.id_left] using this
        inv_hom_id := by
          have := congrArg Arrow.Hom.left (weightedFactorArrowObjIso φ T κ f).inv_hom_id
          exact this }
    change ((weightedFactorArrowFunctor φ T κ).map m).left ≫
        (weightedFactorArrowObjIso φ T κ g).hom.left =
      isoF.hom ≫ (((underlyingOrdinaryFunctor (V := V)
        (weightedEnrichedFactorizationFunctor φ T S κ)).map (fin2EquivArrow.inverse.map m)).app 1)
    rw [← isoF.inv_comp_eq]
    dsimp only [isoF]
    apply (eHomEquiv V).injective
    let : ∀ f g : Fin 2 ⥤ C, HasEnrichedHom V f g := hasEnrichedHom_fin2 V
    let : ∀ d₁ d₂ : Fin 3 ⥤ C, HasEnrichedHom V d₁ d₂ := hasEnrichedHom_fin3 V
    let := fin2EnrichedCategory (V := V) (C := C)
    let := fin3EnrichedCategory (V := V) (C := C)
    let m2 : arrowOfHom f.hom ⟶ arrowOfHom g.hom := fin2EquivArrow.inverse.map m
    have hrhs : eHomEquiv V (((underlyingOrdinaryFunctor (V := V)
            (weightedEnrichedFactorizationFunctor φ T S κ)).map m2).app 1) =
        enrichedSquareLift V (eHomEquiv V m.left) (eHomEquiv V m.right) (by
          rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, m.w]) ≫
        weightedFactorEnrichedMap φ T S κ f g := by
      dsimp only [underlyingOrdinaryFunctor]
      have hπ := Enriched.FunctorCategory.homEquiv_apply_π (V := V)
        ((Enriched.FunctorCategory.homEquiv V).symm
          (eHomEquiv V m2 ≫ (weightedEnrichedFactorizationFunctor φ T S κ).map
            (arrowOfHom f.hom) (arrowOfHom g.hom))) 1
      rw [Equiv.apply_symm_apply] at hπ
      change eHomEquiv V (((Enriched.FunctorCategory.homEquiv V).symm
        (eHomEquiv V m2 ≫ (weightedEnrichedFactorizationFunctor φ T S κ).map
          (arrowOfHom f.hom) (arrowOfHom g.hom))).app 1) = _
      rw [← hπ, Category.assoc]
      dsimp only [weightedEnrichedFactorizationFunctor]
      rw [end_.lift_π, ← Category.assoc]
      have hsq : eHomEquiv V m2 ≫ (enrichedSquareHomIsoFunctorHom V (arrowOfHom f.hom) (arrowOfHom g.hom)).inv =
          enrichedSquareLift V (eHomEquiv V m.left) (eHomEquiv V m.right) (by
            rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight]
            exact congrArg (eHomEquiv V) m.w) := by
        apply enrichedSquareHom_ext V
        · rw [Category.assoc, enrichedSquareHomIsoFunctorHom_inv_fst, enrichedSquareLift_fst]
          exact Enriched.FunctorCategory.homEquiv_apply_π (V := V) m2 0
        · rw [Category.assoc, enrichedSquareHomIsoFunctorHom_inv_snd, enrichedSquareLift_snd]
          exact Enriched.FunctorCategory.homEquiv_apply_π (V := V) m2 1
      rw [hsq]
      rfl
    erw [hrhs]
    let : ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ g)).IsRightAdjoint :=
      (S.cotensorParameterAdjunction (weightedFactorObj φ T κ g)).isRightAdjoint
    have hcol : IsColimit ((Over.forget f.right).mapCocone
        (colimit.cocone (weightedIterDiagram φ T κ f))) :=
      isColimitOfPreserves (Over.forget f.right) (colimit.isColimit _)
    have hlim := isLimitOfPreserves
      ((eHomFunctor V C).flip.obj (weightedFactorObj φ T κ g)) hcol.op
    apply hlim.hom_ext
    rintro ⟨α⟩
    change eHomEquiv V ((weightedFactorArrowObjIso φ T κ f).inv.left ≫
          ((weightedFactorArrowFunctor φ T κ).map m).left ≫
          (weightedFactorArrowObjIso φ T κ g).hom.left) ≫
        eHomWhiskerRight V (weightedIterIncl φ T κ f α) _ =
      (_ ≫ weightedFactorEnrichedMap φ T S κ f g) ≫
        eHomWhiskerRight V (weightedIterIncl φ T κ f α) _
    rw [Category.assoc, weightedFactorEnrichedMap_incl φ T S κ f g α,
      ← Category.assoc (enrichedSquareLift _ _ _ _),
      ← eHomEquiv_iterArrowMap φ T S κ m α,
      ← eHomEquiv_comp_eHomWhiskerRight]
    erw [← eHomEquiv_comp_eHomWhiskerLeft]
    congr 1
    have hcf := congrArg Arrow.Hom.left (weightedFactorArrowObjIso_incl φ T κ f α)
    have hcg := congrArg Arrow.Hom.left (weightedFactorArrowObjIso_incl φ T κ g α)
    have hnat := congrArg Arrow.Hom.left
      ((colimit.ι (weightedIterArrowFunctor φ T κ) α).naturality m)
    have hcf' : weightedIterIncl φ T κ f α ≫ (weightedFactorArrowObjIso φ T κ f).inv.left =
        (iterArrowIso φ T κ f α).inv.left ≫
          ((colimit.ι (weightedIterArrowFunctor φ T κ) α).app f).left := by
      have h1 := congrArg ((iterArrowIso φ T κ f α).inv.left ≫ ·) hcf
      simp only [Arrow.homMk_left, ← Category.assoc, ← Arrow.comp_left,
        Iso.inv_hom_id, Category.id_comp] at h1
      have h2 := congrArg (· ≫ (weightedFactorArrowObjIso φ T κ f).inv.left) h1
      simpa only [Category.assoc, ← Arrow.comp_left, Iso.hom_inv_id, Arrow.id_left,
        Category.comp_id] using h2.symm
    rw [← Category.assoc, hcf', Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, ← Arrow.comp_left]
    change ((colimit.ι (weightedIterArrowFunctor φ T κ) α).app f ≫
        (colimit (weightedIterArrowFunctor φ T κ)).map m).left ≫
        (weightedFactorArrowObjIso φ T κ g).hom.left = _
    rw [← hnat, Arrow.comp_left, Category.assoc]
    simpa only [Arrow.comp_left, Arrow.homMk_left, Category.assoc] using
      congrArg ((((weightedIterArrowFunctor φ T κ).obj α).map m).left ≫ ·) hcg)

/-- Weighted compactness theorem for HTT Proposition A.1.2.5(2) / Remark A.1.2.6
(adapted from `@Yonoha`, `#3427#issuecomment-8026579602`): if `V` has a strong
generator `G` of `κ`-presentable objects and every tensored generator endpoint
`A_i ⊙ g` and `B_i ⊙ g` (`g ∈ G`, `i : ι`) is `κ`-presentable in `C`, then the
underlying ordinary functor `(Fin 2 ⥤ C) ⥤ (Fin 3 ⥤ C)` of
`weightedEnrichedFactorizationFunctor φ T S κ` preserves `κ`-filtered colimits
(`Functor.IsCardinalAccessible κ`). -/
theorem isCardinalAccessible_weightedEnrichedFactorization
    [HasColimitsOfSize.{w, w} V] [LocallySmall.{w} V] [LocallySmall.{w} C]
    (S : EnrichedCotensors V C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (G : ObjectProperty V) (hG : G.IsStrongGenerator)
    (hGκ : G ≤ isCardinalPresentable V κ)
    (hTA : ∀ (i : ι) (g : V), G g → IsCardinalPresentable (T.tensor (A i) g) κ)
    (hTB : ∀ (i : ι) (g : V), G g → IsCardinalPresentable (T.tensor (B i) g) κ) :
    (underlyingOrdinaryFunctor (V := V)
      (weightedEnrichedFactorizationFunctor φ T S κ)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have hSq (i : ι) : PreservesColimitsOfShape J (weightedSquareFunctor (V := V) (φ i)) := by
      have : (weightedSquareFunctor (V := V) (φ i)).IsCardinalAccessible κ :=
        isCardinalAccessible_weightedSquareFunctor T (φ i) κ G hG hGκ (hTA i) (hTB i)
      exact Functor.preservesColimitsOfShape_of_isCardinalAccessible
        (weightedSquareFunctor (V := V) (φ i)) κ J
    have hFact : PreservesColimitsOfShape J (weightedFactorArrowFunctor φ T κ) :=
      preservesColimitsOfShape_weightedFactorArrowFunctor φ T κ hSq
    apply preservesColimitsOfShape_of_evaluation
    intro j
    fin_cases j
    · have hiso : underlyingOrdinaryFunctor (V := V) (weightedEnrichedFactorizationFunctor φ T S κ) ⋙
          (evaluation (Fin 3) C).obj 0 ≅ (evaluation (Fin 2) C).obj 0 :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {f g} m ↦ by
          dsimp only [Functor.comp_obj, Functor.comp_map, evaluation_obj_obj, evaluation_obj_map,
            underlyingOrdinaryFunctor]
          erw [Category.comp_id, Category.id_comp]
          apply (eHomEquiv V).injective
          let : ∀ f g : Fin 2 ⥤ C, HasEnrichedHom V f g := hasEnrichedHom_fin2 V
          let : ∀ d₁ d₂ : Fin 3 ⥤ C, HasEnrichedHom V d₁ d₂ := hasEnrichedHom_fin3 V
          let := fin2EnrichedCategory (V := V) (C := C)
          let := fin3EnrichedCategory (V := V) (C := C)
          have hπ := Enriched.FunctorCategory.homEquiv_apply_π (V := V)
            ((Enriched.FunctorCategory.homEquiv V).symm
              (eHomEquiv V m ≫ (weightedEnrichedFactorizationFunctor φ T S κ).map f g)) 0
          rw [Equiv.apply_symm_apply] at hπ
          change eHomEquiv V (((Enriched.FunctorCategory.homEquiv V).symm
            (eHomEquiv V m ≫ (weightedEnrichedFactorizationFunctor φ T S κ).map f g)).app 0) = _
          rw [← hπ, Category.assoc]
          dsimp only [weightedEnrichedFactorizationFunctor]
          rw [end_.lift_π]
          exact Enriched.FunctorCategory.homEquiv_apply_π (V := V) m 0)
      exact preservesColimitsOfShape_of_natIso hiso.symm
    · have hMidArrow : PreservesColimitsOfShape J
          (fin2EquivArrow.inverse ⋙
            underlyingOrdinaryFunctor (V := V) (weightedEnrichedFactorizationFunctor φ T S κ) ⋙
            (evaluation (Fin 3) C).obj 1) :=
        preservesColimitsOfShape_of_natIso (weightedFactorArrowLeftIso φ T S κ)
      have hiso : fin2EquivArrow.functor ⋙
            (fin2EquivArrow.inverse ⋙
              underlyingOrdinaryFunctor (V := V) (weightedEnrichedFactorizationFunctor φ T S κ) ⋙
              (evaluation (Fin 3) C).obj 1) ≅
          underlyingOrdinaryFunctor (V := V) (weightedEnrichedFactorizationFunctor φ T S κ) ⋙
            (evaluation (Fin 3) C).obj 1 :=
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight fin2EquivArrow.unitIso.symm _ ≪≫ Functor.leftUnitor _
      exact preservesColimitsOfShape_of_natIso hiso
    · have hiso : underlyingOrdinaryFunctor (V := V) (weightedEnrichedFactorizationFunctor φ T S κ) ⋙
          (evaluation (Fin 3) C).obj 2 ≅ (evaluation (Fin 2) C).obj 1 :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {f g} m ↦ by
          dsimp only [Functor.comp_obj, Functor.comp_map, evaluation_obj_obj, evaluation_obj_map,
            underlyingOrdinaryFunctor]
          erw [Category.comp_id, Category.id_comp]
          apply (eHomEquiv V).injective
          let : ∀ f g : Fin 2 ⥤ C, HasEnrichedHom V f g := hasEnrichedHom_fin2 V
          let : ∀ d₁ d₂ : Fin 3 ⥤ C, HasEnrichedHom V d₁ d₂ := hasEnrichedHom_fin3 V
          let := fin2EnrichedCategory (V := V) (C := C)
          let := fin3EnrichedCategory (V := V) (C := C)
          have hπ := Enriched.FunctorCategory.homEquiv_apply_π (V := V)
            ((Enriched.FunctorCategory.homEquiv V).symm
              (eHomEquiv V m ≫ (weightedEnrichedFactorizationFunctor φ T S κ).map f g)) 2
          rw [Equiv.apply_symm_apply] at hπ
          change eHomEquiv V (((Enriched.FunctorCategory.homEquiv V).symm
            (eHomEquiv V m ≫ (weightedEnrichedFactorizationFunctor φ T S κ).map f g)).app 2) = _
          rw [← hπ, Category.assoc]
          dsimp only [weightedEnrichedFactorizationFunctor]
          rw [end_.lift_π]
          exact Enriched.FunctorCategory.homEquiv_apply_π (V := V) m 1)
      exact preservesColimitsOfShape_of_natIso hiso.symm

end WeightedIterationAccessibility

/-- Existence of an accessible enriched functorial factorization when both `V`
and `C` are locally presentable (`@Yonoha`, `#3427#issuecomment-8026579602`):
under tensor-closure on generators `I`, there exists a regular cardinal `κ` and
an endpoint-preserving `V`-enriched functorial factorization `F` of
`(weakSaturation I, I.rlp)` whose underlying ordinary functor
`(Fin 2 ⥤ C) ⥤ (Fin 3 ⥤ C)` is `κ`-accessible. -/
theorem exists_accessible_enrichedSmallObjectFactorization
    [IsLocallyPresentable.{w} V] [IsLocallyPresentable.{w} C]
    (T : EnrichedTensors V C) (S : EnrichedCotensors V C)
    (I : MorphismProperty C) [IsSmall.{w} I]
    (hTensor : ∀ (W : V) ⦃A B : C⦄ (i : A ⟶ B),
      I i → weakSaturation.{w} I ((T.tensorCoefficient W).map i)) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (F : EnrichedFactorizationFunctor V C),
      IsEnrichedFunctorialFactorization V (weakSaturation.{w} I) I.rlp F ∧
      (underlyingOrdinaryFunctor (V := V) F).IsCardinalAccessible κ := by
  -- Extract a locally presentable rank `κ₀` for `V` and a small strong generator `G`
  obtain ⟨κ₀, hκ₀, _⟩ := IsLocallyPresentable.exists_cardinal.{w} V
  let G : ObjectProperty V := isCardinalPresentable V κ₀
  have hG_gen : G.IsCardinalFilteredGenerator κ₀ :=
    isCardinalFilteredGenerator_isCardinalPresentable V κ₀
  have hG : G.IsStrongGenerator := hG_gen.isStrongGenerator
  have : ObjectProperty.EssentiallySmall.{w} G := inferInstance
  obtain ⟨ιV, gRep, hgRep⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} G
  -- Reindex `I` as `ofHoms φ` over `ι : Type w`
  let ι := Shrink.{w} I.toSet
  let e : ι ≃ I.toSet := (equivShrink.{w} I.toSet).symm
  let φ : ∀ i : ι, (e i).1.left ⟶ (e i).1.right := fun i ↦ (e i).1.hom
  have hIeq : MorphismProperty.ofHoms φ = I := by
    ext X Y f
    constructor
    · rintro ⟨i⟩
      exact (e i).2
    · intro hf
      change Arrow.mk f ∈ (MorphismProperty.ofHoms φ).toSet
      have hmem : (e (e.symm ⟨Arrow.mk f, hf⟩)).1 = Arrow.mk f :=
        congrArg Subtype.val (e.apply_symm_apply ⟨Arrow.mk f, hf⟩)
      rw [← hmem]
      exact MorphismProperty.ofHoms.mk (f := φ) (e.symm ⟨Arrow.mk f, hf⟩)
  -- Collect all `A_i`, `A_i ⊙ g_j`, `B_i ⊙ g_j` into a single `Type w`-indexed family in `C`
  let objFam : ι ⊕ ((ι × ιV) ⊕ (ι × ιV)) → C :=
    Sum.elim (fun i ↦ (e i).1.left)
      (Sum.elim (fun p ↦ T.tensor (e p.1).1.left (gRep p.2))
        (fun p ↦ T.tensor (e p.1).1.right (gRep p.2)))
  obtain ⟨κ₁, hκ₁, hFam⟩ := (ObjectProperty.ofObj objFam).le_isCardinalPresentable
  -- Choose a common regular cardinal `κ ≥ max κ₀ κ₁`
  obtain ⟨κ, hκReg, hκBound⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (Sum.elim (fun (_ : Unit) ↦ κ₀.ord.ToType) (fun (_ : Unit) ↦ κ₁.ord.ToType))
  have : Fact κ.IsRegular := ⟨hκReg⟩
  have hle₀ : κ₀ ≤ κ :=
    le_of_lt (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκBound (Sum.inl ()))
  have hle₁ : κ₁ ≤ κ :=
    le_of_lt (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκBound (Sum.inr ()))
  have hGκ : G ≤ isCardinalPresentable V κ :=
    fun g hg ↦ isCardinalPresentable_monotone V hle₀ g hg
  have hA : ∀ i : ι, IsCardinalPresentable (e i).1.left κ :=
    fun i ↦ isCardinalPresentable_monotone C hle₁ _ (hFam _ ⟨Sum.inl i⟩)
  have hTA : ∀ (i : ι) (g : V), G g → IsCardinalPresentable (T.tensor (e i).1.left g) κ := by
    intro i g hg
    have hg' : (ObjectProperty.ofObj gRep).isoClosure g := by
      rwa [hgRep] at hg
    obtain ⟨_, ⟨j⟩, ⟨iso⟩⟩ := hg'
    have : IsCardinalPresentable ((T.tensorParameter (e i).1.left).obj (gRep j)) κ :=
      isCardinalPresentable_monotone C hle₁ _ (hFam _ ⟨Sum.inr (Sum.inl (i, j))⟩)
    exact isCardinalPresentable_of_iso ((T.tensorParameter (e i).1.left).mapIso iso.symm) κ
  have hTB : ∀ (i : ι) (g : V), G g → IsCardinalPresentable (T.tensor (e i).1.right g) κ := by
    intro i g hg
    have hg' : (ObjectProperty.ofObj gRep).isoClosure g := by
      rwa [hgRep] at hg
    obtain ⟨_, ⟨j⟩, ⟨iso⟩⟩ := hg'
    have : IsCardinalPresentable ((T.tensorParameter (e i).1.right).obj (gRep j)) κ :=
      isCardinalPresentable_monotone C hle₁ _ (hFam _ ⟨Sum.inr (Sum.inr (i, j))⟩)
    exact isCardinalPresentable_of_iso ((T.tensorParameter (e i).1.right).mapIso iso.symm) κ
  have hT : ∀ (W : V) (i : ι),
      weakSaturation.{w} (MorphismProperty.ofHoms φ) ((T.tensorCoefficient W).map (φ i)) := by
    intro W i
    rw [hIeq]
    exact hTensor W (φ i) (e i).2
  refine ⟨κ, inferInstance, weightedEnrichedFactorizationFunctor φ T S κ, ?_, ?_⟩
  · have hfac := isEnrichedFunctorialFactorization_weighted φ T S κ hT hA
    rwa [hIeq] at hfac
  · exact isCardinalAccessible_weightedEnrichedFactorization φ T S κ G hG hGκ hTA hTB

end WeightedCompactness

/-! ### Section 8: `ℤ`-Set rank negative control (`#3427#issuecomment-8026579602`) -/

/-- The trivial `V`-enriched functorial factorization `f ↦ (f, 𝟙)` of `(⊤, isomorphisms)`
in any `V`-enriched category with pullbacks in `V`. -/
def trivialEnrichedFactorization (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [HasPullbacks V] (C : Type a) [Category.{h} C] [EnrichedOrdinaryCategory V C] :
    EnrichedFactorizationFunctor V C := by
  letI : ∀ f g : Fin 2 ⥤ C, HasEnrichedHom V f g := hasEnrichedHom_fin2 V
  letI : ∀ d₁ d₂ : Fin 3 ⥤ C, HasEnrichedHom V d₁ d₂ := hasEnrichedHom_fin3 V
  letI := fin2EnrichedCategory (V := V) (C := C)
  letI := fin3EnrichedCategory (V := V) (C := C)
  let Fobj (f : Fin 2 ⥤ C) : Fin 3 ⥤ C := pairOfHoms (arrowHom f) (𝟙 (f.obj 1))
  let Fmap (f g : Fin 2 ⥤ C) : enrichedHom V f g ⟶ enrichedHom V (Fobj f) (Fobj g) :=
    end_.lift
      (fun j ↦ match j with
        | ⟨0, _⟩ => enrichedHomπ V f g 0
        | ⟨1, _⟩ => enrichedHomπ V f g 1
        | ⟨2, _⟩ => enrichedHomπ V f g 1)
      (fun i j u ↦ by
        fin_cases i <;> fin_cases j
        · change enrichedHomπ V f g 0 ≫ eHomWhiskerLeft V _ ((Fobj g).map (𝟙 0)) =
            enrichedHomπ V f g 0 ≫ eHomWhiskerRight V ((Fobj f).map (𝟙 0)) _
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
          rfl
        · change enrichedHomπ V f g 0 ≫ eHomWhiskerLeft V _ (leftFactor (Fobj g)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V (leftFactor (Fobj f)) _
          simp only [Fobj, leftFactor_pairOfHoms]
          exact enrichedHom_condition V f g (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        · change enrichedHomπ V f g 0 ≫ eHomWhiskerLeft V _ (compositeFactor (Fobj g)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V (compositeFactor (Fobj f)) _
          simp only [Fobj, compositeFactor_pairOfHoms, Category.comp_id]
          exact enrichedHom_condition V f g (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        · exact (by omega : ¬ (1 : ℕ) ≤ 0) (leOfHom u) |>.elim
        · change enrichedHomπ V f g 1 ≫ eHomWhiskerLeft V _ ((Fobj g).map (𝟙 1)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V ((Fobj f).map (𝟙 1)) _
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
          rfl
        · change enrichedHomπ V f g 1 ≫ eHomWhiskerLeft V _ (rightFactor (Fobj g)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V (rightFactor (Fobj f)) _
          simp only [Fobj, rightFactor_pairOfHoms]
          erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
          rfl
        · exact (by omega : ¬ (2 : ℕ) ≤ 0) (leOfHom u) |>.elim
        · exact (by omega : ¬ (2 : ℕ) ≤ 1) (leOfHom u) |>.elim
        · change enrichedHomπ V f g 1 ≫ eHomWhiskerLeft V _ ((Fobj g).map (𝟙 2)) =
            enrichedHomπ V f g 1 ≫ eHomWhiskerRight V ((Fobj f).map (𝟙 2)) _
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          erw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
          rfl)
  exact
    { obj := Fobj
      map := Fmap
      map_id f := by
        apply end_.hom_ext
        intro j
        fin_cases j <;>
          (change (enrichedId V f ≫ Fmap f f) ≫ enrichedHomπ V (Fobj f) (Fobj f) _ =
              enrichedId V (Fobj f) ≫ enrichedHomπ V (Fobj f) (Fobj f) _
           rw [Category.assoc, end_.lift_π, enrichedId_π, enrichedId_π]; rfl)
      map_comp f g k := by
        apply end_.hom_ext
        intro j
        fin_cases j <;>
          (change (enrichedComp V f g k ≫ Fmap f k) ≫ enrichedHomπ V (Fobj f) (Fobj k) _ =
              ((Fmap f g ⊗ₘ Fmap g k) ≫ enrichedComp V (Fobj f) (Fobj g) (Fobj k)) ≫
                enrichedHomπ V (Fobj f) (Fobj k) _
           rw [Category.assoc, end_.lift_π, enrichedComp_π, Category.assoc, enrichedComp_π,
             tensorHom_comp_tensorHom_assoc, end_.lift_π, end_.lift_π]; rfl) }

section ZSetRankControl

open scoped CategoryTheory.MonoidalClosed

local instance : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩

/-- The category of left `ℤ`-sets (`SingleObj (Multiplicative ℤ) ⥤ Type 0`),
self-enriched via its pointwise Cartesian closed monoidal structure. -/
abbrev ZSet : Type 1 := SingleObj (Multiplicative ℤ) ⥤ Type 0

/-- The unique object of `SingleObj (Multiplicative ℤ)`. -/
abbrev zStar : SingleObj (Multiplicative ℤ) := SingleObj.star (Multiplicative ℤ)

/-- The regular `ℤ`-set (translation action on `ℤ`). -/
def zReg : ZSet where
  obj _ := ℤ
  map n := TypeCat.ofHom (fun k ↦ Multiplicative.toAdd n + k)
  map_id _ := by
    ext k
    change (0 : ℤ) + k = k
    exact zero_add k
  map_comp {x y z} f g := by
    ext k
    let f' : Multiplicative ℤ := f
    let g' : Multiplicative ℤ := g
    change Multiplicative.toAdd (g' * f') + k = Multiplicative.toAdd g' + (Multiplicative.toAdd f' + k)
    rw [toAdd_mul, add_assoc]

/-- Any type `X` equipped with the trivial `ℤ`-action. -/
def zTriv (X : Type 0) : ZSet where
  obj _ := X
  map _ := 𝟙 X

/-- A function `f : X → Y` promoted to a morphism of trivial `ℤ`-sets. -/
def zTrivMap {X Y : Type 0} (f : X → Y) : zTriv X ⟶ zTriv Y where
  app _ := TypeCat.ofHom f
  naturality _ _ _ := rfl

/-- The empty `ℤ`-set. -/
def zEmpty : ZSet := zTriv PEmpty

/-- The binary coproduct `zReg ⨿ zReg`. -/
def zRegPair : ZSet where
  obj _ := ℤ ⊕ ℤ
  map n := TypeCat.ofHom (Sum.map (fun k ↦ Multiplicative.toAdd n + k)
    (fun k ↦ Multiplicative.toAdd n + k))
  map_id _ := by
    ext x
    cases x with
    | inl k => exact congrArg Sum.inl (zero_add k)
    | inr k => exact congrArg Sum.inr (zero_add k)
  map_comp {x y z} f g := by
    ext s
    let f' : Multiplicative ℤ := f
    let g' : Multiplicative ℤ := g
    cases s with
    | inl k => exact congrArg Sum.inl (by
        change Multiplicative.toAdd (g' * f') + k = Multiplicative.toAdd g' + (Multiplicative.toAdd f' + k)
        rw [toAdd_mul, add_assoc])
    | inr k => exact congrArg Sum.inr (by
        change Multiplicative.toAdd (g' * f') + k = Multiplicative.toAdd g' + (Multiplicative.toAdd f' + k)
        rw [toAdd_mul, add_assoc])

private theorem typeHom_congr_apply {A B : Type 0} {f g : A ⟶ B} (h : f = g) (x : A) :
    f x = g x := by
  rw [h]

private theorem zAction_add (X : ZSet) (x : X.obj zStar) (a b : ℤ) :
    X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (a + b)) x =
      X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd a)
        (X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd b) x) := by
  have hmul : (Multiplicative.ofAdd (a + b) : zStar ⟶ zStar) =
      @CategoryStruct.comp (SingleObj (Multiplicative ℤ)) _ zStar zStar zStar
        (Multiplicative.ofAdd b) (Multiplicative.ofAdd a) := by
    change Multiplicative.ofAdd (a + b) = Multiplicative.ofAdd a * Multiplicative.ofAdd b
    rw [ofAdd_add]
  rw [hmul, Functor.map_comp]
  rfl

/-- Yoneda evaluation equivalence `(zReg ⟶ X) ≃ X.obj zStar`. -/
def zRegHomEquiv (X : ZSet) : (zReg ⟶ X) ≃ X.obj zStar where
  toFun f := f.app zStar (0 : ℤ)
  invFun x :=
    { app _ := TypeCat.ofHom (fun k : ℤ ↦ X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) x)
      naturality x₀ y₀ n := by
        cases x₀; cases y₀
        ext (k : ℤ)
        let n' : Multiplicative ℤ := n
        change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (Multiplicative.toAdd n' + k)) x =
          X.map (X := zStar) (Y := zStar) n (X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) x)
        have h := zAction_add X x (Multiplicative.toAdd n') k
        have hn : (Multiplicative.ofAdd (Multiplicative.toAdd n') : zStar ⟶ zStar) = n :=
          ofAdd_toAdd n'
        rwa [hn] at h }
  left_inv f := by
    ext ⟨⟩ (k : ℤ)
    change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) (f.app zStar (0 : ℤ)) = f.app zStar k
    have hnat := typeHom_congr_apply (f.naturality (X := zStar) (Y := zStar) (Multiplicative.ofAdd k)) (0 : ℤ)
    simpa [zReg] using hnat.symm
  right_inv x := by
    change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (0 : ℤ)) x = x
    change X.map (𝟙 zStar) x = x
    rw [CategoryTheory.Functor.map_id]
    rfl

theorem zRegHomEquiv_naturality {X Y : ZSet} (f : zReg ⟶ X) (g : X ⟶ Y) :
    zRegHomEquiv Y (f ≫ g) = g.app zStar (zRegHomEquiv X f) := rfl

/-- `zReg` is `ℵ₀`-presentable (`IsFinitelyPresentable`) in `ZSet`. -/
theorem isCardinalPresentable_zReg_aleph0 :
    IsCardinalPresentable zReg Cardinal.aleph0.{0} := by
  have hiso : coyoneda.obj (op zReg) ≅ (evaluation (SingleObj (Multiplicative ℤ)) (Type 0)).obj zStar :=
    NatIso.ofComponents (fun X ↦ (zRegHomEquiv X).toIso) (fun _ ↦ by ext f; rfl)
  exact Functor.isCardinalAccessible_of_natIso hiso.symm Cardinal.aleph0.{0}

/-- `zEmpty` is `ℵ₀`-presentable in `ZSet`. -/
theorem isCardinalPresentable_zEmpty_aleph0 :
    IsCardinalPresentable zEmpty Cardinal.aleph0.{0} := by
  have hinit : IsInitial zEmpty :=
    IsInitial.ofUniqueHom (fun X ↦ { app _ := TypeCat.ofHom PEmpty.elim, naturality _ _ _ := by ext x; exact x.elim })
      (fun _ _ ↦ by ext ⟨⟩ x; exact x.elim)
  have hiso : coyoneda.obj (op zEmpty) ≅ (Functor.const ZSet).obj PUnit.{1} :=
    NatIso.ofComponents (fun X ↦
      { hom := TypeCat.ofHom (fun _ ↦ PUnit.unit)
        inv := TypeCat.ofHom (fun _ ↦ hinit.to X)
        hom_inv_id := by ext f; exact hinit.hom_ext _ _
        inv_hom_id := by ext ⟨⟩; rfl }) (fun _ ↦ by ext _; rfl)
  have hConst : ((Functor.const ZSet).obj PUnit.{1}).IsCardinalAccessible Cardinal.aleph0.{0} :=
    { preservesColimitOfShape := fun J _ _ ↦ by
        have hF : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
        constructor
        intro D
        constructor
        intro c _
        let j₀ : J := hF.nonempty.some
        refine ⟨{
          desc s := TypeCat.ofHom (fun _ ↦ s.ι.app j₀ PUnit.unit)
          fac s j := by
            ext ⟨⟩
            have h1 := typeHom_congr_apply (s.w (IsFiltered.leftToMax j₀ j)) PUnit.unit
            have h2 := typeHom_congr_apply (s.w (IsFiltered.rightToMax j₀ j)) PUnit.unit
            exact h1.symm.trans h2
          uniq s m hm := by
            ext ⟨⟩
            exact typeHom_congr_apply (hm j₀) PUnit.unit }⟩ }
  exact Functor.isCardinalAccessible_of_natIso hiso.symm Cardinal.aleph0.{0}

/-- `zRegPair` is `ℵ₀`-presentable in `ZSet`. -/
theorem isCardinalPresentable_zRegPair_aleph0 :
    IsCardinalPresentable zRegPair Cardinal.aleph0.{0} := by
  let evalProd : ZSet ⥤ Type 0 :=
    { obj X := X.obj zStar × X.obj zStar
      map f := TypeCat.ofHom (fun p ↦ (f.app zStar p.1, f.app zStar p.2)) }
  have hiso : coyoneda.obj (op zRegPair) ≅ evalProd :=
    NatIso.ofComponents (fun X ↦
      { hom := TypeCat.ofHom (fun f ↦ (f.app zStar (Sum.inl (0 : ℤ)), f.app zStar (Sum.inr (0 : ℤ))))
        inv := TypeCat.ofHom (fun p ↦
          { app _ := TypeCat.ofHom (Sum.elim
              (fun k : ℤ ↦ X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) p.1)
              (fun k : ℤ ↦ X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) p.2))
            naturality x₀ y₀ n := by
              cases x₀; cases y₀
              ext (s : ℤ ⊕ ℤ)
              let n' : Multiplicative ℤ := n
              have hn : (Multiplicative.ofAdd (Multiplicative.toAdd n') : zStar ⟶ zStar) = n :=
                ofAdd_toAdd n'
              cases s with
              | inl k =>
                change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (Multiplicative.toAdd n' + k)) p.1 =
                  X.map (X := zStar) (Y := zStar) n (X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) p.1)
                have h := zAction_add X p.1 (Multiplicative.toAdd n') k
                rwa [hn] at h
              | inr k =>
                change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (Multiplicative.toAdd n' + k)) p.2 =
                  X.map (X := zStar) (Y := zStar) n (X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) p.2)
                have h := zAction_add X p.2 (Multiplicative.toAdd n') k
                rwa [hn] at h })
        hom_inv_id := by
          ext f
          apply NatTrans.ext
          funext ⟨⟩
          ext (s : ℤ ⊕ ℤ)
          cases s with
          | inl k =>
            have hnat := typeHom_congr_apply (f.naturality (X := zStar) (Y := zStar) (Multiplicative.ofAdd k)) (Sum.inl (0 : ℤ))
            change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) (f.app zStar (Sum.inl (0 : ℤ))) =
              f.app zStar (Sum.inl k)
            simpa [zRegPair] using hnat.symm
          | inr k =>
            have hnat := typeHom_congr_apply (f.naturality (X := zStar) (Y := zStar) (Multiplicative.ofAdd k)) (Sum.inr (0 : ℤ))
            change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) (f.app zStar (Sum.inr (0 : ℤ))) =
              f.app zStar (Sum.inr k)
            simpa [zRegPair] using hnat.symm
        inv_hom_id := by
          ext ⟨x, y⟩
          · change X.map (𝟙 zStar) x = x; rw [CategoryTheory.Functor.map_id]; rfl
          · change X.map (𝟙 zStar) y = y; rw [CategoryTheory.Functor.map_id]; rfl })
      (fun _ ↦ by ext _ <;> rfl)
  -- `evalProd` is a finite product of two `ℵ₀`-accessible evaluation functors
  let Pdiag : Discrete Bool ⥤ ZSet ⥤ Type 0 :=
    Discrete.functor (fun _ ↦ (evaluation (SingleObj (Multiplicative ℤ)) (Type 0)).obj zStar)
  let c : Cone Pdiag :=
    { pt := evalProd
      π :=
        { app := fun ⟨b⟩ ↦
            { app X := TypeCat.ofHom (fun p ↦ if b then p.1 else p.2) }
          naturality := fun ⟨b₁⟩ ⟨b₂⟩ f ↦ by
            have hb : b₁ = b₂ := Discrete.eq_of_hom f
            subst hb
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            subst hf
            simp } }
  have hc : IsLimit c :=
    { lift s :=
        { app X := TypeCat.ofHom (fun x ↦ ((s.π.app ⟨true⟩).app X x, (s.π.app ⟨false⟩).app X x))
          naturality X Y g := by
            ext x
            · exact typeHom_congr_apply ((s.π.app ⟨true⟩).naturality g) x
            · exact typeHom_congr_apply ((s.π.app ⟨false⟩).naturality g) x }
      fac s j := by
        rcases j with ⟨b⟩
        cases b <;> (ext X x; rfl)
      uniq s m hm := by
        apply NatTrans.ext
        funext X
        ext x
        · exact typeHom_congr_apply (congrArg (fun α ↦ α.app X) (hm ⟨true⟩)) x
        · exact typeHom_congr_apply (congrArg (fun α ↦ α.app X) (hm ⟨false⟩)) x }
  have hK : HasCardinalLT (Arrow (Discrete Bool)) Cardinal.aleph0.{0} := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact Cardinal.lt_aleph0_of_finite _
  have : ∀ k : Discrete Bool, (Pdiag.obj k).IsCardinalAccessible Cardinal.aleph0.{0} := fun ⟨_⟩ ↦ by
    dsimp only [Pdiag, Discrete.functor_obj]
    exact inferInstance
  have : evalProd.IsCardinalAccessible Cardinal.aleph0.{0} :=
    Functor.isCardinalAccessible_of_isLimit c hc Cardinal.aleph0.{0} hK
  exact Functor.isCardinalAccessible_of_natIso hiso.symm Cardinal.aleph0.{0}

/-- First generator `∅ ⟶ ℤ_reg` in `ZSet`. -/
def zGen0 : zEmpty ⟶ zReg where
  app _ := TypeCat.ofHom PEmpty.elim
  naturality _ _ _ := by ext x; exact x.elim

/-- Second generator `ℤ_reg ⨿ ℤ_reg ⟶ ℤ_reg` in `ZSet`. -/
def zGen1 : zRegPair ⟶ zReg where
  app _ := TypeCat.ofHom (Sum.elim id id)
  naturality _ _ _ := by ext s; cases s <;> rfl

/-- Domains of the two generators in `ZSet`. -/
abbrev zSetGenSrc : Bool → ZSet
  | false => zEmpty
  | true => zRegPair

/-- Indexed generator family `{∅ ⟶ ℤ_reg, ℤ_reg ⨿ ℤ_reg ⟶ ℤ_reg}` in `ZSet`. -/
def zSetGenHom : ∀ b : Bool, zSetGenSrc b ⟶ zReg
  | false => zGen0
  | true => zGen1

/-- The two-generator family `I_Z = {∅ ⟶ ℤ_reg, ℤ_reg ⨿ ℤ_reg ⟶ ℤ_reg}` of
`@Yonoha` (`#3427#issuecomment-8026579602`). -/
abbrev zSetGenerators : MorphismProperty ZSet :=
  MorphismProperty.ofHoms zSetGenHom

/-- `zSetGenerators.rlp` consists precisely of the isomorphisms in `ZSet`. -/
theorem zSetGenerators_rlp_iff_isIso {X Y : ZSet} (p : X ⟶ Y) :
    zSetGenerators.rlp p ↔ IsIso p := by
  constructor
  · intro hrlp
    have hbij : Function.Bijective (p.app zStar) := by
      constructor
      · intro x₁ x₂ hpx
        have hLift := hrlp zGen1 (MorphismProperty.ofHoms.mk (f := zSetGenHom) true)
        let u : zRegPair ⟶ X :=
          { app _ := TypeCat.ofHom (Sum.elim
              (fun k : ℤ ↦ X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) x₁)
              (fun k : ℤ ↦ X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) x₂))
            naturality x₀ y₀ n := by
              cases x₀; cases y₀
              ext (s : ℤ ⊕ ℤ)
              let n' : Multiplicative ℤ := n
              have hn : (Multiplicative.ofAdd (Multiplicative.toAdd n') : zStar ⟶ zStar) = n :=
                ofAdd_toAdd n'
              cases s with
              | inl k =>
                change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (Multiplicative.toAdd n' + k)) x₁ =
                  X.map (X := zStar) (Y := zStar) n (X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) x₁)
                have h := zAction_add X x₁ (Multiplicative.toAdd n') k
                rwa [hn] at h
              | inr k =>
                change X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (Multiplicative.toAdd n' + k)) x₂ =
                  X.map (X := zStar) (Y := zStar) n (X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) x₂)
                have h := zAction_add X x₂ (Multiplicative.toAdd n') k
                rwa [hn] at h }
        let v : zReg ⟶ Y := (zRegHomEquiv Y).symm (p.app zStar x₁)
        have hsq : CommSq u zGen1 p v := ⟨by
          ext ⟨⟩ (s : ℤ ⊕ ℤ)
          cases s with
          | inl k =>
            exact typeHom_congr_apply (p.naturality (X := zStar) (Y := zStar) (Multiplicative.ofAdd k)) x₁
          | inr k =>
            have hnat := typeHom_congr_apply (p.naturality (X := zStar) (Y := zStar) (Multiplicative.ofAdd k)) x₂
            change p.app zStar (X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) x₂) =
              Y.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd k) (p.app zStar x₁)
            rw [hpx]
            exact hnat⟩
        have : hsq.HasLift := hLift.sq_hasLift hsq
        have hl1 := typeHom_congr_apply (congrArg (fun α ↦ α.app zStar) hsq.fac_left) (Sum.inl (0 : ℤ))
        have hl2 := typeHom_congr_apply (congrArg (fun α ↦ α.app zStar) hsq.fac_left) (Sum.inr (0 : ℤ))
        have hx1 : X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (0 : ℤ)) x₁ = x₁ := by
          change X.map (𝟙 zStar) x₁ = x₁; rw [CategoryTheory.Functor.map_id]; rfl
        have hx2 : X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (0 : ℤ)) x₂ = x₂ := by
          change X.map (𝟙 zStar) x₂ = x₂; rw [CategoryTheory.Functor.map_id]; rfl
        change hsq.lift.app zStar (0 : ℤ) = X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (0 : ℤ)) x₁ at hl1
        change hsq.lift.app zStar (0 : ℤ) = X.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (0 : ℤ)) x₂ at hl2
        rw [hx1] at hl1
        rw [hx2] at hl2
        exact hl1.symm.trans hl2
      · intro y
        have hLift := hrlp zGen0 (MorphismProperty.ofHoms.mk (f := zSetGenHom) false)
        let u : zEmpty ⟶ X :=
          { app _ := TypeCat.ofHom PEmpty.elim
            naturality _ _ _ := by ext x; exact x.elim }
        let v : zReg ⟶ Y := (zRegHomEquiv Y).symm y
        have hsq : CommSq u zGen0 p v := ⟨by ext ⟨⟩ x; exact x.elim⟩
        have : hsq.HasLift := hLift.sq_hasLift hsq
        refine ⟨hsq.lift.app zStar (0 : ℤ), ?_⟩
        have hr := typeHom_congr_apply (congrArg (fun α ↦ α.app zStar) hsq.fac_right) (0 : ℤ)
        have hy : Y.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (0 : ℤ)) y = y := by
          change Y.map (𝟙 zStar) y = y; rw [CategoryTheory.Functor.map_id]; rfl
        change p.app zStar (hsq.lift.app zStar (0 : ℤ)) =
          Y.map (X := zStar) (Y := zStar) (Multiplicative.ofAdd (0 : ℤ)) y at hr
        rwa [hy] at hr
    have : ∀ x : SingleObj (Multiplicative ℤ), IsIso (p.app x) := by
      intro x
      cases x
      exact (isIso_iff_bijective (p.app zStar)).2 hbij
    exact NatIso.isIso_of_isIso_app p
  · intro _ A B i _
    exact inferInstance

/-- The weak saturation of `zSetGenerators` is all morphisms in `ZSet`
(hence trivially closed under tensoring by every object of `ZSet`). -/
theorem weakSaturation_zSetGenerators_eq_top :
    weakSaturation.{0} zSetGenerators = ⊤ := by
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable.{1, 0, 0} zSetGenerators]
  ext X Y f
  simp only [MorphismProperty.top_apply, iff_true]
  intro U V p hp
  have : IsIso p := (zSetGenerators_rlp_iff_isIso p).1 hp
  exact inferInstance

/-- The `ℕ`-indexed directed diagram `n ↦ Fin (n + 1)` with trivial `ℤ`-action. -/
def zFinDiagram : ℕ ⥤ ZSet where
  obj n := zTriv (Fin (n + 1))
  map {m n} h := zTrivMap (Fin.castLE (Nat.succ_le_succ (leOfHom h)))
  map_id _ := by ext ⟨⟩ x; rfl
  map_comp _ _ := by ext ⟨⟩ x; rfl

/-- The colimit cocone `zFinDiagram ⟶ zTriv ℕ`. -/
def zNatCocone : Cocone zFinDiagram where
  pt := zTriv ℕ
  ι :=
    { app n := zTrivMap Fin.val
      naturality _ _ _ := by ext ⟨⟩ x; rfl }

/-- `zTriv ℕ` is the colimit of `zFinDiagram : ℕ ⥤ ZSet`. -/
def zNatCocone_isColimit : IsColimit zNatCocone where
  desc s :=
    { app _ := TypeCat.ofHom (fun n ↦ (s.ι.app n).app zStar ⟨n, Nat.lt_succ_self n⟩)
      naturality x y g := by
        cases x; cases y
        ext n
        have hnat := typeHom_congr_apply ((s.ι.app n).naturality g) ⟨n, Nat.lt_succ_self n⟩
        exact hnat }
  fac s n := by
    ext ⟨⟩ k
    change (s.ι.app k.val).app zStar ⟨k.val, Nat.lt_succ_self k.val⟩ = (s.ι.app n).app zStar k
    have hle : k.val ≤ n := Nat.lt_succ_iff.1 k.isLt
    have hw := typeHom_congr_apply (congrArg (fun α ↦ α.app zStar) (s.w (homOfLE hle)))
      ⟨k.val, Nat.lt_succ_self k.val⟩
    exact hw.symm
  uniq s m hm := by
    apply NatTrans.ext
    funext ⟨⟩
    ext n
    exact typeHom_congr_apply (congrArg (fun α ↦ α.app zStar) (hm n)) ⟨n, Nat.lt_succ_self n⟩

/-- Negative control (`@Yonoha`, `#3427#issuecomment-8026579602`): although
`zReg` is `ℵ₀`-presentable in `ZSet`, its self-tensor `zReg ⊗ zReg` is NOT
`ℵ₀`-presentable, and `[zReg, -]` (`ihom zReg`) fails to preserve the
`ℵ₀`-filtered colimit `colim_n Fin (n + 1) = ℕ` (witnessed by the unbounded
function `k ↦ k.natAbs`). -/
theorem zReg_ihom_not_isColimit_zNatCocone :
    ¬ Nonempty (IsColimit ((ihom zReg).mapCocone zNatCocone)) := by
  rintro ⟨hc⟩
  have hEv : IsColimit (((evaluation (SingleObj (Multiplicative ℤ)) (Type 0)).obj zStar).mapCocone
      ((ihom zReg).mapCocone zNatCocone)) :=
    isColimitOfPreserves ((evaluation (SingleObj (Multiplicative ℤ)) (Type 0)).obj zStar) hc
  let fUnb : ((ihom zReg).obj (zTriv ℕ)).obj zStar :=
    TypeCat.ofHom (fun k : ℤ ↦ k.natAbs)
  obtain ⟨n, g, hg⟩ := Types.jointly_surjective_of_isColimit hEv fUnb
  let g' : ℤ ⟶ Fin (n + 1) := g
  have hg' : g' ≫ (TypeCat.ofHom Fin.val : Fin (n + 1) ⟶ ℕ) = TypeCat.ofHom (fun k : ℤ ↦ k.natAbs) := hg
  have hpt : (g' ((n + 1 : ℕ) : ℤ)).val = ((n + 1 : ℕ) : ℤ).natAbs :=
    typeHom_congr_apply hg' ((n + 1 : ℕ) : ℤ)
  rw [Int.natAbs_natCast] at hpt
  have hlt : (g' ((n + 1 : ℕ) : ℤ)).val < n + 1 := (g' ((n + 1 : ℕ) : ℤ)).isLt
  omega

/-- Consequently, `ihom zReg` is NOT `ℵ₀`-accessible in `ZSet`. -/
theorem zReg_ihom_not_finitelyAccessible :
    ¬ (ihom zReg).IsCardinalAccessible Cardinal.aleph0.{0} := by
  intro hacc
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (ihom zReg) Cardinal.aleph0.{0} ℕ
  exact zReg_ihom_not_isColimit_zNatCocone
    ⟨isColimitOfPreserves (ihom zReg) zNatCocone_isColimit⟩

/-- The self-tensor `zReg ⊗ zReg` is NOT `ℵ₀`-presentable in `ZSet` (pinpointing
why weighted compactness requires `A_i ⊙ g` and `B_i ⊙ g`, not merely `A_i, B_i`,
to be `κ`-presentable). -/
theorem zReg_tensor_zReg_not_aleph0_presentable :
    ¬ IsCardinalPresentable (zReg ⊗ zReg) Cardinal.aleph0.{0} := by
  intro hpres
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  let φ : zReg ⊗ zReg ⟶ zTriv ℕ :=
    { app _ := TypeCat.ofHom (fun p : ℤ × ℤ ↦ (p.2 - p.1).natAbs)
      naturality x₀ y₀ g := by
        cases x₀; cases y₀
        ext ⟨(a : ℤ), (b : ℤ)⟩
        let g' : Multiplicative ℤ := g
        change ((Multiplicative.toAdd g' + b) - (Multiplicative.toAdd g' + a)).natAbs = (b - a).natAbs
        congr 1
        omega }
  obtain ⟨n, ψ, hψ⟩ := IsCardinalPresentable.exists_hom_of_isColimit
    Cardinal.aleph0.{0} zNatCocone_isColimit φ
  have hpt : (ψ.app zStar ((0 : ℤ), ((n + 1 : ℕ) : ℤ))).val = (((n + 1 : ℕ) : ℤ) - 0).natAbs :=
    typeHom_congr_apply (congrArg (fun α : zReg ⊗ zReg ⟶ zTriv ℕ ↦ α.app zStar) hψ)
      ((0 : ℤ), ((n + 1 : ℕ) : ℤ))
  rw [sub_zero, Int.natAbs_natCast] at hpt
  have hlt : (ψ.app zStar ((0 : ℤ), ((n + 1 : ℕ) : ℤ))).val < n + 1 :=
    (ψ.app zStar ((0 : ℤ), ((n + 1 : ℕ) : ℤ))).isLt
  omega

/-- The literal first weighted attachment `zReg ⊗ [zReg, -]` for generator
`zGen0 : ∅ ⟶ zReg` ALSO fails to preserve the `ℵ₀`-filtered colimit
`colim_n Fin (n + 1) = ℕ`. -/
theorem zReg_weightedAttachment_not_finitelyAccessible :
    ¬ (ihom zReg ⋙ MonoidalCategory.tensorLeft zReg).IsCardinalAccessible
      Cardinal.aleph0.{0} := by
  intro hacc
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (ihom zReg ⋙ MonoidalCategory.tensorLeft zReg) Cardinal.aleph0.{0} ℕ
  have hCol := isColimitOfPreserves
    (ihom zReg ⋙ MonoidalCategory.tensorLeft zReg) zNatCocone_isColimit
  have hEv := isColimitOfPreserves
    ((evaluation (SingleObj (Multiplicative ℤ)) (Type 0)).obj zStar) hCol
  let elt : (zReg ⊗ (ihom zReg).obj (zTriv ℕ)).obj zStar :=
    ((0 : ℤ), TypeCat.ofHom (fun k : ℤ ↦ k.natAbs))
  obtain ⟨n, ⟨_, g⟩, hg⟩ := Types.jointly_surjective_of_isColimit hEv elt
  let g' : ℤ ⟶ Fin (n + 1) := g
  have h2 : g' ≫ (TypeCat.ofHom Fin.val : Fin (n + 1) ⟶ ℕ) =
      TypeCat.ofHom (fun k : ℤ ↦ k.natAbs) := congrArg Prod.snd hg
  have hpt : (g' ((n + 1 : ℕ) : ℤ)).val = ((n + 1 : ℕ) : ℤ).natAbs :=
    typeHom_congr_apply h2 ((n + 1 : ℕ) : ℤ)
  rw [Int.natAbs_natCast] at hpt
  have hlt : (g' ((n + 1 : ℕ) : ℤ)).val < n + 1 := (g' ((n + 1 : ℕ) : ℤ)).isLt
  omega

/-- Positive contrast (`#3427#issuecomment-8026579602`): for `zSetGenerators` in
`ZSet`, the trivial `ZSet`-enriched functorial factorization `f ↦ (f, 𝟙)` IS an
endpoint-preserving `ZSet`-enriched functorial factorization of
`(weakSaturation zSetGenerators, zSetGenerators.rlp)` whose underlying ordinary
functor `(Fin 2 ⥤ ZSet) ⥤ (Fin 3 ⥤ ZSet)` preserves ALL colimits (in particular
is `ℵ₀`-accessible). -/
abbrev zSetTrivialEnrichedFactorization : EnrichedFactorizationFunctor ZSet ZSet :=
  trivialEnrichedFactorization ZSet ZSet

theorem zSetTrivialEnrichedFactorization_spec :
    IsEnrichedFunctorialFactorization ZSet
      (weakSaturation.{0} zSetGenerators) zSetGenerators.rlp zSetTrivialEnrichedFactorization ∧
    (underlyingOrdinaryFunctor (V := ZSet) zSetTrivialEnrichedFactorization).IsCardinalAccessible
      Cardinal.aleph0.{0} := by
  constructor
  · refine
      { obj_zero := fun _ ↦ rfl
        obj_two := fun _ ↦ rfl
        composite_eq := fun f ↦ by
          simp [zSetTrivialEnrichedFactorization, trivialEnrichedFactorization, compositeFactor_pairOfHoms]
        map_π_zero := fun _ _ ↦ by
          dsimp only [zSetTrivialEnrichedFactorization, trivialEnrichedFactorization]
          simp [end_.lift_π]
        map_π_two := fun _ _ ↦ by
          dsimp only [zSetTrivialEnrichedFactorization, trivialEnrichedFactorization]
          simp [end_.lift_π]
        left_mem := fun _ ↦ by
          rw [weakSaturation_zSetGenerators_eq_top]
          trivial
        right_mem := fun f ↦ by
          rw [zSetGenerators_rlp_iff_isIso]
          change IsIso (rightFactor (pairOfHoms (arrowHom f) (𝟙 (f.obj 1))))
          rw [rightFactor_pairOfHoms]
          exact IsIso.id _ }
  · constructor
    intro J _ _
    apply preservesColimitsOfShape_of_evaluation
    intro j
    fin_cases j
    · have hiso : underlyingOrdinaryFunctor (V := ZSet) zSetTrivialEnrichedFactorization ⋙
          (evaluation (Fin 3) ZSet).obj 0 ≅ (evaluation (Fin 2) ZSet).obj 0 :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {f g} m ↦ by
          dsimp only [Functor.comp_obj, Functor.comp_map, evaluation_obj_obj, evaluation_obj_map,
            underlyingOrdinaryFunctor]
          erw [Category.comp_id, Category.id_comp]
          apply (eHomEquiv ZSet).injective
          let : ∀ f g : Fin 2 ⥤ ZSet, HasEnrichedHom ZSet f g := hasEnrichedHom_fin2 ZSet
          let : ∀ d₁ d₂ : Fin 3 ⥤ ZSet, HasEnrichedHom ZSet d₁ d₂ := hasEnrichedHom_fin3 ZSet
          let := fin2EnrichedCategory (V := ZSet) (C := ZSet)
          let := fin3EnrichedCategory (V := ZSet) (C := ZSet)
          have hπ := Enriched.FunctorCategory.homEquiv_apply_π (V := ZSet)
            ((Enriched.FunctorCategory.homEquiv ZSet).symm
              (eHomEquiv ZSet m ≫ zSetTrivialEnrichedFactorization.map f g)) 0
          rw [Equiv.apply_symm_apply] at hπ
          change eHomEquiv ZSet (((Enriched.FunctorCategory.homEquiv ZSet).symm
            (eHomEquiv ZSet m ≫ zSetTrivialEnrichedFactorization.map f g)).app 0) = _
          rw [← hπ, Category.assoc]
          dsimp only [zSetTrivialEnrichedFactorization, trivialEnrichedFactorization]
          rw [end_.lift_π]
          exact Enriched.FunctorCategory.homEquiv_apply_π (V := ZSet) m 0)
      exact preservesColimitsOfShape_of_natIso hiso.symm
    · have hiso : underlyingOrdinaryFunctor (V := ZSet) zSetTrivialEnrichedFactorization ⋙
          (evaluation (Fin 3) ZSet).obj 1 ≅ (evaluation (Fin 2) ZSet).obj 1 :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {f g} m ↦ by
          dsimp only [Functor.comp_obj, Functor.comp_map, evaluation_obj_obj, evaluation_obj_map,
            underlyingOrdinaryFunctor]
          erw [Category.comp_id, Category.id_comp]
          apply (eHomEquiv ZSet).injective
          let : ∀ f g : Fin 2 ⥤ ZSet, HasEnrichedHom ZSet f g := hasEnrichedHom_fin2 ZSet
          let : ∀ d₁ d₂ : Fin 3 ⥤ ZSet, HasEnrichedHom ZSet d₁ d₂ := hasEnrichedHom_fin3 ZSet
          let := fin2EnrichedCategory (V := ZSet) (C := ZSet)
          let := fin3EnrichedCategory (V := ZSet) (C := ZSet)
          have hπ := Enriched.FunctorCategory.homEquiv_apply_π (V := ZSet)
            ((Enriched.FunctorCategory.homEquiv ZSet).symm
              (eHomEquiv ZSet m ≫ zSetTrivialEnrichedFactorization.map f g)) 1
          rw [Equiv.apply_symm_apply] at hπ
          change eHomEquiv ZSet (((Enriched.FunctorCategory.homEquiv ZSet).symm
            (eHomEquiv ZSet m ≫ zSetTrivialEnrichedFactorization.map f g)).app 1) = _
          rw [← hπ, Category.assoc]
          dsimp only [zSetTrivialEnrichedFactorization, trivialEnrichedFactorization]
          rw [end_.lift_π]
          exact Enriched.FunctorCategory.homEquiv_apply_π (V := ZSet) m 1)
      exact preservesColimitsOfShape_of_natIso hiso.symm
    · have hiso : underlyingOrdinaryFunctor (V := ZSet) zSetTrivialEnrichedFactorization ⋙
          (evaluation (Fin 3) ZSet).obj 2 ≅ (evaluation (Fin 2) ZSet).obj 1 :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {f g} m ↦ by
          dsimp only [Functor.comp_obj, Functor.comp_map, evaluation_obj_obj, evaluation_obj_map,
            underlyingOrdinaryFunctor]
          erw [Category.comp_id, Category.id_comp]
          apply (eHomEquiv ZSet).injective
          let : ∀ f g : Fin 2 ⥤ ZSet, HasEnrichedHom ZSet f g := hasEnrichedHom_fin2 ZSet
          let : ∀ d₁ d₂ : Fin 3 ⥤ ZSet, HasEnrichedHom ZSet d₁ d₂ := hasEnrichedHom_fin3 ZSet
          let := fin2EnrichedCategory (V := ZSet) (C := ZSet)
          let := fin3EnrichedCategory (V := ZSet) (C := ZSet)
          have hπ := Enriched.FunctorCategory.homEquiv_apply_π (V := ZSet)
            ((Enriched.FunctorCategory.homEquiv ZSet).symm
              (eHomEquiv ZSet m ≫ zSetTrivialEnrichedFactorization.map f g)) 2
          rw [Equiv.apply_symm_apply] at hπ
          change eHomEquiv ZSet (((Enriched.FunctorCategory.homEquiv ZSet).symm
            (eHomEquiv ZSet m ≫ zSetTrivialEnrichedFactorization.map f g)).app 2) = _
          rw [← hπ, Category.assoc]
          dsimp only [zSetTrivialEnrichedFactorization, trivialEnrichedFactorization]
          rw [end_.lift_π]
          exact Enriched.FunctorCategory.homEquiv_apply_π (V := ZSet) m 1)
      exact preservesColimitsOfShape_of_natIso hiso.symm

/-! #### Actual first weighted step on `∅ ⟶ Z` in `ZSet` (Hub #4742, `@u9lyfish`) -/

private theorem zSet_uncurry_tensorHom_comp {X Y Z K L : ZSet} (f : K ⟶ (ihom X).obj Y)
    (g : L ⟶ (ihom Y).obj Z) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ MonoidalClosed.uncurry f ▷ L ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
    comp_whiskerRight, whisker_exchange_assoc]
  rfl

/-- Self-enriched tensors on `ZSet`, with `tensor X K = X ⊗ K` and unit `curry (𝟙 (X ⊗ K))`. -/
def zSetEnrichedTensors : EnrichedTensors ZSet ZSet where
  tensor X K := X ⊗ K
  unit X K := MonoidalClosed.curry (𝟙 (X ⊗ K))
  represents X Y K L := by
    let e : (L ⟶ (ihom (X ⊗ K)).obj Y) ≃ (K ⊗ L ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction (X ⊗ K)).homEquiv L Y).symm.trans
        (((α_ X K L).homCongr (Iso.refl Y)).trans ((ihom.adjunction X).homEquiv _ Y))
    convert e.bijective using 1
    funext f
    apply MonoidalClosed.uncurry_injective
    refine (zSet_uncurry_tensorHom_comp _ _).trans ?_
    rw [MonoidalClosed.uncurry_curry, id_whiskerRight, Category.id_comp]
    exact ((MonoidalClosed.uncurry_curry _).trans
      (congrArg ((α_ X K L).inv ≫ ·) (Category.comp_id _))).symm

theorem zSetEnrichedTensors_homEquiv_eq_curry (X K Y : ZSet) (f : X ⊗ K ⟶ Y) :
    zSetEnrichedTensors.homEquiv X K Y f = MonoidalClosed.curry f := by
  rw [zSetEnrichedTensors.homEquiv_apply]
  change MonoidalClosed.curry (𝟙 (X ⊗ K)) ≫ eHomWhiskerLeft ZSet X f = MonoidalClosed.curry f
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    ← MonoidalClosed.curry_natural_right, Category.id_comp]

theorem zSetEnrichedTensors_tensorParameter_map_eq (X : ZSet) {K L : ZSet} (k : K ⟶ L) :
    (zSetEnrichedTensors.tensorParameter X).map k = X ◁ k := by
  apply (zSetEnrichedTensors.homEquiv X K (X ⊗ L)).injective
  have hL : zSetEnrichedTensors.homEquiv X K (X ⊗ L)
      ((zSetEnrichedTensors.tensorParameter X).map k) =
      k ≫ zSetEnrichedTensors.unit X L := by
    rw [zSetEnrichedTensors.homEquiv_apply, zSetEnrichedTensors.unit_tensorParameter_map]
  rw [hL, zSetEnrichedTensors_homEquiv_eq_curry]
  change k ≫ MonoidalClosed.curry (𝟙 (X ⊗ L)) = MonoidalClosed.curry (X ◁ k)
  rw [← MonoidalClosed.curry_natural_left, Category.comp_id]

/-- Any `ZSet` with empty fiber at `zStar` is initial. -/
def isInitial_zSet_of_isEmpty {W : ZSet} (h : IsEmpty (W.obj zStar)) : IsInitial W :=
  IsInitial.ofUniqueHom
    (fun Y ↦
      { app := fun ⟨⟩ ↦ TypeCat.ofHom (fun x ↦ h.elim x)
        naturality := fun ⟨⟩ ⟨⟩ _ ↦ by ext x; exact h.elim x })
    (fun _ _ ↦ by ext ⟨⟩ x; exact h.elim x)

/-- `zEmpty` is initial in `ZSet`. -/
def isInitial_zEmpty : IsInitial zEmpty :=
  isInitial_zSet_of_isEmpty ⟨fun x ↦ x.elim⟩

/-- The unique morphism `zEmpty ⟶ Z` in `ZSet`. -/
def zEmptyTo (Z : ZSet) : zEmpty ⟶ Z :=
  isInitial_zEmpty.to Z

/-- The functor `Z ↦ (∅ ⟶ Z)` from `ZSet` to `Arrow ZSet`. -/
def zInitArrow : ZSet ⥤ Arrow ZSet where
  obj Z := Arrow.mk (zEmptyTo Z)
  map g := Arrow.homMk (𝟙 zEmpty) g (isInitial_zEmpty.hom_ext _ _)
  map_id _ := by apply Arrow.hom_ext <;> rfl
  map_comp _ _ := by
    apply Arrow.hom_ext
    · exact isInitial_zEmpty.hom_ext _ _
    · rfl

/-- The evaluation-arrow functor `Z ↦ (zReg ⊗ [zReg, Z] ⟶ Z)` from `ZSet` to `Arrow ZSet`. -/
def zRegEvalArrow : ZSet ⥤ Arrow ZSet where
  obj Z := Arrow.mk ((ihom.ev zReg).app Z)
  map g := Arrow.homMk (zReg ◁ (ihom zReg).map g) g ((ihom.ev zReg).naturality g)
  map_id Z := by
    apply Arrow.hom_ext
    · change zReg ◁ (ihom zReg).map (𝟙 Z) = 𝟙 (zReg ⊗ (ihom zReg).obj Z)
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
    · rfl
  map_comp f g := by
    apply Arrow.hom_ext
    · change zReg ◁ (ihom zReg).map (f ≫ g) =
        (zReg ◁ (ihom zReg).map f) ≫ (zReg ◁ (ihom zReg).map g)
      rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
    · rfl

private def isTerminal_ihom_zEmpty (Y : ZSet) : IsTerminal ((ihom zEmpty).obj Y) :=
  IsTerminal.ofUniqueHom
    (fun W ↦ MonoidalClosed.curry ((isInitial_zSet_of_isEmpty (W := zEmpty ⊗ W)
      ⟨fun p ↦ p.1.elim⟩).to Y))
    (fun W f ↦ by
      apply MonoidalClosed.uncurry_injective
      exact (isInitial_zSet_of_isEmpty (W := zEmpty ⊗ W) ⟨fun p ↦ p.1.elim⟩).hom_ext _ _)

/-- On the arrow `∅ ⟶ Z`, the second projection `Sq(zGen0, ∅ ⟶ Z) ⟶ [zReg, Z]`
is an isomorphism because `[∅, -]` is terminal. -/
theorem isIso_enrichedSquareSnd_zGen0 (Z : ZSet) :
    IsIso (enrichedSquareSnd ZSet zGen0 (zEmptyTo Z)) := by
  let hTermE := isTerminal_ihom_zEmpty zEmpty
  let hTermZ := isTerminal_ihom_zEmpty Z
  let inv : (ihom zReg).obj Z ⟶ enrichedSquareHom ZSet zGen0 (zEmptyTo Z) :=
    enrichedSquareLift ZSet (hTermE.from ((ihom zReg).obj Z)) (𝟙 ((ihom zReg).obj Z))
      (hTermZ.hom_ext _ _)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply enrichedSquareHom_ext ZSet
    · exact hTermE.hom_ext _ _
    · rw [Category.assoc, enrichedSquareLift_snd]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact enrichedSquareLift_snd ZSet _ _ _

/-- Natural isomorphism identifying the first generator's weight
`Sq(∅ ⟶ zReg, ∅ ⟶ Z)` with `[zReg, Z]` naturally in `Z : ZSet`. -/
def zInitArrow_firstWeightIso :
    zInitArrow ⋙ weightedSquareFunctor (V := ZSet) zGen0 ≅ ihom zReg :=
  NatIso.ofComponents
    (fun Z ↦
      let : IsIso (enrichedSquareSnd ZSet zGen0 (zEmptyTo Z)) := isIso_enrichedSquareSnd_zGen0 Z
      asIso (enrichedSquareSnd ZSet zGen0 (zEmptyTo Z)))
    (fun {Z₁ Z₂} g ↦ by
      let : IsIso (enrichedSquareSnd ZSet zGen0 (zEmptyTo Z₁)) := isIso_enrichedSquareSnd_zGen0 Z₁
      let : IsIso (enrichedSquareSnd ZSet zGen0 (zEmptyTo Z₂)) := isIso_enrichedSquareSnd_zGen0 Z₂
      change (weightedSquareFunctor (V := ZSet) zGen0).map (zInitArrow.map g) ≫
          enrichedSquareSnd ZSet zGen0 (zInitArrow.obj Z₂).hom =
        enrichedSquareSnd ZSet zGen0 (zInitArrow.obj Z₁).hom ≫ (ihom zReg).map g
      rw [weightedSquareFunctor_map_snd]
      exact congrArg (enrichedSquareSnd ZSet zGen0 (zEmptyTo Z₁) ≫ ·)
        (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft ZSet zReg g))

/-- On the arrow `∅ ⟶ Z`, the fold-generator weight `Sq(zReg ⨿ zReg ⟶ zReg, ∅ ⟶ Z)`
is initial in `ZSet` (any underlying point would project to a function `ℤ ⨿ ℤ → ∅`). -/
def isInitial_zInitArrow_foldWeight (Z : ZSet) :
    IsInitial (enrichedSquareHom ZSet zGen1 (zEmptyTo Z)) :=
  isInitial_zSet_of_isEmpty ⟨fun x ↦
    let u : zRegPair ⊗ zReg ⟶ zEmpty :=
      MonoidalClosed.uncurry ((zRegHomEquiv _).symm x ≫ enrichedSquareFst ZSet zGen1 (zEmptyTo Z))
    (u.app zStar (Sum.inl (0 : ℤ), (0 : ℤ))).elim⟩

private def isInitial_zReg_tensor_foldWeight (Z : ZSet) :
    IsInitial (zSetEnrichedTensors.tensor zReg (enrichedSquareHom ZSet zGen1 (zEmptyTo Z))) :=
  isInitial_zSet_of_isEmpty ⟨fun p ↦
    let u : zRegPair ⊗ zReg ⟶ zEmpty :=
      MonoidalClosed.uncurry ((zRegHomEquiv _).symm p.2 ≫
        enrichedSquareFst ZSet zGen1 (zEmptyTo Z))
    (u.app zStar (Sum.inl (0 : ℤ), (0 : ℤ))).elim⟩

private def isInitial_zSetGenSrc_tensor_weight (b : Bool) (Z : ZSet) :
    IsInitial (zSetEnrichedTensors.tensor (zSetGenSrc b)
      (enrichedSquareHom ZSet (zSetGenHom b) (zEmptyTo Z))) := by
  cases b with
  | false => exact isInitial_zSet_of_isEmpty ⟨fun p ↦ p.1.elim⟩
  | true =>
    exact isInitial_zSet_of_isEmpty ⟨fun p ↦
      let u : zRegPair ⊗ zReg ⟶ zEmpty :=
        MonoidalClosed.uncurry ((zRegHomEquiv _).symm p.2 ≫
          enrichedSquareFst ZSet zGen1 (zEmptyTo Z))
      (u.app zStar (Sum.inl (0 : ℤ), (0 : ℤ))).elim⟩

/-- In the weighted pushout on `∅ ⟶ Z`, the top map joins initial objects and
the fold summand is initial, so the first weighted cell
`zReg ⊗ Sq(zGen0, ∅ ⟶ Z) ⟶ weightedStepObj (∅ ⟶ Z)` is an isomorphism. -/
theorem isIso_weightedStepCell_zInitArrow (Z : ZSet) :
    IsIso (weightedStepCell zSetGenHom zSetEnrichedTensors false (zInitArrow.obj Z)) := by
  let T := zSetEnrichedTensors
  let f := zInitArrow.obj Z
  let inv : weightedStepObj zSetGenHom T f ⟶
      T.tensor zReg (enrichedSquareHom ZSet zGen0 (zEmptyTo Z)) :=
    pushout.desc
      (isInitial_zEmpty.to _)
      (Sigma.desc fun b ↦ match b with
        | false => 𝟙 _
        | true => (isInitial_zReg_tensor_foldWeight Z).to _)
      (by
        apply Sigma.hom_ext
        intro b
        exact (isInitial_zSetGenSrc_tensor_weight b Z).hom_ext _ _)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · dsimp only [weightedStepCell, inv]
    rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
  · apply pushout.hom_ext
    · exact isInitial_zEmpty.hom_ext _ _
    · apply Sigma.hom_ext
      intro b
      cases b with
      | false =>
        dsimp only [weightedStepCell, inv]
        rw [pushout.inr_desc_assoc, Sigma.ι_comp_desc_assoc, Category.id_comp]
        exact (Category.comp_id _).symm
      | true =>
        exact (isInitial_zReg_tensor_foldWeight Z).hom_ext _ _

/-- Natural isomorphism in `Z : ZSet` identifying the actual first weighted step
of `zSetGenHom` on the arrow `∅ ⟶ Z` with the evaluation arrow
`zReg ⊗ [zReg, Z] ⟶ Z` over `𝟙 Z` (Hub #4742, `@u9lyfish`). -/
def zInitArrow_weightedStepIso :
    zInitArrow ⋙ weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors ≅
      zRegEvalArrow := by
  let T := zSetEnrichedTensors
  let compIso (Z : ZSet) :
      weightedStepObj zSetGenHom T (zInitArrow.obj Z) ≅ zReg ⊗ (ihom zReg).obj Z :=
    let : IsIso (weightedStepCell zSetGenHom T false (zInitArrow.obj Z)) :=
      isIso_weightedStepCell_zInitArrow Z
    (asIso (weightedStepCell zSetGenHom T false (zInitArrow.obj Z))).symm ≪≫
      (T.tensorParameter zReg).mapIso (zInitArrow_firstWeightIso.app Z)
  have hcell_comp (Z : ZSet) :
      weightedStepCell zSetGenHom T false (zInitArrow.obj Z) ≫ (compIso Z).hom =
        (T.tensorParameter zReg).map (zInitArrow_firstWeightIso.hom.app Z) := by
    let : IsIso (weightedStepCell zSetGenHom T false (zInitArrow.obj Z)) :=
      isIso_weightedStepCell_zInitArrow Z
    change weightedStepCell zSetGenHom T false (zInitArrow.obj Z) ≫
        (inv (weightedStepCell zSetGenHom T false (zInitArrow.obj Z)) ≫
          (T.tensorParameter zReg).map (zInitArrow_firstWeightIso.hom.app Z)) = _
    rw [IsIso.hom_inv_id_assoc]
  have hcomp_w (Z : ZSet) :
      (compIso Z).hom ≫ (ihom.ev zReg).app Z =
        weightedStepRight zSetGenHom T (zInitArrow.obj Z) := by
    let : IsIso (weightedStepCell zSetGenHom T false (zInitArrow.obj Z)) :=
      isIso_weightedStepCell_zInitArrow Z
    rw [← cancel_epi (weightedStepCell zSetGenHom T false (zInitArrow.obj Z))]
    rw [weightedStepCell_comp_right, ← Category.assoc, hcell_comp Z]
    apply (T.homEquiv zReg (enrichedSquareHom ZSet zGen0 (zEmptyTo Z)) Z).injective
    dsimp only [wBot, zInitArrow, Arrow.mk_right, Arrow.mk_hom, zSetGenHom]
    rw [Equiv.apply_symm_apply, zSetEnrichedTensors_homEquiv_eq_curry,
      zSetEnrichedTensors_tensorParameter_map_eq]
    change MonoidalClosed.curry ((zReg ◁ enrichedSquareSnd ZSet zGen0 (zEmptyTo Z)) ≫
        (ihom.ev zReg).app Z) =
      enrichedSquareSnd ZSet zGen0 (zEmptyTo Z)
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    rfl
  refine NatIso.ofComponents (fun Z ↦ Arrow.isoMk (compIso Z) (Iso.refl Z) (by
    change (compIso Z).hom ≫ (ihom.ev zReg).app Z =
      weightedStepRight zSetGenHom T (zInitArrow.obj Z) ≫ 𝟙 Z
    exact (hcomp_w Z).trans (Category.comp_id _).symm)) ?_
  intro Z₁ Z₂ g
  apply Arrow.hom_ext
  · let : IsIso (weightedStepCell zSetGenHom T false (zInitArrow.obj Z₁)) :=
      isIso_weightedStepCell_zInitArrow Z₁
    change weightedStepOrdinaryMap zSetGenHom T (zInitArrow.map g) ≫ (compIso Z₂).hom =
      (compIso Z₁).hom ≫ (zReg ◁ (ihom zReg).map g)
    rw [← cancel_epi (weightedStepCell zSetGenHom T false (zInitArrow.obj Z₁))]
    rw [weightedStepCell_naturality_assoc, hcell_comp Z₂, ← Category.assoc, hcell_comp Z₁,
      ← zSetEnrichedTensors_tensorParameter_map_eq, ← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact zInitArrow_firstWeightIso.hom.naturality g
  · change g ≫ 𝟙 Z₂ = 𝟙 Z₁ ≫ g
    rw [Category.comp_id, Category.id_comp]

/-- Natural isomorphism identifying the middle-object functor of the actual first
weighted step on `∅ ⟶ Z` with `Z ↦ zReg ⊗ [zReg, Z]`. -/
def zInitArrow_weightedStepObjIso :
    zInitArrow ⋙ weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors ⋙
      Arrow.leftFunc ≅ ihom zReg ⋙ MonoidalCategory.tensorLeft zReg :=
  Functor.isoWhiskerRight zInitArrow_weightedStepIso Arrow.leftFunc

/-- The cocone `n ↦ (∅ ⟶ Fin (n + 1))` with vertex `∅ ⟶ ℕ` is a colimit in `Arrow ZSet`. -/
def zInitCocone_isColimit : IsColimit (zInitArrow.mapCocone zNatCocone) where
  desc s :=
    Arrow.homMk
      (isInitial_zEmpty.to s.pt.left)
      (zNatCocone_isColimit.desc
        { pt := s.pt.right
          ι :=
            { app := fun n ↦ (s.ι.app n).right
              naturality := fun _ _ h ↦ congrArg CommaMorphism.right (s.ι.naturality h) } })
      (isInitial_zEmpty.hom_ext _ _)
  fac s n := by
    apply Arrow.hom_ext
    · exact isInitial_zEmpty.hom_ext _ _
    · exact zNatCocone_isColimit.fac
        { pt := s.pt.right
          ι :=
            { app := fun k ↦ (s.ι.app k).right
              naturality := fun _ _ h ↦ congrArg CommaMorphism.right (s.ι.naturality h) } } n
  uniq s m hm := by
    apply Arrow.hom_ext
    · exact isInitial_zEmpty.hom_ext _ _
    · exact zNatCocone_isColimit.uniq
        { pt := s.pt.right
          ι :=
            { app := fun k ↦ (s.ι.app k).right
              naturality := fun _ _ h ↦ congrArg CommaMorphism.right (s.ι.naturality h) } }
        m.right (fun n ↦ congrArg CommaMorphism.right (hm n))

/-- The actual first weighted-step arrow endofunctor of `zSetGenHom` fails to
preserve the `ℵ₀`-filtered colimit `colim_n (∅ ⟶ Fin (n + 1)) = (∅ ⟶ ℕ)`. -/
theorem zSet_weightedStepArrowFunctor_not_isColimit_zInitCocone :
    ¬ Nonempty (IsColimit ((weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors).mapCocone
      (zInitArrow.mapCocone zNatCocone))) := by
  rintro ⟨hc⟩
  have hLeft : IsColimit ((zInitArrow ⋙
      weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors ⋙
      Arrow.leftFunc).mapCocone zNatCocone) :=
    isColimitOfPreserves Arrow.leftFunc hc
  have hAttach : IsColimit ((ihom zReg ⋙ MonoidalCategory.tensorLeft zReg).mapCocone zNatCocone) :=
    (IsColimit.precomposeHomEquiv (Functor.isoWhiskerLeft zFinDiagram zInitArrow_weightedStepObjIso) _).1
      (IsColimit.ofIsoColimit hLeft
        { hom :=
            { hom := zInitArrow_weightedStepObjIso.hom.app (zTriv ℕ)
              w := fun n ↦ zInitArrow_weightedStepObjIso.hom.naturality (zNatCocone.ι.app n) }
          inv :=
            { hom := zInitArrow_weightedStepObjIso.inv.app (zTriv ℕ)
              w := fun n ↦ by
                have h := zInitArrow_weightedStepObjIso.hom.naturality (zNatCocone.ι.app n)
                dsimp only [Cocone.precompose_obj_ι, Functor.mapCocone_ι_app,
                  Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerLeft_app]
                rw [← h, Category.assoc]
                dsimp only [Functor.const_obj_obj, zNatCocone]
                rw [zInitArrow_weightedStepObjIso.hom_inv_id_app, Category.comp_id] }
          hom_inv_id := by
            apply CoconeMorphism.ext
            exact zInitArrow_weightedStepObjIso.hom_inv_id_app (zTriv ℕ)
          inv_hom_id := by
            apply CoconeMorphism.ext
            exact zInitArrow_weightedStepObjIso.inv_hom_id_app (zTriv ℕ) })
  have hEv := isColimitOfPreserves
    ((evaluation (SingleObj (Multiplicative ℤ)) (Type 0)).obj zStar) hAttach
  let elt : (zReg ⊗ (ihom zReg).obj (zTriv ℕ)).obj zStar :=
    ((0 : ℤ), TypeCat.ofHom (fun k : ℤ ↦ k.natAbs))
  obtain ⟨n, ⟨_, g⟩, hg⟩ := Types.jointly_surjective_of_isColimit hEv elt
  let g' : ℤ ⟶ Fin (n + 1) := g
  have h2 : g' ≫ (TypeCat.ofHom Fin.val : Fin (n + 1) ⟶ ℕ) =
      TypeCat.ofHom (fun k : ℤ ↦ k.natAbs) := congrArg Prod.snd hg
  have hpt : (g' ((n + 1 : ℕ) : ℤ)).val = ((n + 1 : ℕ) : ℤ).natAbs :=
    typeHom_congr_apply h2 ((n + 1 : ℕ) : ℤ)
  rw [Int.natAbs_natCast] at hpt
  have hlt : (g' ((n + 1 : ℕ) : ℤ)).val < n + 1 := (g' ((n + 1 : ℕ) : ℤ)).isLt
  omega

/-- Consequently, the actual first weighted-step arrow endofunctor of `zSetGenHom`
is NOT `ℵ₀`-accessible in `Arrow ZSet`. -/
theorem zSet_weightedStepArrowFunctor_not_finitelyAccessible :
    ¬ (weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors).IsCardinalAccessible
      Cardinal.aleph0.{0} := by
  intro hacc
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors) Cardinal.aleph0.{0} ℕ
  exact zSet_weightedStepArrowFunctor_not_isColimit_zInitCocone
    ⟨isColimitOfPreserves
      (weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors) zInitCocone_isColimit⟩

end ZSetRankControl

/-! ### Section 9: Direct comparison with mounted Book #1873 (`EnrichedSmallObject`) -/

section Book1873Comparison

open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedSmallObject

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V]
  {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory V D]

/-- Underlying ordinary arrow functor from `EnrichedSmallObject.Arrows V D` to `Arrow D`. -/
def enrichedArrowsToArrow : Arrows V D ⥤ Arrow D where
  obj f := Arrow.mk (originalArrow f)
  map {f g} m := Arrow.homMk (component m .source) (component m .target) (by
    apply (eHomEquiv V).injective
    dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
    rw [eHomEquiv_comp_eHomWhiskerRight, eHomEquiv_comp_eHomWhiskerLeft]
    have hf : eHomEquiv V (originalArrow f) = f.toEnrichedFunctor.map .source .target :=
      Equiv.apply_symm_apply _ _
    have hg : eHomEquiv V (originalArrow g) = g.toEnrichedFunctor.map .source .target :=
      Equiv.apply_symm_apply _ _
    rw [hf, hg]
    exact (component_naturality m .source .target).symm)
  map_id f := by
    apply Arrow.hom_ext <;> exact component_id f _
  map_comp m n := by
    apply Arrow.hom_ext <;> exact component_comp m n _

/-- Promote an ordinary arrow `Arrow D` to an enriched arrow in `EnrichedSmallObject.Arrows V D`. -/
def arrowToEnrichedArrows : Arrow D ⥤ Arrows V D where
  obj f := arrowDiagram (V := V) f.hom
  map {f g} m := homOfOrdinaryComponents
    (fun j ↦ match j with
      | .source => m.left
      | .target => m.right)
    (fun x y ↦ by
      rcases x with (_ | _) <;> rcases y with (_ | _)
      · change eId V f.left ≫ eHomWhiskerLeft V f.left m.left =
          eId V g.left ≫ eHomWhiskerRight V m.left g.left
        rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp,
          ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id]
      · change eHomEquiv V f.hom ≫ eHomWhiskerLeft V f.left m.right =
          eHomEquiv V g.hom ≫ eHomWhiskerRight V m.left g.right
        rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerRight, m.w]
      · exact initialIsInitial.hom_ext _ _
      · change eId V f.right ≫ eHomWhiskerLeft V f.right m.right =
          eId V g.right ≫ eHomWhiskerRight V m.right g.right
        rw [← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerLeft, Category.id_comp,
          ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, Category.comp_id])
  map_id f := by
    apply ordinaryComponent_ext
    intro j
    cases j
    · rw [component_id, component_homOfOrdinaryComponents]; rfl
    · rw [component_id, component_homOfOrdinaryComponents]; rfl
  map_comp m n := by
    apply ordinaryComponent_ext
    intro j
    cases j
    · rw [component_comp, component_homOfOrdinaryComponents, component_homOfOrdinaryComponents,
        component_homOfOrdinaryComponents]
      rfl
    · rw [component_comp, component_homOfOrdinaryComponents, component_homOfOrdinaryComponents,
        component_homOfOrdinaryComponents]
      rfl

omit [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] in
theorem arrowDiagram_originalArrow_eq (f : Arrows V D) :
    arrowDiagram (V := V) (originalArrow f) = f :=
  EnrichedModel.WalkingArrow.ext (𝟙_ V)
    (F := (arrowDiagram (V := V) (originalArrow f)).toEnrichedFunctor)
    (G := f.toEnrichedFunctor) rfl rfl (by
      rw [eqToHom_refl, Category.comp_id]
      exact Equiv.apply_symm_apply _ _)

omit [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] in
private theorem component_eqToHom_eq {f g : Arrows V D} (h : f = g) (j : ArrowIndex V) :
    component (eqToHom h) j = eqToHom (congrArg (fun k : Arrows V D ↦ k.toEnrichedFunctor.obj j) h) := by
  subst h
  exact component_id _ _

/-- Equivalence of ordinary categories between `EnrichedSmallObject.Arrows V D` and `Arrow D`. -/
def enrichedArrowsEquivArrow : Arrows V D ≌ Arrow D where
  functor := enrichedArrowsToArrow
  inverse := arrowToEnrichedArrows
  unitIso := NatIso.ofComponents (fun f ↦
    eqToIso (arrowDiagram_originalArrow_eq f).symm)
    (fun {f g} m ↦ by
      apply ordinaryComponent_ext
      intro j
      rw [component_comp, component_comp]
      change component m j ≫ component (eqToHom (arrowDiagram_originalArrow_eq g).symm) j =
        component (eqToHom (arrowDiagram_originalArrow_eq f).symm) j ≫
          component (arrowToEnrichedArrows.map (enrichedArrowsToArrow.map m)) j
      rw [component_eqToHom_eq, component_eqToHom_eq]
      dsimp only [arrowToEnrichedArrows, enrichedArrowsToArrow]
      rw [component_homOfOrdinaryComponents]
      cases j <;> simp)
  counitIso := NatIso.ofComponents
    (fun f ↦ Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
      change 𝟙 _ ≫ f.hom = originalArrow (arrowDiagram (V := V) f.hom) ≫ 𝟙 _
      rw [originalArrow_arrowDiagram, Category.comp_id, Category.id_comp]))
    (fun {f g} m ↦ by
      apply Arrow.hom_ext
      · change component (arrowToEnrichedArrows.map m) .source ≫ 𝟙 _ = 𝟙 _ ≫ m.left
        dsimp only [arrowToEnrichedArrows]
        rw [component_homOfOrdinaryComponents, Category.comp_id, Category.id_comp]
      · change component (arrowToEnrichedArrows.map m) .target ≫ 𝟙 _ = 𝟙 _ ≫ m.right
        dsimp only [arrowToEnrichedArrows]
        rw [component_homOfOrdinaryComponents, Category.comp_id, Category.id_comp])
  functor_unitIso_comp f := by
    apply Arrow.hom_ext
    · change component (eqToHom (arrowDiagram_originalArrow_eq f).symm) .source ≫ 𝟙 _ = 𝟙 _
      rw [component_eqToHom_eq]
      simp
    · change component (eqToHom (arrowDiagram_originalArrow_eq f).symm) .target ≫ 𝟙 _ = 𝟙 _
      rw [component_eqToHom_eq]
      simp

/-- Underlying ordinary functor `Arrows V D ⥤ D` of an enriched arrow family
`E : ArrowFamilies V D`. -/
def arrowFamilyUnderlyingFunctor (E : ArrowFamilies V D) : Arrows V D ⥤ D where
  obj f := E.toEnrichedFunctor.obj f
  map {f g} m := (eHomEquiv V).symm (eHomEquiv V m ≫ E.toEnrichedFunctor.map f g)
  map_id f := by
    apply (eHomEquiv V).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, eHomEquiv_id, E.toEnrichedFunctor.map_id]
  map_comp {f g k} m n := by
    apply (eHomEquiv V).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Category.assoc, Category.assoc,
      E.toEnrichedFunctor.map_comp, eHomEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, tensorHom_comp_tensorHom_assoc]

theorem arrowFamilyUnderlyingFunctor_naturality {E₁ E₂ : ArrowFamilies V D}
    (α : E₁ ⟶ E₂) {f g : Arrows V D} (m : f ⟶ g) :
    component α f ≫ (arrowFamilyUnderlyingFunctor E₂).map m =
      (arrowFamilyUnderlyingFunctor E₁).map m ≫ component α g := by
  apply (eHomEquiv V).injective
  rw [eHomEquiv_comp_eHomWhiskerRight, eHomEquiv_comp_eHomWhiskerLeft]
  dsimp only [arrowFamilyUnderlyingFunctor]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
    component_naturality α f g]

/-- Canonical isomorphism identifying `enrichedSquareHom V i (originalArrow f)`
with Book #1873's `EnrichedSmallObject.squareWeight i f`, preserving both
endpoint projections. -/
def enrichedSquareHomIsoSquareWeight {A B : D} (i : A ⟶ B) (f : Arrows V D) :
    enrichedSquareHom V i (originalArrow f) ≅ squareWeight (V := V) i f where
  hom := squareLift (f := arrowDiagram (V := V) i) (g := f)
    (enrichedSquareFst V i (originalArrow f))
    (enrichedSquareSnd V i (originalArrow f))
    (by
      rw [originalArrow_arrowDiagram]
      exact enrichedSquareHom_condition V i (originalArrow f))
  inv := enrichedSquareLift V
    (diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor .source)
    (diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor .target)
    (by
      have h := squareCondition (arrowDiagram (V := V) i) f
      rwa [originalArrow_arrowDiagram] at h)
  hom_inv_id := by
    apply enrichedSquareHom_ext V
    · rw [Category.assoc, enrichedSquareLift_fst, squareLift_source, Category.id_comp]
    · rw [Category.assoc, enrichedSquareLift_snd, squareLift_target, Category.id_comp]
  inv_hom_id := by
    apply diagramEnrichedHom_ext
    intro j
    cases j
    · rw [Category.assoc, squareLift_source, enrichedSquareLift_fst, Category.id_comp]
    · rw [Category.assoc, squareLift_target, enrichedSquareLift_snd, Category.id_comp]

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoSquareWeight_hom_source {A B : D} (i : A ⟶ B) (f : Arrows V D) :
    (enrichedSquareHomIsoSquareWeight (V := V) i f).hom ≫
      diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor .source =
      enrichedSquareFst V i (originalArrow f) := by
  dsimp only [enrichedSquareHomIsoSquareWeight]
  exact squareLift_source _ _ _

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoSquareWeight_hom_target {A B : D} (i : A ⟶ B) (f : Arrows V D) :
    (enrichedSquareHomIsoSquareWeight (V := V) i f).hom ≫
      diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor .target =
      enrichedSquareSnd V i (originalArrow f) := by
  dsimp only [enrichedSquareHomIsoSquareWeight]
  exact squareLift_target _ _ _

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoSquareWeight_inv_fst {A B : D} (i : A ⟶ B) (f : Arrows V D) :
    (enrichedSquareHomIsoSquareWeight (V := V) i f).inv ≫
      enrichedSquareFst V i (originalArrow f) =
      diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor .source :=
  enrichedSquareLift_fst V _ _ _

@[reassoc (attr := simp)]
theorem enrichedSquareHomIsoSquareWeight_inv_snd {A B : D} (i : A ⟶ B) (f : Arrows V D) :
    (enrichedSquareHomIsoSquareWeight (V := V) i f).inv ≫
      enrichedSquareSnd V i (originalArrow f) =
      diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor .target :=
  enrichedSquareLift_snd V _ _ _

theorem enrichedSquareHomIsoSquareWeight_naturality {A B : D} (i : A ⟶ B)
    {f g : Arrows V D} (m : f ⟶ g) :
    (weightedSquareFunctor (V := V) i).map (enrichedArrowsToArrow.map m) ≫
        (enrichedSquareHomIsoSquareWeight (V := V) i g).hom =
      (enrichedSquareHomIsoSquareWeight (V := V) i f).hom ≫
        eHomWhiskerLeft V (arrowDiagram (V := V) i) m := by
  apply diagramEnrichedHom_ext
  intro j
  have hwhisk : eHomWhiskerLeft V (arrowDiagram (V := V) i) m ≫
      diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor g.toEnrichedFunctor j =
      diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor j ≫
        eHomWhiskerLeft V ((arrowDiagram (V := V) i).toEnrichedFunctor.obj j) (component m j) := by
    rw [eHomWhiskerLeft, Category.assoc, Category.assoc, diagram_eComp_π,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, diagram_eHomEquiv_π,
      eHomWhiskerLeft, tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc]
  cases j
  · change ((weightedSquareFunctor (V := V) i).map (enrichedArrowsToArrow.map m) ≫
        (enrichedSquareHomIsoSquareWeight (V := V) i g).hom) ≫
        diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor g.toEnrichedFunctor .source =
      ((enrichedSquareHomIsoSquareWeight (V := V) i f).hom ≫
        eHomWhiskerLeft V (arrowDiagram (V := V) i) m) ≫
        diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor g.toEnrichedFunctor .source
    rw [Category.assoc, enrichedSquareHomIsoSquareWeight_hom_source, Category.assoc, hwhisk,
      enrichedSquareHomIsoSquareWeight_hom_source_assoc]
    exact weightedSquareFunctor_map_fst (V := V) i (enrichedArrowsToArrow.map m)
  · change ((weightedSquareFunctor (V := V) i).map (enrichedArrowsToArrow.map m) ≫
        (enrichedSquareHomIsoSquareWeight (V := V) i g).hom) ≫
        diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor g.toEnrichedFunctor .target =
      ((enrichedSquareHomIsoSquareWeight (V := V) i f).hom ≫
        eHomWhiskerLeft V (arrowDiagram (V := V) i) m) ≫
        diagramEnrichedHomProjection (arrowDiagram (V := V) i).toEnrichedFunctor g.toEnrichedFunctor .target
    rw [Category.assoc, enrichedSquareHomIsoSquareWeight_hom_target, Category.assoc, hwhisk,
      enrichedSquareHomIsoSquareWeight_hom_target_assoc]
    exact weightedSquareFunctor_map_snd (V := V) i (enrichedArrowsToArrow.map m)

section PushoutAndSuccessorComparison

variable {ι : Type w} {A B : ι → D} (φ : ∀ j : ι, A j ⟶ B j) (T : EnrichedTensors V D)

@[reassoc (attr := simp)]
theorem tensorParameter_map_cellTop (j : ι) (f : Arrows V D) :
    (T.tensorParameter (A j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom ≫
        cellTop T (φ j) f =
      wTop φ T j (Arrow.mk (originalArrow f)) := by
  apply (T.homEquiv (A j) _ _).injective
  rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc, ← T.homEquiv_apply]
  dsimp only [cellTop, wTop, Arrow.mk_left, Arrow.mk_hom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact enrichedSquareHomIsoSquareWeight_hom_source (V := V) (φ j) f

@[reassoc (attr := simp)]
theorem tensorParameter_map_cellBottom (j : ι) (f : Arrows V D) :
    (T.tensorParameter (B j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom ≫
        cellBottom T (φ j) f =
      wBot φ T j (Arrow.mk (originalArrow f)) := by
  apply (T.homEquiv (B j) _ _).injective
  rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_tensorParameter_map_assoc, ← T.homEquiv_apply]
  dsimp only [cellBottom, wBot, Arrow.mk_right, Arrow.mk_hom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact enrichedSquareHomIsoSquareWeight_hom_target (V := V) (φ j) f

@[reassoc]
theorem tensorParameter_map_coefficientMap (j : ι) (f : Arrows V D) :
    (T.tensorParameter (A j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom ≫
        T.coefficientMap (φ j) (squareWeight (φ j) f) =
      wAtt φ T j (Arrow.mk (originalArrow f)) ≫
        (T.tensorParameter (B j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom :=
  ((T.tensorBifunctor.map (φ j)).naturality
    (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom)

variable [HasColimitsOfSize.{w, w} D]
  [HasCoproducts.{w} (ArrowFamilies V D)]

/-- Helper: ordinary coproduct of cell sources vs evaluated `∐ cellSourceFamily`. -/
def coprodSrcIso (f : Arrows V D)
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    (∐ fun j : ι ↦ T.tensor (A j) (enrichedSquareHom V (φ j) (originalArrow f))) ≅
      (∐ cellSourceFamily T φ).toEnrichedFunctor.obj f := by
  let E := evaluation (V := V) (A := D) f
  let hEval : IsColimit (E.mapCocone (colimit.cocone (Discrete.functor (cellSourceFamily T φ)))) :=
    isColimitOfPreserves E (colimit.isColimit _)
  let sCocone : Cocone (Discrete.functor (cellSourceFamily T φ) ⋙ E) :=
    { pt := ∐ fun k : ι ↦ T.tensor (A k) (enrichedSquareHom V (φ k) (originalArrow f))
      ι :=
        { app := fun ⟨j⟩ ↦
            (T.tensorParameter (A j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).inv ≫
              Sigma.ι (fun k : ι ↦ T.tensor (A k) (enrichedSquareHom V (φ k) (originalArrow f))) j
          naturality := fun ⟨j₁⟩ ⟨j₂⟩ u ↦ by
            have h := Discrete.eq_of_hom u
            subst h
            have hu : u = 𝟙 _ := Subsingleton.elim _ _
            subst hu
            simp } }
  refine
    { hom := Sigma.desc (fun j ↦
        (T.tensorParameter (A j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom ≫
          component (Sigma.ι (cellSourceFamily T φ) j) f)
      inv := hEval.desc sCocone
      hom_inv_id := by
        apply Sigma.hom_ext
        intro j
        rw [Sigma.ι_comp_desc_assoc, Category.assoc]
        have hfac : component (Sigma.ι (cellSourceFamily T φ) j) f ≫ hEval.desc sCocone =
            (T.tensorParameter (A j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).inv ≫
              Sigma.ι (fun m : ι ↦ T.tensor (A m) (enrichedSquareHom V (φ m) (originalArrow f))) j :=
          hEval.fac sCocone ⟨j⟩
        rw [hfac, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id]
        erw [Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply hEval.hom_ext
        rintro ⟨j⟩
        change component (Sigma.ι (cellSourceFamily T φ) j) f ≫ hEval.desc sCocone ≫ _ =
          component (Sigma.ι (cellSourceFamily T φ) j) f ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc]
        have hfac : component (Sigma.ι (cellSourceFamily T φ) j) f ≫ hEval.desc sCocone =
            (T.tensorParameter (A j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).inv ≫
              Sigma.ι (fun m : ι ↦ T.tensor (A m) (enrichedSquareHom V (φ m) (originalArrow f))) j :=
          hEval.fac sCocone ⟨j⟩
        rw [hfac, Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id]
        erw [Category.id_comp] }

/-- Helper: ordinary coproduct of cell targets vs evaluated `∐ cellTargetFamily`. -/
def coprodTgtIso (f : Arrows V D)
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    (∐ fun j : ι ↦ T.tensor (B j) (enrichedSquareHom V (φ j) (originalArrow f))) ≅
      (∐ cellTargetFamily T φ).toEnrichedFunctor.obj f := by
  let E := evaluation (V := V) (A := D) f
  let hEval : IsColimit (E.mapCocone (colimit.cocone (Discrete.functor (cellTargetFamily T φ)))) :=
    isColimitOfPreserves E (colimit.isColimit _)
  let sCocone : Cocone (Discrete.functor (cellTargetFamily T φ) ⋙ E) :=
    { pt := ∐ fun k : ι ↦ T.tensor (B k) (enrichedSquareHom V (φ k) (originalArrow f))
      ι :=
        { app := fun ⟨j⟩ ↦
            (T.tensorParameter (B j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).inv ≫
              Sigma.ι (fun k : ι ↦ T.tensor (B k) (enrichedSquareHom V (φ k) (originalArrow f))) j
          naturality := fun ⟨j₁⟩ ⟨j₂⟩ u ↦ by
            have h := Discrete.eq_of_hom u
            subst h
            have hu : u = 𝟙 _ := Subsingleton.elim _ _
            subst hu
            simp } }
  refine
    { hom := Sigma.desc (fun j ↦
        (T.tensorParameter (B j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom ≫
          component (Sigma.ι (cellTargetFamily T φ) j) f)
      inv := hEval.desc sCocone
      hom_inv_id := by
        apply Sigma.hom_ext
        intro j
        rw [Sigma.ι_comp_desc_assoc, Category.assoc]
        have hfac : component (Sigma.ι (cellTargetFamily T φ) j) f ≫ hEval.desc sCocone =
            (T.tensorParameter (B j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).inv ≫
              Sigma.ι (fun m : ι ↦ T.tensor (B m) (enrichedSquareHom V (φ m) (originalArrow f))) j :=
          hEval.fac sCocone ⟨j⟩
        rw [hfac, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id]
        erw [Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply hEval.hom_ext
        rintro ⟨j⟩
        change component (Sigma.ι (cellTargetFamily T φ) j) f ≫ hEval.desc sCocone ≫ _ =
          component (Sigma.ι (cellTargetFamily T φ) j) f ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc]
        have hfac : component (Sigma.ι (cellTargetFamily T φ) j) f ≫ hEval.desc sCocone =
            (T.tensorParameter (B j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).inv ≫
              Sigma.ι (fun m : ι ↦ T.tensor (B m) (enrichedSquareHom V (φ m) (originalArrow f))) j :=
          hEval.fac sCocone ⟨j⟩
        rw [hfac, Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id]
        erw [Category.id_comp] }

@[reassoc]
theorem coprodSrcIso_hom_attachTop (f : Arrows V D)
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    (coprodSrcIso φ T f).hom ≫ component (attachTop T φ) f =
      Sigma.desc (fun j ↦ wTop φ T j (Arrow.mk (originalArrow f))) := by
  apply Sigma.hom_ext
  intro j
  dsimp only [coprodSrcIso]
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, ← component_comp, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc]
  change (T.tensorParameter (A j)).map _ ≫ component (weightedTop T (φ j)) f = _
  rw [weightedTop, component_homOfOrdinaryComponents]
  exact tensorParameter_map_cellTop φ T j f

@[reassoc]
theorem coprodSrcIso_hom_attachCoefficient (f : Arrows V D)
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    (coprodSrcIso φ T f).hom ≫ component (attachCoefficient T φ) f =
      Limits.Sigma.map (fun j ↦ wAtt φ T j (Arrow.mk (originalArrow f))) ≫
        (coprodTgtIso φ T f).hom := by
  apply Sigma.hom_ext
  intro j
  dsimp only [coprodSrcIso, coprodTgtIso]
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, ← component_comp, Sigma.ι_map, component_comp,
    Sigma.ι_map_assoc, Sigma.ι_comp_desc, ← Category.assoc]
  change ((T.tensorParameter (A j)).map _ ≫ component (weightedCoefficient T (φ j)) f) ≫ _ = _
  rw [weightedCoefficient, component_homOfOrdinaryComponents, tensorParameter_map_coefficientMap,
    Category.assoc]

private theorem coprodTgtIso_hom_attachBottom (f : Arrows V D)
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    (coprodTgtIso φ T f).hom ≫ component (attachBottom T φ) f =
      Sigma.desc (fun j ↦ wBot φ T j (Arrow.mk (originalArrow f))) := by
  apply Sigma.hom_ext
  intro j
  dsimp only [coprodTgtIso]
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, ← component_comp, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc]
  change (T.tensorParameter (B j)).map _ ≫ component (weightedBottom T (φ j)) f = _
  rw [weightedBottom, component_homOfOrdinaryComponents]
  exact tensorParameter_map_cellBottom φ T j f

variable [HasPushouts (ArrowFamilies V D)]

/-- Direct step isomorphism identifying `weightedStepObj φ T (Arrow.mk (originalArrow f))`
with Book #1873's evaluated attachment `(EnrichedSmallObject.attached T φ).toEnrichedFunctor.obj f`
on their common hypotheses (Hub #4742, `@u9lyfish`). -/
def weightedStepObjIsoAttached (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    weightedStepObj φ T (Arrow.mk (originalArrow f)) ≅
      (attached T φ).toEnrichedFunctor.obj f := by
  let hP := evaluation_isPushout T φ f
  let hom : weightedStepObj φ T (Arrow.mk (originalArrow f)) ⟶
      (attached T φ).toEnrichedFunctor.obj f :=
    pushout.desc
      (component (attachLeft T φ) f)
      ((coprodTgtIso φ T f).hom ≫ component (pushout.inr (attachTop T φ) (attachCoefficient T φ)) f)
      (by
        rw [← coprodSrcIso_hom_attachTop φ T f, Category.assoc, hP.w,
          ← Category.assoc (coprodSrcIso φ T f).hom, coprodSrcIso_hom_attachCoefficient φ T f,
          Category.assoc])
  let inv : (attached T φ).toEnrichedFunctor.obj f ⟶
      weightedStepObj φ T (Arrow.mk (originalArrow f)) :=
    hP.desc
      (weightedStepLeft φ T (Arrow.mk (originalArrow f)))
      ((coprodTgtIso φ T f).inv ≫
        pushout.inr (Sigma.desc (fun j ↦ wTop φ T j (Arrow.mk (originalArrow f))))
          (Limits.Sigma.map (fun j ↦ wAtt φ T j (Arrow.mk (originalArrow f)))))
      (by
        rw [← cancel_epi (coprodSrcIso φ T f).hom, coprodSrcIso_hom_attachTop_assoc,
          coprodSrcIso_hom_attachCoefficient_assoc, Iso.hom_inv_id_assoc]
        exact pushout.condition)
  refine ⟨hom, inv, ?_, ?_⟩
  · apply pushout.hom_ext
    · dsimp only [hom, inv]
      rw [pushout.inl_desc_assoc, hP.inl_desc]
      dsimp only [weightedStepLeft]
      exact (Category.comp_id _).symm
    · dsimp only [hom, inv]
      rw [pushout.inr_desc_assoc, Category.assoc, hP.inr_desc, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
  · apply hP.hom_ext
    · dsimp only [hom, inv]
      rw [hP.inl_desc_assoc, Category.comp_id]
      exact pushout.inl_desc _ _ _
    · dsimp only [hom, inv]
      rw [hP.inr_desc_assoc, Category.assoc, pushout.inr_desc, Iso.inv_hom_id_assoc, Category.comp_id]

/-- `weightedStepObjIsoAttached` preserves the incoming map (`weightedStepLeft` ↔ `attachLeft`). -/
@[reassoc (attr := simp)]
theorem weightedStepLeft_comp_weightedStepObjIsoAttached_hom (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    weightedStepLeft φ T (Arrow.mk (originalArrow f)) ≫
        (weightedStepObjIsoAttached φ T f).hom =
      component (attachLeft T φ) f :=
  pushout.inl_desc _ _ _

/-- `weightedStepObjIsoAttached` preserves every weighted cell (`weightedStepCell` ↔ `attachCell`). -/
@[reassoc (attr := simp)]
theorem weightedStepCell_comp_weightedStepObjIsoAttached_hom (j : ι) (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    weightedStepCell φ T j (Arrow.mk (originalArrow f)) ≫
        (weightedStepObjIsoAttached φ T f).hom =
      (T.tensorParameter (B j)).map (enrichedSquareHomIsoSquareWeight (V := V) (φ j) f).hom ≫
        component (attachCell T φ j) f := by
  dsimp only [weightedStepCell, weightedStepObjIsoAttached]
  rw [Category.assoc, pushout.inr_desc]
  dsimp only [coprodTgtIso]
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, ← component_comp]

/-- `weightedStepObjIsoAttached` preserves the outgoing map to the target
(`weightedStepRight` ↔ `attachRight`). -/
@[reassoc (attr := simp)]
theorem weightedStepObjIsoAttached_hom_comp_attachRight (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)] :
    (weightedStepObjIsoAttached φ T f).hom ≫ component (attachRight T φ) f =
      weightedStepRight φ T (Arrow.mk (originalArrow f)) := by
  apply pushout.hom_ext
  · rw [← Category.assoc]
    change (weightedStepLeft φ T (Arrow.mk (originalArrow f)) ≫
        (weightedStepObjIsoAttached φ T f).hom) ≫ component (attachRight T φ) f =
      weightedStepLeft φ T (Arrow.mk (originalArrow f)) ≫
        weightedStepRight φ T (Arrow.mk (originalArrow f))
    rw [weightedStepLeft_comp_weightedStepObjIsoAttached_hom, ← component_comp, attachLeft_right,
      weightedStepLeft_comp_right, universalArrow, component_homOfOrdinaryComponents]
    rfl
  · apply Sigma.hom_ext
    intro j
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    change (weightedStepCell φ T j (Arrow.mk (originalArrow f)) ≫
        (weightedStepObjIsoAttached φ T f).hom) ≫ component (attachRight T φ) f =
      weightedStepCell φ T j (Arrow.mk (originalArrow f)) ≫
        weightedStepRight φ T (Arrow.mk (originalArrow f))
    rw [weightedStepCell_comp_weightedStepObjIsoAttached_hom, Category.assoc, ← component_comp,
      attachCell_right, weightedStepCell_comp_right, weightedBottom,
      component_homOfOrdinaryComponents, tensorParameter_map_cellBottom]

/-- Naturality of `weightedStepObjIsoAttached` in `f : Arrows V D`. -/
theorem weightedStepObjIsoAttached_naturality {f g : Arrows V D} (m : f ⟶ g)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)]
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) g)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) g)] :
    weightedStepOrdinaryMap φ T (enrichedArrowsToArrow.map m) ≫
        (weightedStepObjIsoAttached φ T g).hom =
      (weightedStepObjIsoAttached φ T f).hom ≫
        (arrowFamilyUnderlyingFunctor (attached T φ)).map m := by
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc]
    change (weightedStepLeft φ T (enrichedArrowsToArrow.obj f) ≫
        weightedStepOrdinaryMap φ T (enrichedArrowsToArrow.map m)) ≫
        (weightedStepObjIsoAttached φ T g).hom =
      (weightedStepLeft φ T (Arrow.mk (originalArrow f)) ≫
        (weightedStepObjIsoAttached φ T f).hom) ≫
        (arrowFamilyUnderlyingFunctor (attached T φ)).map m
    rw [weightedStepLeft_naturality, Category.assoc]
    dsimp only [enrichedArrowsToArrow]
    rw [weightedStepLeft_comp_weightedStepObjIsoAttached_hom,
      weightedStepLeft_comp_weightedStepObjIsoAttached_hom,
      arrowFamilyUnderlyingFunctor_naturality (attachLeft T φ) m]
    congr 1
    apply (eHomEquiv V).injective
    change eHomEquiv V (component m .source) =
      eHomEquiv V ((eHomEquiv V).symm (eHomEquiv V m ≫
        diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source))
    rw [Equiv.apply_symm_apply]
    exact (diagram_eHomEquiv_π m .source).symm
  · apply Sigma.hom_ext
    intro j
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    change (weightedStepCell φ T j (enrichedArrowsToArrow.obj f) ≫
        weightedStepOrdinaryMap φ T (enrichedArrowsToArrow.map m)) ≫
        (weightedStepObjIsoAttached φ T g).hom =
      (weightedStepCell φ T j (Arrow.mk (originalArrow f)) ≫
        (weightedStepObjIsoAttached φ T f).hom) ≫
        (arrowFamilyUnderlyingFunctor (attached T φ)).map m
    rw [weightedStepCell_naturality, Category.assoc]
    erw [weightedStepCell_comp_weightedStepObjIsoAttached_hom,
      weightedStepCell_comp_weightedStepObjIsoAttached_hom]
    rw [Category.assoc, arrowFamilyUnderlyingFunctor_naturality (attachCell T φ j) m,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      enrichedSquareHomIsoSquareWeight_naturality (φ j) m, CategoryTheory.Functor.map_comp,
      Category.assoc]
    congr 1
    congr 1
    apply (T.homEquiv (B j) _ _).injective
    rw [T.homEquiv_apply, T.unit_tensorParameter_map, T.homEquiv_apply]
    have hact := T.equiv_tensorRepresentable_map (arrowDiagram (V := V) (φ j)) (B j) f g
    have htr : T.unit (B j) (squareWeight (φ j) f) ≫
        eHomWhiskerLeft V (B j) ((arrowFamilyUnderlyingFunctor (cellTargetFamily T φ j)).map m) =
        (ρ_ (squareWeight (φ j) f)).inv ≫
          (squareWeight (φ j) f ◁ eHomEquiv V m) ≫
          T.equiv (B j) ((T.tensorRepresentable (arrowDiagram (V := V) (φ j)) (B j)).map f g) := by
      rw [← T.equiv_natural_parameter, T.equiv_apply,
        tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc]
      congr 1
      rw [eHomWhiskerLeft]
      congr 2
      exact congrArg (_ ◁ ·) (Equiv.apply_symm_apply _ _)
    rw [htr]
    change eHomWhiskerLeft V (arrowDiagram (V := V) (φ j)) m ≫
        T.unit (B j) (squareWeight (φ j) g) =
      (ρ_ (squareWeight (φ j) f)).inv ≫
        (squareWeight (φ j) f ◁ eHomEquiv V m) ≫
        T.equiv (B j) ((T.tensorRepresentable (arrowDiagram (V := V) (φ j)) (B j)).map f g)
    rw [eHomWhiskerLeft, Category.assoc, Category.assoc]
    congr 2
    exact hact.symm

/-- The mounted Book #1873 one-step attachment as a functor `Arrows V D ⥤ Arrow D`
sending `f` to `attachRight T φ` evaluated at `f`. -/
def attachedArrowFunctor : Arrows V D ⥤ Arrow D where
  obj f := Arrow.mk (component (attachRight T φ) f)
  map {f g} m := Arrow.homMk
    ((arrowFamilyUnderlyingFunctor (attached T φ)).map m)
    (component m .target)
    (by
      have h := arrowFamilyUnderlyingFunctor_naturality (attachRight T φ) m
      have ht : (arrowFamilyUnderlyingFunctor (targetFamily V D)).map m = component m .target := by
        apply (eHomEquiv V).injective
        dsimp only [arrowFamilyUnderlyingFunctor, targetFamily, endpoint]
        rw [Equiv.apply_symm_apply]
        exact diagram_eHomEquiv_π m .target
      rw [ht] at h
      exact h.symm)
  map_id f := by
    apply Arrow.hom_ext
    · exact (arrowFamilyUnderlyingFunctor (attached T φ)).map_id f
    · exact component_id f .target
  map_comp m n := by
    apply Arrow.hom_ext
    · exact (arrowFamilyUnderlyingFunctor (attached T φ)).map_comp m n
    · exact component_comp m n .target

/-- Natural isomorphism of functors `Arrows V D ⥤ Arrow D` identifying the
`EnrichedSmallObjectRepair` one-step arrow endofunctor with Book #1873's
`attachedArrowFunctor` (preserving the target via `𝟙`). -/
def weightedStepArrowFunctorIsoAttachedArrow (R : EnrichedCotensors V D) :
    enrichedArrowsToArrow (V := V) (D := D) ⋙ weightedStepArrowFunctor φ T ≅
      attachedArrowFunctor φ T :=
  NatIso.ofComponents
    (fun f ↦
      let : PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f) :=
        R.evaluation_preservesColimitsOfShape f
      let : PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f) :=
        R.evaluation_preservesColimitsOfShape f
      Arrow.isoMk (weightedStepObjIsoAttached φ T f) (Iso.refl _) (by
        change (weightedStepObjIsoAttached φ T f).hom ≫ component (attachRight T φ) f =
          weightedStepRight φ T (Arrow.mk (originalArrow f)) ≫ 𝟙 _
        rw [Category.comp_id, weightedStepObjIsoAttached_hom_comp_attachRight]))
    (fun {f g} m ↦ by
      let : PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f) :=
        R.evaluation_preservesColimitsOfShape f
      let : PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f) :=
        R.evaluation_preservesColimitsOfShape f
      let : PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) g) :=
        R.evaluation_preservesColimitsOfShape g
      let : PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) g) :=
        R.evaluation_preservesColimitsOfShape g
      apply Arrow.hom_ext
      · exact weightedStepObjIsoAttached_naturality φ T m
      · change component m .target ≫ 𝟙 _ = 𝟙 _ ≫ component m .target
        rw [Category.comp_id, Category.id_comp])

/-- Natural isomorphism of functors `Arrows V D ⥤ D` identifying the middle
object of `weightedStepArrowFunctor` with Book #1873's `attached T φ`. -/
def weightedStepArrowFunctorIsoAttached (R : EnrichedCotensors V D) :
    enrichedArrowsToArrow (V := V) (D := D) ⋙ weightedStepArrowFunctor φ T ⋙ Arrow.leftFunc ≅
      arrowFamilyUnderlyingFunctor (attached T φ) :=
  Functor.isoWhiskerRight (weightedStepArrowFunctorIsoAttachedArrow φ T R) Arrow.leftFunc

omit [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V]
  [HasCoproducts.{w} (ArrowFamilies V D)] [HasPushouts (ArrowFamilies V D)] in
private theorem weightedStepLeft_eqToHom {X Y : D} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) :
    weightedStepLeft φ T (Arrow.mk f₁) ≫
      eqToHom (congrArg (fun k ↦ weightedStepObj φ T (Arrow.mk k)) h) =
      weightedStepLeft φ T (Arrow.mk f₂) := by
  subst h
  exact Category.comp_id _

omit [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V]
  [HasCoproducts.{w} (ArrowFamilies V D)] [HasPushouts (ArrowFamilies V D)] in
private theorem eqToHom_weightedStepRight {X Y : D} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) :
    eqToHom (congrArg (fun k ↦ weightedStepObj φ T (Arrow.mk k)) h) ≫
      weightedStepRight φ T (Arrow.mk f₂) =
      weightedStepRight φ T (Arrow.mk f₁) := by
  subst h
  exact Category.id_comp _

/-- Pointwise isomorphism identifying `weightedStepObj φ T (Arrow.mk (component F.hom f))`
with the evaluated successor `((EnrichedSmallObject.weightedSuccessor T φ).succ F).left`
at any stage `F : OverTarget V D` and arrow `f : Arrows V D`. -/
def weightedStepObjIsoWeightedSuccessor (F : OverTarget V D) (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))]
    [PreservesColimitsOfShape (Discrete ι)
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))] :
    weightedStepObj φ T (Arrow.mk (component F.hom f)) ≅
      ((weightedSuccessor T φ).succ F).left.toEnrichedFunctor.obj f :=
  eqToIso (congrArg (fun k ↦ weightedStepObj φ T (Arrow.mk k))
    (originalArrow_arrowDiagram (V := V) (component F.hom f)).symm) ≪≫
    weightedStepObjIsoAttached φ T ((arrowFamily F.hom).obj f)

@[reassoc (attr := simp)]
theorem weightedStepLeft_comp_weightedStepObjIsoWeightedSuccessor_hom
    (F : OverTarget V D) (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))]
    [PreservesColimitsOfShape (Discrete ι)
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))] :
    weightedStepLeft φ T (Arrow.mk (component F.hom f)) ≫
        (weightedStepObjIsoWeightedSuccessor φ T F f).hom =
      component ((weightedSuccessor T φ).toSucc F).left f := by
  let g := (arrowFamily F.hom).obj f
  change weightedStepLeft φ T (Arrow.mk (component F.hom f)) ≫
      (eqToHom (congrArg (fun k ↦ weightedStepObj φ T (Arrow.mk k))
        (originalArrow_arrowDiagram (V := V) (component F.hom f)).symm) ≫
        (weightedStepObjIsoAttached φ T g).hom) =
    component (attachOverLeft T φ F) f
  rw [attachOverLeft, component_homOfOrdinaryComponents, ← Category.assoc,
    weightedStepLeft_eqToHom φ T (originalArrow_arrowDiagram (V := V) (component F.hom f)).symm]
  exact weightedStepLeft_comp_weightedStepObjIsoAttached_hom φ T g

@[reassoc (attr := simp)]
theorem weightedStepObjIsoWeightedSuccessor_hom_comp_right
    (F : OverTarget V D) (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))]
    [PreservesColimitsOfShape (Discrete ι)
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))] :
    (weightedStepObjIsoWeightedSuccessor φ T F f).hom ≫
        component ((weightedSuccessor T φ).succ F).hom f =
      weightedStepRight φ T (Arrow.mk (component F.hom f)) := by
  let g := (arrowFamily F.hom).obj f
  change (eqToHom (congrArg (fun k ↦ weightedStepObj φ T (Arrow.mk k))
      (originalArrow_arrowDiagram (V := V) (component F.hom f)).symm) ≫
      (weightedStepObjIsoAttached φ T g).hom) ≫
      component (attachOverRight T φ F) f = _
  rw [attachOverRight, component_homOfOrdinaryComponents, Category.assoc,
    weightedStepObjIsoAttached_hom_comp_attachRight]
  exact eqToHom_weightedStepRight φ T (originalArrow_arrowDiagram (V := V) (component F.hom f)).symm

/-- Pointwise isomorphism over the target identifying the evaluated successor
of Book #1873's `weightedSuccessor` with `weightedStepRight`. -/
def weightedStepOverIsoWeightedSuccessor (F : OverTarget V D) (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))]
    [PreservesColimitsOfShape (Discrete ι)
      (evaluation (V := V) (A := D) ((arrowFamily F.hom).obj f))] :
    Over.mk (weightedStepRight φ T (Arrow.mk (component F.hom f))) ≅
      Over.mk (component ((weightedSuccessor T φ).succ F).hom f) :=
  Over.isoMk (weightedStepObjIsoWeightedSuccessor φ T F f)
    (weightedStepObjIsoWeightedSuccessor_hom_comp_right φ T F f)

end PushoutAndSuccessorComparison

section ZSetBook1873Test

open scoped CategoryTheory.MonoidalClosed

local instance : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩

/-- In the braided monoidal closed category `ZSet`, tensoring on the right by `K`
is a left adjoint. -/
theorem zSet_tensorRight_isLeftAdjoint (K : ZSet) :
    (MonoidalCategory.tensorRight K).IsLeftAdjoint := by
  have hiso : MonoidalCategory.tensorRight K ≅ MonoidalCategory.tensorLeft K :=
    NatIso.ofComponents (fun X ↦ β_ X K) (fun f ↦ (BraidedCategory.braiding_naturality_left f K).symm)
  exact Functor.isLeftAdjoint_of_iso hiso.symm

/-- Self-enriched cotensors on `ZSet`. -/
def zSetEnrichedCotensors : EnrichedCotensors ZSet ZSet where
  cotensor Y K :=
    let : (MonoidalCategory.tensorRight K).IsLeftAdjoint := zSet_tensorRight_isLeftAdjoint K
    (MonoidalCategory.tensorRight K).rightAdjoint.obj Y
  counit Y K :=
    let : (MonoidalCategory.tensorRight K).IsLeftAdjoint := zSet_tensorRight_isLeftAdjoint K
    MonoidalClosed.curry ((Adjunction.ofIsLeftAdjoint (MonoidalCategory.tensorRight K)).counit.app Y)
  represents Y X K L := by
    let : (MonoidalCategory.tensorRight K).IsLeftAdjoint := zSet_tensorRight_isLeftAdjoint K
    let r := Adjunction.ofIsLeftAdjoint (MonoidalCategory.tensorRight K)
    let e : (L ⟶ (ihom X).obj ((MonoidalCategory.tensorRight K).rightAdjoint.obj Y)) ≃
        (L ⊗ K ⟶ (ihom X).obj Y) :=
      ((ihom.adjunction X).homEquiv L _).symm.trans ((r.homEquiv _ Y).symm.trans
        (((α_ X L K).homCongr (Iso.refl Y)).trans ((ihom.adjunction X).homEquiv _ Y)))
    convert e.bijective using 1
    funext f
    apply MonoidalClosed.uncurry_injective
    refine (zSet_uncurry_tensorHom_comp _ _).trans ?_
    rw [MonoidalClosed.uncurry_curry]
    refine Eq.trans ?_ (MonoidalClosed.uncurry_curry _).symm
    refine congrArg ((α_ X L K).inv ≫ ·) ?_
    exact ((Category.comp_id _).trans (r.homEquiv_counit ..)).symm

local instance hasCoproducts_zSetArrowFamilies : HasCoproducts.{0} (ArrowFamilies ZSet ZSet) :=
  fun _ ↦ zSetEnrichedCotensors.enrichedFunctor_hasColimitsOfShape

local instance hasPushouts_zSetArrowFamilies : HasPushouts (ArrowFamilies ZSet ZSet) :=
  zSetEnrichedCotensors.enrichedFunctor_hasColimitsOfShape

/-- The diagram `Z ↦ (∅ ⟶ Z)` valued in Book #1873's `EnrichedSmallObject.Arrows ZSet ZSet`. -/
def zInitEnrichedArrow : ZSet ⥤ Arrows ZSet ZSet :=
  zInitArrow ⋙ arrowToEnrichedArrows

/-- The cocone `n ↦ (∅ ⟶ Fin (n + 1))` with vertex `∅ ⟶ ℕ` is a colimit in
`EnrichedSmallObject.Arrows ZSet ZSet`. -/
def zInitEnrichedCocone_isColimit : IsColimit (zInitEnrichedArrow.mapCocone zNatCocone) :=
  let : (arrowToEnrichedArrows (V := ZSet) (D := ZSet)).IsEquivalence := by
    change (enrichedArrowsEquivArrow (V := ZSet) (D := ZSet)).inverse.IsEquivalence
    exact inferInstance
  isColimitOfPreserves arrowToEnrichedArrows zInitCocone_isColimit

/-- The same `ℤ`-Set filtered-colimit test fails for Book #1873's one-step
attachment `EnrichedSmallObject.attached zSetEnrichedTensors zSetGenHom`:
its underlying functor fails to preserve `colim_n (∅ ⟶ Fin (n + 1)) = (∅ ⟶ ℕ)`. -/
theorem zSet_attached_not_isColimit_zInitCocone :
    ¬ Nonempty (IsColimit ((arrowFamilyUnderlyingFunctor
      (attached zSetEnrichedTensors zSetGenHom)).mapCocone
      (zInitEnrichedArrow.mapCocone zNatCocone))) := by
  rintro ⟨hc⟩
  let e1 : zInitEnrichedArrow ⋙ enrichedArrowsToArrow ≅ zInitArrow :=
    Functor.associator zInitArrow arrowToEnrichedArrows enrichedArrowsToArrow ≪≫
      Functor.isoWhiskerLeft zInitArrow
        (show arrowToEnrichedArrows (V := ZSet) (D := ZSet) ⋙ enrichedArrowsToArrow ≅ 𝟭 (Arrow ZSet) from
          (enrichedArrowsEquivArrow (V := ZSet) (D := ZSet)).counitIso) ≪≫
      Functor.rightUnitor zInitArrow
  let e2 : zInitEnrichedArrow ⋙
      arrowFamilyUnderlyingFunctor (attached zSetEnrichedTensors zSetGenHom) ≅
      ihom zReg ⋙ MonoidalCategory.tensorLeft zReg :=
    (Functor.isoWhiskerLeft zInitEnrichedArrow
      (weightedStepArrowFunctorIsoAttached zSetGenHom zSetEnrichedTensors
        zSetEnrichedCotensors)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e1
        (weightedStepArrowFunctor zSetGenHom zSetEnrichedTensors ⋙ Arrow.leftFunc) ≪≫
      zInitArrow_weightedStepObjIso
  have hAttach : IsColimit ((ihom zReg ⋙ MonoidalCategory.tensorLeft zReg).mapCocone zNatCocone) :=
    (IsColimit.precomposeHomEquiv (Functor.isoWhiskerLeft zFinDiagram e2) _).1
      (IsColimit.ofIsoColimit hc
        { hom :=
            { hom := e2.hom.app (zTriv ℕ)
              w := fun n ↦ e2.hom.naturality (zNatCocone.ι.app n) }
          inv :=
            { hom := e2.inv.app (zTriv ℕ)
              w := fun n ↦ by
                have h := e2.hom.naturality (zNatCocone.ι.app n)
                dsimp only [Cocone.precompose_obj_ι, Functor.mapCocone_ι_app,
                  Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerLeft_app]
                rw [← h, Category.assoc]
                dsimp only [Functor.const_obj_obj, zNatCocone]
                rw [e2.hom_inv_id_app, Category.comp_id]
                rfl }
          hom_inv_id := by
            apply CoconeMorphism.ext
            exact e2.hom_inv_id_app (zTriv ℕ)
          inv_hom_id := by
            apply CoconeMorphism.ext
            exact e2.inv_hom_id_app (zTriv ℕ) })
  have hEv := isColimitOfPreserves
    ((evaluation (SingleObj (Multiplicative ℤ)) (Type 0)).obj zStar) hAttach
  let elt : (zReg ⊗ (ihom zReg).obj (zTriv ℕ)).obj zStar :=
    ((0 : ℤ), TypeCat.ofHom (fun k : ℤ ↦ k.natAbs))
  obtain ⟨n, ⟨_, g⟩, hg⟩ := Types.jointly_surjective_of_isColimit hEv elt
  let g' : ℤ ⟶ Fin (n + 1) := g
  have h2 : g' ≫ (TypeCat.ofHom Fin.val : Fin (n + 1) ⟶ ℕ) =
      TypeCat.ofHom (fun k : ℤ ↦ k.natAbs) := congrArg Prod.snd hg
  have hpt : (g' ((n + 1 : ℕ) : ℤ)).val = ((n + 1 : ℕ) : ℤ).natAbs :=
    typeHom_congr_apply h2 ((n + 1 : ℕ) : ℤ)
  rw [Int.natAbs_natCast] at hpt
  have hlt : (g' ((n + 1 : ℕ) : ℤ)).val < n + 1 := (g' ((n + 1 : ℕ) : ℤ)).isLt
  omega

/-- Consequently, Book #1873's one-step attachment functor on `ZSet` is NOT
`ℵ₀`-accessible. -/
theorem zSet_attached_not_finitelyAccessible :
    ¬ (arrowFamilyUnderlyingFunctor
      (attached zSetEnrichedTensors zSetGenHom)).IsCardinalAccessible
      Cardinal.aleph0.{0} := by
  intro hacc
  have : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (arrowFamilyUnderlyingFunctor (attached zSetEnrichedTensors zSetGenHom))
    Cardinal.aleph0.{0} ℕ
  exact zSet_attached_not_isColimit_zInitCocone
    ⟨isColimitOfPreserves
      (arrowFamilyUnderlyingFunctor (attached zSetEnrichedTensors zSetGenHom))
      zInitEnrichedCocone_isColimit⟩

end ZSetBook1873Test

end Book1873Comparison

end HigherToposTheory.EnrichedSmallObjectRepair
