module

public import HigherToposTheory.Chapter1.FibrantSimplicialCategories
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective
public import Mathlib.LinearAlgebra.Finsupp.LSum

import HigherToposTheory.Chapter1.SimplicialGroupFibrations
import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Connective derived projective stalks and reduced-sphere receivers

Native receivers toward the derived / `∞`-categorical assertion of
[HTT Example 5.5.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530)
(April 9, 2017, printed pp. 512–513 / PDF pp. 530–531), formalizing the routes on
[Hub #4077](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077)
(work unit [Hub #4688](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4688)).

This module establishes four reusable components on Mathlib's actual simplicial objects,
`SSet`-enrichment, normalized Moore complex, Dold–Kan `Γ`, and derived `Ext` APIs, without
assuming enough projectives, enough injectives, or arbitrary coproducts in `A`:

1. **Finite-copower simplicial enrichment and stalk mapping-space isomorphism**
   (for any category `A` with `[HasFiniteCoproducts A]`):
   `tensor`, `tensorMap`, `collapse`, `duplicate`, comonad laws (`counit_outer`,
   `counit_inner`, `coassoc`), diagonal coKleisli composition `coComp`, the bundled
   `SSet.{v}`-enrichment `enrichment : EnrichedCategory SSet.{v} (SimplicialObject A)`,
   degree-zero comparison (`zeroTensorIso`, `zeroHomEquiv`, `ordinaryArrow`), and the natural
   simplicial isomorphism `stalkMappingIso : mapping (const P) X ≅ degreeHom P X`.
2. **Locally Kan abelian enrichment, cylinder homotopies, collapse homotopy equivalence, and
   projective preservation of normalized quasi-isomorphisms**:
   for `[Preadditive A] [HasFiniteCoproducts A]`, every mapping simplicial set `mapping X Y`
   and `degreeHom P X` is a `SSet.KanComplex` (`mapping_kanComplex`, `degreeHom_kanComplex`,
   `isFibrantSimplicialCategory_enrichment`). From any cylinder `H : tensor Δ[1] X ⟶ Y`,
   `cylinderHomotopy H` extracts a combinatorial `SimplicialObject.Homotopy` between its two
   vertex endpoints (`endpoint0 H`, `endpoint1 H`); `collapseContraction` contracts `tensor Δ[n] X`
   to `X` along `vertexSection n 0 X` and `collapse Δ[n] X`. For `[Abelian A]`, homotopic
   simplicial maps induce equal normalized homology (`map_normalizedHomology_eq_of_homotopy`,
   `quasiIso_normalizedMooreComplex_iff_of_cylinder`), both `collapse` and `vertexSection` are
   normalized quasi-isomorphisms (`quasiIso_normalizedMooreComplex_collapse`,
   `quasiIso_normalizedMooreComplex_vertexSection`), and for classically projective `P`,
   `preadditiveCoyoneda.obj (op P)` preserves normalized quasi-isomorphisms
   (`quasiIso_normalizedMooreComplex_preadditiveCoyoneda_map`).
3. **Reduced-sphere copower receiver and Dold–Kan identification**:
   module-level reduced-sphere copower `ReducedSphereModule.B` on finite epimorphism labels
   `Label n m := { a : ⦋m⦌ ⟶ ⦋n⦌ // Epi a }` with functorial restriction, degree vanishing below
   `n`, center equivalence `ReducedSphereModule.centerEquiv`, degreewise split-surjective joint
   degeneracy above `n` (`ReducedSphereModule.combinedDeg_split`, `ReducedSphereModule.degens_top`,
   `ReducedSphereModule.degens_center`, `ReducedSphereModule.center_face_zero`); plus the
   abelian-category simplicial object `reducedSphereCopower n M : SimplicialObject A`, its
   degreewise split-epi joint degeneracy map (`reducedSphereJointDeg_isSplitEpi`), and its
   natural isomorphism to Mathlib's Dold–Kan functor applied to the single-degree chain complex
   (`reducedSphereCopowerIsoDoldKanGamma`, `reducedSphereCopowerFunctorIsoDoldKanGamma`).
4. **Unconditional `Ext¹` projectivity criterion**:
   for an arbitrary abelian category `A` (no enough-projectives hypothesis),
   `projective_iff_forall_subsingleton_ext_one` and
   `projective_iff_forall_subsingleton_ext_one_standard` (using `HasExt.standard`) prove
   `Projective P ↔ ∀ M : A, Subsingleton (Abelian.Ext P M 1)`, together with higher vanishing
   `subsingleton_ext_succ_of_projective`.

## Scope and open premises

This module does **not** close the full derived / `∞`-categorical assertion of HTT Example
5.5.8.21: constructing the connective derived `∞`-category localization `N(sA)[W₀⁻¹] ≃
N_hc(E)[(N_hc W)⁻¹]` (Arakawa's classification-diagram comparison), descending the localized
corepresentable comparison, and proving coherent geometric realization preservation for
`HigherToposTheory.IsProjectiveObject` remain open on Hub #4077.

## Attribution

Adapted from `@Yonoha`'s Dec 24, 2026 source routes and checked sketches on Hub #4077:
- Finite-copower simplicial enrichment, comonad/coKleisli laws, degree-zero identification, and
  `stalkMappingIso` adapted from
  [Hub #4077#issuecomment-8030575961](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8030575961)
  and
  [Hub #4077#issuecomment-8031675361](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8031675361).
- Locally Kan enrichment, cylinder homotopy extraction, `collapse`/`vertexSection` contraction,
  and projective preservation of normalized quasi-isomorphisms adapted from
  [Hub #4077#issuecomment-8030575961](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8030575961)
  §§1–3.
- Reduced-sphere copower `ReducedSphereModule`, abelian `reducedSphereCopower`, Dold–Kan `Γ`
  identification, and unconditional `Ext¹` projectivity criterion adapted from
  [Hub #4077#issuecomment-8037977066](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8037977066)
  and
  [Hub #4077#issuecomment-8044182406](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4077#issuecomment-8044182406).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open scoped Simplicial

universe u v w w'

namespace HigherToposTheory.ConnectiveDerivedProjectiveStalks

/-! ### 1. Finite-copower simplicial enrichment and stalk mapping-space isomorphism -/

section FiniteSimplicialCopower

variable {A : Type u} [Category.{v} A] [HasFiniteCoproducts A]

/-- Degreewise finite copower `X[K]` of a simplicial object `X` by a degreewise finite simplicial
set `K`. -/
noncomputable abbrev tensor (K : SSet.{w}) [∀ d, Finite (K.obj d)]
    (X : SimplicialObject A) : SimplicialObject A where
  obj d := ∐ fun _ : K.obj d => X.obj d
  map {d e} α := Sigma.desc fun σ =>
    X.map α ≫ Sigma.ι (fun _ : K.obj e => X.obj e) (K.map α σ)
  map_id d := by
    apply Sigma.hom_ext
    intro σ
    simp
  map_comp α β := by
    apply Sigma.hom_ext
    intro σ
    simp [Category.assoc, CategoryTheory.Functor.map_comp]

@[reassoc]
theorem tensor_ι_map (K : SSet.{w}) [∀ d, Finite (K.obj d)]
    (X : SimplicialObject A) {d e : SimplexCategoryᵒᵖ} (α : d ⟶ e) (σ : K.obj d) :
    Sigma.ι (fun _ : K.obj d => X.obj d) σ ≫ (tensor K X).map α =
      X.map α ≫ Sigma.ι (fun _ : K.obj e => X.obj e) (K.map α σ) :=
  Sigma.ι_comp_desc _ _

/-- Bifunctorial action `tensorMap h f : tensor K X ⟶ tensor L Y` on original tagged summands. -/
noncomputable def tensorMap {K L : SSet.{w}}
    [∀ d, Finite (K.obj d)] [∀ d, Finite (L.obj d)]
    (h : K ⟶ L) {X Y : SimplicialObject A} (f : X ⟶ Y) :
    tensor K X ⟶ tensor L Y where
  app d := Sigma.desc fun σ =>
    f.app d ≫ Sigma.ι (fun _ : L.obj d => Y.obj d) (h.app d σ)
  naturality d e α := by
    apply Sigma.hom_ext
    intro σ
    have hσ : h.app e (K.map α σ) = L.map α (h.app d σ) :=
      ConcreteCategory.congr_hom (h.naturality α) σ
    simp only [tensor, Category.assoc, Sigma.ι_comp_desc,
      Sigma.ι_comp_desc_assoc, hσ, f.naturality_assoc]

/-- Counit (collapse) `tensor K X ⟶ X` sending every tagged summand by the identity. -/
noncomputable def collapse (K : SSet.{w})
    [∀ d, Finite (K.obj d)] (X : SimplicialObject A) :
    tensor K X ⟶ X where
  app d := Sigma.desc fun _ => 𝟙 (X.obj d)
  naturality d e α := by
    apply Sigma.hom_ext
    intro σ
    simp [tensor]

/-- Comultiplication (diagonal) `tensor K X ⟶ tensor K (tensor K X)` duplicating each tag. -/
noncomputable def duplicate (K : SSet.{w})
    [∀ d, Finite (K.obj d)] (X : SimplicialObject A) :
    tensor K X ⟶ tensor K (tensor K X) where
  app d := Sigma.desc fun σ =>
    Sigma.ι (fun _ : K.obj d => X.obj d) σ ≫
      Sigma.ι (fun _ : K.obj d => (tensor K X).obj d) σ
  naturality d e α := by
    apply Sigma.hom_ext
    intro σ
    simp [Category.assoc]

@[reassoc]
theorem tensorMap_ι {K L : SSet.{w}}
    [∀ d, Finite (K.obj d)] [∀ d, Finite (L.obj d)]
    (h : K ⟶ L) {X Y : SimplicialObject A} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (σ : K.obj d) :
    Sigma.ι (fun _ : K.obj d => X.obj d) σ ≫ (tensorMap h f).app d =
      f.app d ≫ Sigma.ι (fun _ : L.obj d => Y.obj d) (h.app d σ) :=
  Sigma.ι_comp_desc _ _

@[reassoc]
theorem collapse_ι (K : SSet.{w}) [∀ d, Finite (K.obj d)]
    (X : SimplicialObject A) (d : SimplexCategoryᵒᵖ) (σ : K.obj d) :
    Sigma.ι (fun _ : K.obj d => X.obj d) σ ≫ (collapse K X).app d = 𝟙 _ :=
  Sigma.ι_comp_desc _ _

@[reassoc]
theorem duplicate_ι (K : SSet.{w}) [∀ d, Finite (K.obj d)]
    (X : SimplicialObject A) (d : SimplexCategoryᵒᵖ) (σ : K.obj d) :
    Sigma.ι (fun _ : K.obj d => X.obj d) σ ≫ (duplicate K X).app d =
      Sigma.ι (fun _ : K.obj d => X.obj d) σ ≫
      Sigma.ι (fun _ : K.obj d => (tensor K X).obj d) σ :=
  Sigma.ι_comp_desc _ _

theorem tensorMap_id (K : SSet.{w}) [∀ d, Finite (K.obj d)] (X : SimplicialObject A) :
    tensorMap (𝟙 K) (𝟙 X) = 𝟙 (tensor K X) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  rw [tensorMap_ι]
  simp

theorem tensorMap_comp {K L M : SSet.{w}}
    [∀ d, Finite (K.obj d)] [∀ d, Finite (L.obj d)] [∀ d, Finite (M.obj d)]
    (h : K ⟶ L) (k : L ⟶ M) {X Y Z : SimplicialObject A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tensorMap (h ≫ k) (f ≫ g) = tensorMap h f ≫ tensorMap k g := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  rw [tensorMap_ι]
  simp only [NatTrans.comp_app, Category.assoc, tensorMap_ι_assoc, tensorMap_ι,
    ConcreteCategory.comp_apply]

/-- The endofunctor `X ↦ tensor K X` on `SimplicialObject A`. -/
noncomputable abbrev tensorFunctor (K : SSet.{w}) [∀ d, Finite (K.obj d)] :
    SimplicialObject A ⥤ SimplicialObject A where
  obj X := tensor K X
  map f := tensorMap (𝟙 K) f
  map_id X := tensorMap_id K X
  map_comp f g := by rw [← tensorMap_comp]; simp

theorem collapse_natural (K : SSet.{w}) [∀ d, Finite (K.obj d)]
    {X Y : SimplicialObject A} (f : X ⟶ Y) :
    (tensorFunctor K).map f ≫ collapse K Y = collapse K X ≫ f := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp only [tensorFunctor, NatTrans.comp_app, tensorMap_ι_assoc, collapse_ι_assoc,
    collapse_ι, Category.comp_id]

theorem duplicate_natural (K : SSet.{w}) [∀ d, Finite (K.obj d)]
    {X Y : SimplicialObject A} (f : X ⟶ Y) :
    (tensorFunctor K).map f ≫ duplicate K Y =
      duplicate K X ≫ (tensorFunctor K).map ((tensorFunctor K).map f) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [tensorFunctor, tensorMap, duplicate, Category.assoc]

theorem counit_outer (K : SSet.{w}) [∀ d, Finite (K.obj d)] (X : SimplicialObject A) :
    duplicate K X ≫ collapse K (tensor K X) = 𝟙 (tensor K X) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [duplicate, collapse, Category.assoc]

theorem counit_inner (K : SSet.{w}) [∀ d, Finite (K.obj d)] (X : SimplicialObject A) :
    duplicate K X ≫ (tensorFunctor K).map (collapse K X) = 𝟙 (tensor K X) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [tensorFunctor, tensorMap, duplicate, collapse, Category.assoc]

theorem coassoc (K : SSet.{w}) [∀ d, Finite (K.obj d)] (X : SimplicialObject A) :
    duplicate K X ≫ duplicate K (tensor K X) =
      duplicate K X ≫ (tensorFunctor K).map (duplicate K X) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [tensorFunctor, tensorMap, duplicate, Category.assoc]

/-- Evaluation on the genuine identity label `id_n : Δ[n]_n` of a constant stalk tensor. -/
noncomputable def constantStalkEval
    (P : A) (X : SimplicialObject A) (n : SimplexCategory)
    (f : tensor (SSet.stdSimplex.{w}.obj n)
        ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ X) :
    P ⟶ X.obj (op n) :=
  Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj n).obj (op n) => P)
    (SSet.stdSimplex.objEquiv.symm (𝟙 n)) ≫ f.app (op n)

/-- Inverse to `constantStalkEval`, defined on each `σ`-tagged summand by `a ≫ X.map σ.op`. -/
noncomputable def constantStalkFromDegree
    (P : A) (X : SimplicialObject A) (n : SimplexCategory)
    (a : P ⟶ X.obj (op n)) :
    tensor (SSet.stdSimplex.{w}.obj n)
      ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ X where
  app d := Sigma.desc fun σ =>
    a ≫ X.map (SSet.stdSimplex.objEquiv σ).op
  naturality d e α := by
    apply Sigma.hom_ext
    intro σ
    simp only [tensor, Functor.const_obj_map,
      Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc]
    rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply,
      op_comp, CategoryTheory.Functor.map_comp]
    simp

@[reassoc]
theorem constantStalkFromDegree_ι
    (P : A) (X : SimplicialObject A) (n : SimplexCategory)
    (a : P ⟶ X.obj (op n)) (d : SimplexCategoryᵒᵖ)
    (σ : (SSet.stdSimplex.{w}.obj n).obj d) :
    Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj n).obj d => P) σ ≫
        (constantStalkFromDegree.{u, v, w} P X n a).app d =
      a ≫ X.map (SSet.stdSimplex.objEquiv σ).op :=
  Sigma.ι_comp_desc _ _

theorem constantStalkEval_from (P : A) (X : SimplicialObject A) (n : SimplexCategory)
    (a : P ⟶ X.obj (op n)) :
    constantStalkEval.{u, v, w} P X n (constantStalkFromDegree.{u, v, w} P X n a) = a := by
  unfold constantStalkEval
  rw [constantStalkFromDegree_ι]
  simp

theorem constantStalkFrom_eval (P : A) (X : SimplicialObject A) (n : SimplexCategory)
    (f : tensor (SSet.stdSimplex.{w}.obj n)
        ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ X) :
    constantStalkFromDegree.{u, v, w} P X n (constantStalkEval.{u, v, w} P X n f) = f := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  change Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj n).obj d => P) σ ≫ _ =
    Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj n).obj d => P) σ ≫ _
  rw [constantStalkFromDegree_ι]
  unfold constantStalkEval
  rw [Category.assoc, ← f.naturality]
  simp [SSet.stdSimplex.map_apply]

/-- Degree-`n` bijection between `tensor Δ[n] (const P) ⟶ X` and `P ⟶ X_n`. -/
noncomputable def constantStalkEquiv
    (P : A) (X : SimplicialObject A) (n : SimplexCategory) :
    (tensor (SSet.stdSimplex.{w}.obj n) ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ X)
      ≃ (P ⟶ X.obj (op n)) where
  toFun := constantStalkEval P X n
  invFun := constantStalkFromDegree P X n
  left_inv := constantStalkFrom_eval P X n
  right_inv := constantStalkEval_from P X n

theorem constantStalkEval_post (P : A) {X Y : SimplicialObject A} (n : SimplexCategory)
    (f : tensor (SSet.stdSimplex.{w}.obj n)
        ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ X) (g : X ⟶ Y) :
    constantStalkEval.{u, v, w} P Y n (f ≫ g) =
      constantStalkEval.{u, v, w} P X n f ≫ g.app (op n) := by
  simp only [constantStalkEval, NatTrans.comp_app, Category.assoc]

theorem constantStalkEval_parameter (P : A) (X : SimplicialObject A)
    {l n : SimplexCategory} (α : l ⟶ n)
    (f : tensor (SSet.stdSimplex.{w}.obj n) ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ X) :
    constantStalkEval.{u, v, w} P X l
      (tensorMap (SSet.stdSimplex.map α) (𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj P)) ≫ f) =
      constantStalkEval.{u, v, w} P X n f ≫ X.map α.op := by
  unfold constantStalkEval
  rw [NatTrans.comp_app]
  simp only [tensorMap, Sigma.ι_comp_desc_assoc, NatTrans.id_app, Category.id_comp,
    Category.assoc]
  rw [← f.naturality]
  simp
  congr 2

/-- Literal diagonal composition in the fixed-parameter coKleisli category. -/
noncomputable def coComp {K : SSet.{w}} [∀ d, Finite (K.obj d)]
    {X Y Z : SimplicialObject A} (f : tensor K X ⟶ Y) (g : tensor K Y ⟶ Z) :
    tensor K X ⟶ Z :=
  duplicate K X ≫ tensorMap (𝟙 K) f ≫ g

theorem coComp_left_id {K : SSet.{w}} [∀ d, Finite (K.obj d)]
    {X Y : SimplicialObject A} (f : tensor K X ⟶ Y) :
    coComp (collapse K X) f = f := by
  unfold coComp
  rw [← Category.assoc]
  change (duplicate K X ≫ (tensorFunctor K).map (collapse K X)) ≫ f = f
  rw [counit_inner, Category.id_comp]

theorem coComp_right_id {K : SSet.{w}} [∀ d, Finite (K.obj d)]
    {X Y : SimplicialObject A} (f : tensor K X ⟶ Y) :
    coComp f (collapse K Y) = f := by
  unfold coComp
  change duplicate K X ≫ ((tensorFunctor K).map f ≫ collapse K Y) = f
  rw [collapse_natural, ← Category.assoc, counit_outer, Category.id_comp]

theorem coComp_assoc {K : SSet.{w}} [∀ d, Finite (K.obj d)]
    {W X Y Z : SimplicialObject A} (f : tensor K W ⟶ X) (g : tensor K X ⟶ Y)
    (h : tensor K Y ⟶ Z) :
    coComp (coComp f g) h = coComp f (coComp g h) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [coComp, tensorMap, duplicate, Category.assoc]

/-- Parameter restriction along `h : K ⟶ L`. -/
noncomputable def parameter {K L : SSet.{w}}
    [∀ d, Finite (K.obj d)] [∀ d, Finite (L.obj d)] (h : K ⟶ L)
    {X Y : SimplicialObject A} (f : tensor L X ⟶ Y) :
    tensor K X ⟶ Y :=
  tensorMap h (𝟙 X) ≫ f

theorem parameter_id {K : SSet.{w}} [∀ d, Finite (K.obj d)]
    {X Y : SimplicialObject A} (f : tensor K X ⟶ Y) :
    parameter (𝟙 K) f = f := by
  rw [parameter, tensorMap_id, Category.id_comp]

theorem parameter_comp {K L M : SSet.{w}}
    [∀ d, Finite (K.obj d)] [∀ d, Finite (L.obj d)] [∀ d, Finite (M.obj d)]
    (h : K ⟶ L) (k : L ⟶ M) {X Y : SimplicialObject A} (f : tensor M X ⟶ Y) :
    parameter (h ≫ k) f = parameter h (parameter k f) := by
  unfold parameter
  rw [← Category.assoc, ← tensorMap_comp, Category.id_comp]

theorem parameter_collapse {K L : SSet.{w}}
    [∀ d, Finite (K.obj d)] [∀ d, Finite (L.obj d)] (h : K ⟶ L)
    (X : SimplicialObject A) :
    parameter h (collapse L X) = collapse K X := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [parameter, tensorMap, collapse]

theorem parameter_coComp {K L : SSet.{w}}
    [∀ d, Finite (K.obj d)] [∀ d, Finite (L.obj d)] (h : K ⟶ L)
    {X Y Z : SimplicialObject A} (f : tensor L X ⟶ Y) (g : tensor L Y ⟶ Z) :
    parameter h (coComp f g) = coComp (parameter h f) (parameter h g) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [parameter, coComp, tensorMap, duplicate, Category.assoc]

theorem constantStalkEval_coComp (P : A) (n : SimplexCategory)
    {X Y : SimplicialObject A}
    (f : tensor (SSet.stdSimplex.{w}.obj n) ((Functor.const SimplexCategoryᵒᵖ).obj P) ⟶ X)
    (g : tensor (SSet.stdSimplex.{w}.obj n) X ⟶ Y) :
    constantStalkEval.{u, v, w} P Y n (coComp f g) =
      constantStalkEval.{u, v, w} P X n f ≫
      Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj n).obj (op n) => X.obj (op n))
        (SSet.stdSimplex.objEquiv.symm (𝟙 n)) ≫ g.app (op n) := by
  simp [constantStalkEval, coComp, tensorMap, duplicate, Category.assoc]

/-- Simplicial mapping object `mapping X Y` with `n`-simplices `tensor Δ[n] X ⟶ Y`.
The parameter universe `w` is independent of the Hom universe `v`. -/
noncomputable abbrev mapping (X Y : SimplicialObject A) : SSet.{v} where
  obj d := (tensor (SSet.stdSimplex.{w}.obj d.unop) X ⟶ Y)
  map {d e} h := ↾fun f => parameter (SSet.stdSimplex.map h.unop) f
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro f
    change parameter (SSet.stdSimplex.map (𝟙 d.unop)) f = f
    rw [CategoryTheory.Functor.map_id]
    exact parameter_id f
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro f
    change parameter (SSet.stdSimplex.map (k.unop ≫ h.unop)) f =
      parameter (SSet.stdSimplex.map k.unop) (parameter (SSet.stdSimplex.map h.unop) f)
    rw [CategoryTheory.Functor.map_comp]
    exact parameter_comp _ _ f

open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

/-- Simplicial composition `mapping X Y ⊗ mapping Y Z ⟶ mapping X Z`. -/
noncomputable def mappingComp (X Y Z : SimplicialObject A) :
    mapping.{u, v, w} X Y ⊗ mapping.{u, v, w} Y Z ⟶ mapping.{u, v, w} X Z where
  app d := ↾fun x => coComp x.1 x.2
  naturality d e h := by
    apply ConcreteCategory.hom_ext
    intro x
    change coComp (parameter (SSet.stdSimplex.map h.unop) x.1)
      (parameter (SSet.stdSimplex.map h.unop) x.2) =
      parameter (SSet.stdSimplex.map h.unop) (coComp x.1 x.2)
    exact (parameter_coComp _ _ _).symm

/-- Simplicial identity `𝟙_ SSet.{v} ⟶ mapping X X`. -/
noncomputable def mappingUnit (X : SimplicialObject A) :
    𝟙_ SSet.{v} ⟶ mapping.{u, v, w} X X where
  app d := ↾fun _ => collapse (SSet.stdSimplex.{w}.obj d.unop) X
  naturality d e h := by
    apply ConcreteCategory.hom_ext
    intro x
    change collapse (SSet.stdSimplex.{w}.obj e.unop) X =
      parameter (SSet.stdSimplex.map h.unop) (collapse (SSet.stdSimplex.{w}.obj d.unop) X)
    exact (parameter_collapse _ _).symm

theorem mapping_assoc (W X Y Z : SimplicialObject A) :
    (mappingComp.{u, v, w} W X Y ▷ mapping.{u, v, w} Y Z) ≫ mappingComp.{u, v, w} W Y Z =
      (α_ (mapping.{u, v, w} W X) (mapping.{u, v, w} X Y) (mapping.{u, v, w} Y Z)).hom ≫
      (mapping.{u, v, w} W X ◁ mappingComp.{u, v, w} X Y Z) ≫ mappingComp.{u, v, w} W X Z := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change coComp (coComp x.1.1 x.1.2) x.2 = coComp x.1.1 (coComp x.1.2 x.2)
  exact coComp_assoc _ _ _

theorem mapping_left_unit (X Y : SimplicialObject A) :
    mappingUnit.{u, v, w} X ▷ mapping.{u, v, w} X Y ≫ mappingComp.{u, v, w} X X Y =
      (λ_ (mapping.{u, v, w} X Y)).hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change coComp (collapse (SSet.stdSimplex.{w}.obj d.unop) X) x.2 = x.2
  exact coComp_left_id _

theorem mapping_right_unit (X Y : SimplicialObject A) :
    mapping.{u, v, w} X Y ◁ mappingUnit.{u, v, w} Y ≫ mappingComp.{u, v, w} X Y Y =
      (ρ_ (mapping.{u, v, w} X Y)).hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change coComp x.1 (collapse (SSet.stdSimplex.{w}.obj d.unop) Y) = x.1
  exact coComp_right_id _

/-- Degreewise covariant Hom simplicial set `[n] ↦ (P ⟶ X_n)`. -/
noncomputable abbrev degreeHom (P : A) (X : SimplicialObject A) : SSet.{v} where
  obj d := P ⟶ X.obj d
  map {d e} h := ↾fun f => f ≫ X.map h
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro f
    change f ≫ X.map (𝟙 d) = f
    rw [X.map_id, Category.comp_id]
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro f
    change f ≫ X.map (h ≫ k) = (f ≫ X.map h) ≫ X.map k
    rw [X.map_comp, Category.assoc]

/-- Natural isomorphism of simplicial sets `mapping (const P) X ≅ degreeHom P X`. -/
noncomputable def stalkMappingIso (P : A) (X : SimplicialObject A) :
    mapping.{u, v, w} ((Functor.const SimplexCategoryᵒᵖ).obj P) X ≅ degreeHom P X where
  hom := {
    app := fun d => ↾fun f => constantStalkEval.{u, v, w} P X d.unop f
    naturality := by
      intro d e h
      apply ConcreteCategory.hom_ext
      intro f
      change constantStalkEval.{u, v, w} P X e.unop (parameter (SSet.stdSimplex.map h.unop) f) =
        constantStalkEval.{u, v, w} P X d.unop f ≫ X.map h
      exact constantStalkEval_parameter P X h.unop f
  }
  inv := {
    app := fun d => ↾fun a => constantStalkFromDegree.{u, v, w} P X d.unop a
    naturality := by
      intro d e h
      apply ConcreteCategory.hom_ext
      intro a
      change constantStalkFromDegree.{u, v, w} P X e.unop (a ≫ X.map h) =
        parameter (SSet.stdSimplex.map h.unop) (constantStalkFromDegree.{u, v, w} P X d.unop a)
      apply (constantStalkEquiv.{u, v, w} P X e.unop).injective
      change constantStalkEval.{u, v, w} P X e.unop
        (constantStalkFromDegree.{u, v, w} P X e.unop (a ≫ X.map h)) =
        constantStalkEval.{u, v, w} P X e.unop
          (parameter (SSet.stdSimplex.map h.unop) (constantStalkFromDegree.{u, v, w} P X d.unop a))
      rw [constantStalkEval_from, parameter, constantStalkEval_parameter, constantStalkEval_from]
      rfl
  }
  hom_inv_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro f
    exact constantStalkFrom_eval P X d.unop f
  inv_hom_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    exact constantStalkEval_from.{u, v, w} P X d.unop a

/-- Postcomposition map on `mapping X -` induced by `g : Y ⟶ Z`. -/
noncomputable def mappingPost {X Y Z : SimplicialObject A} (g : Y ⟶ Z) :
    mapping.{u, v, w} X Y ⟶ mapping.{u, v, w} X Z where
  app d := ↾fun f => f ≫ g
  naturality d e h := by
    apply ConcreteCategory.hom_ext
    intro f
    change parameter (SSet.stdSimplex.map h.unop) f ≫ g =
      parameter (SSet.stdSimplex.map h.unop) (f ≫ g)
    simp [parameter, Category.assoc]

/-- Postcomposition map on `degreeHom P -` induced by `g : X ⟶ Y`. -/
noncomputable def degreeHomMap (P : A) {X Y : SimplicialObject A} (g : X ⟶ Y) :
    degreeHom P X ⟶ degreeHom P Y where
  app d := ↾fun a => a ≫ g.app d
  naturality d e h := by
    apply ConcreteCategory.hom_ext
    intro a
    change (a ≫ X.map h) ≫ g.app e = (a ≫ g.app d) ≫ Y.map h
    simp [Category.assoc, g.naturality]

theorem stalkMappingIso_hom_naturality (P : A) {X Y : SimplicialObject A} (g : X ⟶ Y) :
    (stalkMappingIso.{u, v, w} P X).hom ≫ degreeHomMap P g =
      mappingPost.{u, v, w} g ≫ (stalkMappingIso.{u, v, w} P Y).hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro f
  change constantStalkEval.{u, v, w} P X d.unop f ≫ g.app d =
    constantStalkEval.{u, v, w} P Y d.unop (f ≫ g)
  exact (constantStalkEval_post P d.unop f g).symm

/-- Bundled `SSet.{v}`-enrichment of `SimplicialObject A` using finite copowers. -/
noncomputable abbrev enrichment : EnrichedCategory SSet.{v} (SimplicialObject A) where
  Hom := mapping.{u, v, w}
  id := mappingUnit.{u, v, w}
  comp := mappingComp.{u, v, w}
  id_comp X Y := by rw [mapping_left_unit, Iso.inv_hom_id]
  comp_id X Y := by rw [mapping_right_unit, Iso.inv_hom_id]
  assoc W X Y Z := by rw [mapping_assoc, Iso.inv_hom_id_assoc]

/-- The unique tag in `Δ[0]_d`. -/
def zeroTag (d : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.{w}.obj ⦋0⦌).obj d :=
  SSet.stdSimplex.objEquiv.symm (default : d.unop ⟶ ⦋0⦌)

theorem zeroTag_unique {d : SimplexCategoryᵒᵖ}
    (σ : (SSet.stdSimplex.{w}.obj ⦋0⦌).obj d) : σ = zeroTag d := by
  apply SSet.stdSimplex.objEquiv.injective
  exact Subsingleton.elim _ _

/-- Inclusion of a simplicial object `X` into `tensor Δ[n] X` at vertex `k : Fin (n.len + 1)`. -/
noncomputable def vertexSection (n : SimplexCategory) (k : Fin (n.len + 1))
    (X : SimplicialObject A) :
    X ⟶ tensor (SSet.stdSimplex.{w}.obj n) X where
  app d := Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj n).obj d => X.obj d)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop n k))
  naturality d e h := by
    simp only [tensor, Sigma.ι_comp_desc]
    congr 2

theorem vertexSection_comp_collapse (n : SimplexCategory) (k : Fin (n.len + 1))
    (X : SimplicialObject A) :
    vertexSection.{u, v, w} n k X ≫ collapse (SSet.stdSimplex.{w}.obj n) X = 𝟙 X := by
  apply NatTrans.ext
  funext d
  simp [vertexSection, collapse]

/-- The unique section `X ⟶ tensor Δ[0] X`. -/
noncomputable def zeroSection (X : SimplicialObject A) :
    X ⟶ tensor (SSet.stdSimplex.{w}.obj ⦋0⦌) X where
  app d := Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj ⦋0⦌).obj d => X.obj d) (zeroTag d)
  naturality d e h := by
    simp [tensor]
    congr 1

theorem zeroSection_collapse (X : SimplicialObject A) :
    zeroSection.{u, v, w} X ≫ collapse (SSet.stdSimplex.{w}.obj ⦋0⦌) X = 𝟙 X := by
  apply NatTrans.ext
  funext d
  simp [zeroSection, collapse]

theorem zeroCollapse_section (X : SimplicialObject A) :
    collapse (SSet.stdSimplex.{w}.obj ⦋0⦌) X ≫ zeroSection.{u, v, w} X =
      𝟙 (tensor (SSet.stdSimplex.{w}.obj ⦋0⦌) X) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [zeroSection, collapse, zeroTag_unique σ]

/-- Canonical isomorphism `tensor Δ[0] X ≅ X`. -/
noncomputable def zeroTensorIso (X : SimplicialObject A) :
    tensor (SSet.stdSimplex.{w}.obj ⦋0⦌) X ≅ X where
  hom := collapse _ _
  inv := zeroSection X
  hom_inv_id := zeroCollapse_section X
  inv_hom_id := zeroSection_collapse X

/-- Bijection between 0-simplices of `mapping X Y` and ordinary simplicial morphisms `X ⟶ Y`. -/
noncomputable def zeroHomEquiv (X Y : SimplicialObject A) :
    (mapping.{u, v, w} X Y).obj (op ⦋0⦌) ≃ (X ⟶ Y) where
  toFun f := zeroSection X ≫ f
  invFun f := collapse _ _ ≫ f
  left_inv f := by
    change collapse (SSet.stdSimplex.{w}.obj ⦋0⦌) X ≫ zeroSection X ≫ f = f
    rw [← Category.assoc, zeroCollapse_section, Category.id_comp]
  right_inv f := by
    change zeroSection X ≫ collapse (SSet.stdSimplex.{w}.obj ⦋0⦌) X ≫ f = f
    rw [← Category.assoc, zeroSection_collapse, Category.id_comp]

/-- Insertion of an ordinary morphism `f : X ⟶ Y` as a completely degenerate morphism in
`mapping X Y`. -/
noncomputable def ordinaryArrow {X Y : SimplicialObject A} (f : X ⟶ Y) :
    𝟙_ SSet.{v} ⟶ mapping.{u, v, w} X Y where
  app d := ↾fun _ => collapse (SSet.stdSimplex.{w}.obj d.unop) X ≫ f
  naturality d e h := by
    apply ConcreteCategory.hom_ext
    intro x
    change collapse (SSet.stdSimplex.{w}.obj e.unop) X ≫ f =
      parameter (SSet.stdSimplex.map h.unop) (collapse (SSet.stdSimplex.{w}.obj d.unop) X ≫ f)
    unfold parameter
    rw [← Category.assoc]
    change collapse _ X ≫ f = parameter (SSet.stdSimplex.map h.unop) (collapse _ X) ≫ f
    rw [parameter_collapse]

theorem ordinaryArrow_id (X : SimplicialObject A) :
    ordinaryArrow.{u, v, w} (𝟙 X) = mappingUnit.{u, v, w} X := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change collapse (SSet.stdSimplex.{w}.obj d.unop) X ≫ 𝟙 X =
    collapse (SSet.stdSimplex.{w}.obj d.unop) X
  exact Category.comp_id _

theorem degenerate_comp {K : SSet.{w}} [∀ d, Finite (K.obj d)]
    {X Y Z : SimplicialObject A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coComp (collapse K X ≫ f) (collapse K Y ≫ g) = collapse K X ≫ f ≫ g := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp [coComp, tensorMap, duplicate, collapse, Category.assoc]

theorem zeroHomEquiv_ordinary {X Y : SimplicialObject A} (f : X ⟶ Y) :
    zeroHomEquiv.{u, v, w} X Y ((ordinaryArrow.{u, v, w} f).app (op ⦋0⦌) PUnit.unit) = f := by
  change zeroSection X ≫ collapse (SSet.stdSimplex.{w}.obj ⦋0⦌) X ≫ f = f
  rw [← Category.assoc, zeroSection_collapse, Category.id_comp]

/-! ### 2. Locally Kan enrichment, cylinder homotopies, collapse contraction, and quasi-isos -/

/-- The monotone cut map `χ_i : ⦋n + 1⦌ ⟶ ⦋1⦌` sending `j ≤ i` to `0` and `j > i` to `1`. -/
def cutHom {n : ℕ} (i : Fin (n + 1)) : ⦋n + 1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun j => if j.val ≤ i.val then 0 else 1, by
    intro a b hab
    dsimp
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Fin.zero_le _
    · have : a.val ≤ b.val := hab
      omega
    · exact le_rfl⟩

/-- The endpoint `0` of a simplicial cylinder `H : tensor Δ[1] X ⟶ Y`. -/
noncomputable def endpoint0 {X Y : SimplicialObject A}
    (H : tensor (SSet.stdSimplex.{w}.obj ⦋1⦌) X ⟶ Y) : X ⟶ Y :=
  vertexSection.{u, v, w} ⦋1⦌ 0 X ≫ H

/-- The endpoint `1` of a simplicial cylinder `H : tensor Δ[1] X ⟶ Y`. -/
noncomputable def endpoint1 {X Y : SimplicialObject A}
    (H : tensor (SSet.stdSimplex.{w}.obj ⦋1⦌) X ⟶ Y) : X ⟶ Y :=
  vertexSection.{u, v, w} ⦋1⦌ 1 X ≫ H

private lemma cutHom_δ_zero {n : ℕ} :
    SimplexCategory.δ (0 : Fin (n + 2)) ≫ cutHom (0 : Fin (n + 1)) =
      SimplexCategory.const ⦋n⦌ ⦋1⦌ 1 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change (if (Fin.succ j).val ≤ 0 then (0 : Fin 2) else 1) = 1
  simp

private lemma cutHom_δ_last {n : ℕ} :
    SimplexCategory.δ (Fin.last (n + 1)) ≫ cutHom (Fin.last n) =
      SimplexCategory.const ⦋n⦌ ⦋1⦌ 0 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change (if ((Fin.last (n + 1)).succAbove j).val ≤ n then (0 : Fin 2) else 1) = 0
  rw [Fin.succAbove_last]
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  simp [hj]

private lemma cutHom_δ_castSucc_of_le {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hij : i ≤ j.castSucc) :
    SimplexCategory.δ i.castSucc ≫ cutHom j.succ = cutHom j := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  change (if (i.castSucc.succAbove k).val ≤ j.succ.val then (0 : Fin 2) else 1) =
    if k.val ≤ j.val then 0 else 1
  by_cases hki : k.castSucc < i.castSucc
  · rw [Fin.succAbove_of_castSucc_lt _ _ hki]
    have h1 : k.val ≤ j.val := by
      have : k.val < i.val := hki
      have : i.val ≤ j.val := hij
      omega
    have h2 : k.val ≤ j.val + 1 := by omega
    simp [h1, h2]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hki)]
    simp [Fin.val_succ]

private lemma cutHom_δ_castSucc_succ {n : ℕ} (j : Fin (n + 1)) :
    SimplexCategory.δ j.castSucc.succ ≫ cutHom j.succ =
      SimplexCategory.δ j.castSucc.succ ≫ cutHom j.castSucc := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  change (if (j.castSucc.succ.succAbove k).val ≤ j.succ.val then (0 : Fin 2) else 1) =
    if (j.castSucc.succ.succAbove k).val ≤ j.castSucc.val then 0 else 1
  by_cases hkj : k.castSucc < j.castSucc.succ
  · rw [Fin.succAbove_of_castSucc_lt _ _ hkj]
    have h1 : k.val ≤ j.val := by
      have : k.val < j.val + 1 := hkj
      omega
    have h2 : k.val ≤ j.val + 1 := by omega
    simp [h1, h2]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hkj)]
    have h1 : ¬ (k.val + 1 ≤ j.val + 1) := by
      have : j.val + 1 ≤ k.val := le_of_not_gt hkj
      omega
    have h2 : ¬ (k.val + 1 ≤ j.val) := by omega
    simp [h1, h2]

private lemma cutHom_δ_succ_of_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hji : j.castSucc < i) :
    SimplexCategory.δ i.succ ≫ cutHom j.castSucc = cutHom j := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  change (if (i.succ.succAbove k).val ≤ j.castSucc.val then (0 : Fin 2) else 1) =
    if k.val ≤ j.val then 0 else 1
  by_cases hki : k.castSucc < i.succ
  · rw [Fin.succAbove_of_castSucc_lt _ _ hki]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hki)]
    have h1 : ¬ (k.val + 1 ≤ j.val) := by
      have : j.val < i.val := hji
      have : i.val + 1 ≤ k.val := le_of_not_gt hki
      omega
    have h2 : ¬ (k.val ≤ j.val) := by
      have : j.val < i.val := hji
      have : i.val + 1 ≤ k.val := le_of_not_gt hki
      omega
    simp [h1, h2]

private lemma cutHom_σ_castSucc_of_le {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    SimplexCategory.σ i.castSucc ≫ cutHom j = cutHom j.succ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  change (if (i.castSucc.predAbove k).val ≤ j.val then (0 : Fin 2) else 1) =
    if k.val ≤ j.succ.val then 0 else 1
  by_cases hki : k ≤ i.castSucc.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ hki]
    have h1 : k.val ≤ j.val := by
      have : k.val ≤ i.val := hki
      have : i.val ≤ j.val := hij
      omega
    have h2 : k.val ≤ j.val + 1 := by omega
    simp [h1, h2]
  · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hki)]
    have hpos : 0 < k.val := by
      have : i.val < k.val := lt_of_not_ge hki
      omega
    have hiff : k.val - 1 ≤ j.val ↔ k.val ≤ j.val + 1 := by omega
    simp [Fin.val_pred, hiff]

private lemma cutHom_σ_succ_of_le {n : ℕ} (i j : Fin (n + 1)) (hji : j ≤ i) :
    SimplexCategory.σ i.succ ≫ cutHom j = cutHom j.castSucc := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  change (if (i.succ.predAbove k).val ≤ j.val then (0 : Fin 2) else 1) =
    if k.val ≤ j.castSucc.val then 0 else 1
  by_cases hki : k ≤ i.succ.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ hki]
    rfl
  · rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge hki)]
    have h1 : ¬ (k.val - 1 ≤ j.val) := by
      have : i.val + 1 < k.val := lt_of_not_ge hki
      have : j.val ≤ i.val := hji
      omega
    have h2 : ¬ (k.val ≤ j.val) := by
      have : i.val + 1 < k.val := lt_of_not_ge hki
      have : j.val ≤ i.val := hji
      omega
    simp [Fin.val_pred, h1, h2]

private lemma tensor_ι_comp_H_map {X Y : SimplicialObject A}
    (H : tensor (SSet.stdSimplex.{w}.obj ⦋1⦌) X ⟶ Y)
    {d e : SimplexCategoryᵒᵖ} (α : d ⟶ e) (φ : d.unop ⟶ ⦋1⦌) :
    Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj ⦋1⦌).obj d => X.obj d)
        (SSet.stdSimplex.objEquiv.symm φ) ≫ H.app d ≫ Y.map α =
      X.map α ≫
        Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj ⦋1⦌).obj e => X.obj e)
          (SSet.stdSimplex.objEquiv.symm (α.unop ≫ φ)) ≫ H.app e := by
  rw [← H.naturality α, ← Category.assoc]
  rw [tensor_ι_map (SSet.stdSimplex.{w}.obj ⦋1⦌) X α (SSet.stdSimplex.objEquiv.symm φ),
    Category.assoc]
  congr 2

/-- Combinatorial `SimplicialObject.Homotopy` extracted from a simplicial cylinder
`H : tensor Δ[1] X ⟶ Y` between its vertex endpoints `endpoint0 H` and `endpoint1 H`. -/
noncomputable def cylinderHomotopy {X Y : SimplicialObject A}
    (H : tensor (SSet.stdSimplex.{w}.obj ⦋1⦌) X ⟶ Y) :
    SimplicialObject.Homotopy (endpoint0.{u, v, w} H) (endpoint1.{u, v, w} H) where
  h {n} i :=
    X.σ i ≫
      Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj ⦋1⦌).obj (op ⦋n + 1⦌) => X _⦋n + 1⦌)
        (SSet.stdSimplex.objEquiv.symm (cutHom i)) ≫ H.app (op ⦋n + 1⦌)
  h_zero_comp_δ_zero n := by
    simp only [SimplicialObject.δ, Category.assoc]
    rw [tensor_ι_comp_H_map, ← Category.assoc]
    have hδσ : X.σ (0 : Fin (n + 1)) ≫ X.map (SimplexCategory.δ 0).op = 𝟙 (X _⦋n⦌) :=
      X.δ_comp_σ_self (i := 0)
    rw [hδσ, Category.id_comp]
    have hcut : (SimplexCategory.δ (0 : Fin (n + 2))).op.unop ≫ cutHom (0 : Fin (n + 1)) =
        SimplexCategory.const ⦋n⦌ ⦋1⦌ 1 := cutHom_δ_zero
    rw [hcut]
    rfl
  h_last_comp_δ_last n := by
    simp only [SimplicialObject.δ, Category.assoc]
    rw [tensor_ι_comp_H_map, ← Category.assoc]
    have hδσ : X.σ (Fin.last n) ≫ X.map (SimplexCategory.δ (Fin.last (n + 1))).op = 𝟙 (X _⦋n⦌) :=
      X.δ_comp_σ_succ (i := Fin.last n)
    rw [hδσ, Category.id_comp]
    have hcut : (SimplexCategory.δ (Fin.last (n + 1))).op.unop ≫ cutHom (Fin.last n) =
        SimplexCategory.const ⦋n⦌ ⦋1⦌ 0 := cutHom_δ_last
    rw [hcut]
    rfl
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    simp only [SimplicialObject.δ, Category.assoc]
    rw [tensor_ι_comp_H_map, ← Category.assoc]
    have hδσ : X.σ j.succ ≫ X.map (SimplexCategory.δ i.castSucc).op = X.δ i ≫ X.σ j :=
      X.δ_comp_σ_of_le hij
    rw [hδσ, Category.assoc]
    have hcut : (SimplexCategory.δ i.castSucc).op.unop ≫ cutHom j.succ = cutHom j :=
      cutHom_δ_castSucc_of_le i j hij
    rw [hcut]
    rfl
  h_succ_comp_δ_castSucc_succ j := by
    simp only [SimplicialObject.δ, Category.assoc]
    have h1 : X.σ j.succ ≫ X.map (SimplexCategory.δ j.castSucc.succ).op = 𝟙 _ :=
      X.δ_comp_σ_self (i := j.succ)
    have h2 : X.σ j.castSucc ≫ X.map (SimplexCategory.δ j.castSucc.succ).op = 𝟙 _ :=
      X.δ_comp_σ_succ (i := j.castSucc)
    rw [tensor_ι_comp_H_map, ← Category.assoc, h1, Category.id_comp,
      tensor_ι_comp_H_map, ← Category.assoc, h2, Category.id_comp]
    have hcut : (SimplexCategory.δ j.castSucc.succ).op.unop ≫ cutHom j.succ =
        (SimplexCategory.δ j.castSucc.succ).op.unop ≫ cutHom j.castSucc :=
      cutHom_δ_castSucc_succ j
    rw [hcut]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    simp only [SimplicialObject.δ, Category.assoc]
    rw [tensor_ι_comp_H_map, ← Category.assoc]
    have hδσ : X.σ j.castSucc ≫ X.map (SimplexCategory.δ i.succ).op = X.δ i ≫ X.σ j :=
      X.δ_comp_σ_of_gt hji
    rw [hδσ, Category.assoc]
    have hcut : (SimplexCategory.δ i.succ).op.unop ≫ cutHom j.castSucc = cutHom j :=
      cutHom_δ_succ_of_lt i j hji
    rw [hcut]
    rfl
  h_comp_σ_castSucc_of_le i j hij := by
    simp only [SimplicialObject.σ, Category.assoc]
    rw [tensor_ι_comp_H_map, ← Category.assoc]
    have hσσ : X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.σ i.castSucc).op =
        X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.σ j.succ).op :=
      X.σ_comp_σ hij
    rw [hσσ, Category.assoc]
    have hcut : (SimplexCategory.σ i.castSucc).op.unop ≫ cutHom j = cutHom j.succ :=
      cutHom_σ_castSucc_of_le i j hij
    rw [hcut]
  h_comp_σ_succ_of_lt i j hji := by
    simp only [SimplicialObject.σ, Category.assoc]
    rw [tensor_ι_comp_H_map, ← Category.assoc]
    have hσσ : X.map (SimplexCategory.σ j).op ≫ X.map (SimplexCategory.σ i.succ).op =
        X.map (SimplexCategory.σ i).op ≫ X.map (SimplexCategory.σ j.castSucc).op :=
      (X.σ_comp_σ hji).symm
    rw [hσσ, Category.assoc]
    have hcut : (SimplexCategory.σ i.succ).op.unop ≫ cutHom j = cutHom j.castSucc :=
      cutHom_σ_succ_of_le i j hji
    rw [hcut]

/-- Pointwise contraction of a simplex `σ : d ⟶ n` to vertex `0` controlled by `τ : d ⟶ ⦋1⦌`:
`j ↦ if τ j = 0 then 0 else σ j`. -/
def contractHom {d n : SimplexCategory} (σ : d ⟶ n) (τ : d ⟶ ⦋1⦌) : d ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun j => if τ.toOrderHom j = 0 then 0 else σ.toOrderHom j, by
    intro a b hab
    dsimp
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Fin.zero_le _
    · have hτ : τ.toOrderHom a ≤ τ.toOrderHom b := τ.toOrderHom.monotone hab
      rw [hb] at hτ
      exact absurd (le_antisymm hτ (Fin.zero_le _)) ha
    · exact σ.toOrderHom.monotone hab⟩

/-- Explicit simplicial cylinder contracting `tensor Δ[n] X` to vertex `0`:
its `0`-endpoint is `collapse Δ[n] X ≫ vertexSection n 0 X` and its `1`-endpoint is `𝟙`. -/
noncomputable def collapseContraction (n : SimplexCategory) (X : SimplicialObject A) :
    tensor (SSet.stdSimplex.{w}.obj ⦋1⦌) (tensor (SSet.stdSimplex.{w}.obj n) X) ⟶
      tensor (SSet.stdSimplex.{w}.obj n) X where
  app d := Sigma.desc fun τ => Sigma.desc fun σ =>
    Sigma.ι (fun _ : (SSet.stdSimplex.{w}.obj n).obj d => X.obj d)
      (SSet.stdSimplex.objEquiv.symm
        (contractHom (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ)))
  naturality d e α := by
    apply Sigma.hom_ext
    intro τ
    apply Sigma.hom_ext
    intro σ
    simp only [tensor, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc]
    congr 2

theorem endpoint0_collapseContraction (n : SimplexCategory) (X : SimplicialObject A) :
    endpoint0.{u, v, w} (collapseContraction.{u, v, w} n X) =
      collapse (SSet.stdSimplex.{w}.obj n) X ≫ vertexSection.{u, v, w} n 0 X := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp only [endpoint0, collapseContraction, vertexSection, collapse, NatTrans.comp_app,
    Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.id_comp]
  congr 1

theorem endpoint1_collapseContraction (n : SimplexCategory) (X : SimplicialObject A) :
    endpoint1.{u, v, w} (collapseContraction.{u, v, w} n X) =
      𝟙 (tensor (SSet.stdSimplex.{w}.obj n) X) := by
  apply NatTrans.ext
  funext d
  apply Sigma.hom_ext
  intro σ
  simp only [endpoint1, collapseContraction, vertexSection, NatTrans.comp_app,
    Sigma.ι_comp_desc, NatTrans.id_app, Category.comp_id]
  congr 1
  apply SSet.stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  change (if (1 : Fin 2) = 0 then (0 : Fin (n.len + 1)) else
    (SSet.stdSimplex.objEquiv σ).toOrderHom j) = (SSet.stdSimplex.objEquiv σ).toOrderHom j
  simp

/-- Combinatorial simplicial homotopy between `collapse Δ[n] X ≫ vertexSection n 0 X` and
`𝟙 (tensor Δ[n] X)`. -/
noncomputable def collapseSectionHomotopy (n : SimplexCategory) (X : SimplicialObject A) :
    SimplicialObject.Homotopy
      (collapse (SSet.stdSimplex.{w}.obj n) X ≫ vertexSection.{u, v, w} n 0 X)
      (𝟙 (tensor (SSet.stdSimplex.{w}.obj n) X)) := by
  rw [← endpoint0_collapseContraction n X, ← endpoint1_collapseContraction n X]
  exact cylinderHomotopy (collapseContraction.{u, v, w} n X)

end FiniteSimplicialCopower

section LocallyKanEnrichment

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteCoproducts A]

/-- Every finite-copower mapping simplicial set `mapping X Y` in a preadditive category with
finite coproducts is a simplicial abelian group, hence a Kan complex (Moore's theorem). -/
instance mapping_kanComplex (X Y : SimplicialObject A) :
    (mapping.{u, v, w} X Y).KanComplex := by
  let : ∀ d : SimplexCategoryᵒᵖ, AddGroup ((mapping.{u, v, w} X Y).obj d) := fun _ =>
    inferInstanceAs (AddGroup (_ ⟶ _))
  refine SSet.kanComplex_of_map_add fun {d e} h f g => ?_
  change parameter (SSet.stdSimplex.map h.unop) (f + g) =
    parameter (SSet.stdSimplex.map h.unop) f + parameter (SSet.stdSimplex.map h.unop) g
  unfold parameter
  exact Preadditive.comp_add (C := SimplicialObject A) _ _ _ _ f g

/-- Every degreewise Hom simplicial set `degreeHom P X` in a preadditive category is a Kan
complex. -/
instance degreeHom_kanComplex (P : A) (X : SimplicialObject A) :
    (degreeHom P X).KanComplex := by
  let : ∀ d : SimplexCategoryᵒᵖ, AddGroup ((degreeHom P X).obj d) := fun d =>
    inferInstanceAs (AddGroup (P ⟶ X.obj d))
  refine SSet.kanComplex_of_map_add fun {d e} h f g => ?_
  exact Preadditive.add_comp (C := A) P (X.obj d) (X.obj e) f g (X.map h)

/-- For any preadditive category `A` with finite coproducts, the finite-copower enrichment
`enrichment` on `SimplicialObject A` is a fibrant (locally Kan) simplicial category. -/
theorem isFibrantSimplicialCategory_enrichment :
    @IsFibrantSimplicialCategory.{v, max u v} (SimplicialObject A) enrichment.{u, v, w} :=
  fun X Y => mapping_kanComplex.{u, v, w} X Y

end LocallyKanEnrichment

section AbelianQuasiIso

variable {A : Type u} [Category.{v} A] [Abelian A]

private lemma quasiIso_of_homotopyEquiv {K L : ChainComplex A ℕ} (e : HomotopyEquiv K L) :
    QuasiIso e.hom := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨HomologicalComplex.homologyMap e.inv i, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp,
      e.homotopyHomInvId.homologyMap_eq i, HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp,
      e.homotopyInvHomId.homologyMap_eq i, HomologicalComplex.homologyMap_id]

/-- The natural inclusion `inclusionOfMooreComplexMap X : N(X) ⟶ K(X)` is a quasi-isomorphism. -/
instance quasiIso_inclusionOfMooreComplexMap (X : SimplicialObject A) :
    QuasiIso (inclusionOfMooreComplexMap X) :=
  quasiIso_of_homotopyEquiv DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex

/-- A morphism of simplicial objects in an abelian category induces a quasi-isomorphism on
normalized Moore complexes iff it induces a quasi-isomorphism on alternating face map complexes. -/
theorem quasiIso_normalizedMooreComplex_iff_alternatingFaceMapComplex
    {X Y : SimplicialObject A} (f : X ⟶ Y) :
    QuasiIso ((normalizedMooreComplex A).map f) ↔
      QuasiIso ((alternatingFaceMapComplex A).map f) := by
  have hnat : (normalizedMooreComplex A).map f ≫ inclusionOfMooreComplexMap Y =
      inclusionOfMooreComplexMap X ≫ (alternatingFaceMapComplex A).map f :=
    (inclusionOfMooreComplex A).naturality f
  rw [← quasiIso_iff_comp_right ((normalizedMooreComplex A).map f)
        (inclusionOfMooreComplexMap Y),
    hnat, quasiIso_iff_comp_left (inclusionOfMooreComplexMap X)]

/-- Combinatorially homotopic morphisms of simplicial objects induce equal maps on normalized
Moore homology in every degree. -/
theorem map_normalizedHomology_eq_of_homotopy {X Y : SimplicialObject A} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) (n : ℕ) :
    HomologicalComplex.homologyMap ((normalizedMooreComplex A).map f) n =
      HomologicalComplex.homologyMap ((normalizedMooreComplex A).map g) n := by
  have hmono : IsIso (HomologicalComplex.homologyMap (inclusionOfMooreComplexMap Y) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  have hnatf : (normalizedMooreComplex A).map f ≫ inclusionOfMooreComplexMap Y =
      inclusionOfMooreComplexMap X ≫ (alternatingFaceMapComplex A).map f :=
    (inclusionOfMooreComplex A).naturality f
  have hnatg : (normalizedMooreComplex A).map g ≫ inclusionOfMooreComplexMap Y =
      inclusionOfMooreComplexMap X ≫ (alternatingFaceMapComplex A).map g :=
    (inclusionOfMooreComplex A).naturality g
  rw [← cancel_mono (HomologicalComplex.homologyMap (inclusionOfMooreComplexMap Y) n),
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    hnatf, hnatg, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  congr 1
  exact H.map_homology_eq n

/-- Endpoints of a simplicial cylinder `H : tensor Δ[1] X ⟶ Y` induce equal maps on normalized
Moore homology in every degree. -/
theorem map_normalizedHomology_eq_of_cylinder {X Y : SimplicialObject A}
    (H : tensor (SSet.stdSimplex.{w}.obj ⦋1⦌) X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap ((normalizedMooreComplex A).map (endpoint0.{u, v, w} H)) n =
      HomologicalComplex.homologyMap ((normalizedMooreComplex A).map (endpoint1.{u, v, w} H)) n :=
  map_normalizedHomology_eq_of_homotopy (cylinderHomotopy H) n

/-- Homotopic morphisms of simplicial objects have equivalent normalized quasi-isomorphism
status. -/
theorem quasiIso_normalizedMooreComplex_iff_of_homotopy {X Y : SimplicialObject A} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) :
    QuasiIso ((normalizedMooreComplex A).map f) ↔
      QuasiIso ((normalizedMooreComplex A).map g) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
    map_normalizedHomology_eq_of_homotopy H]

/-- Endpoints of a simplicial cylinder `H : tensor Δ[1] X ⟶ Y` have equivalent normalized
quasi-isomorphism status. -/
theorem quasiIso_normalizedMooreComplex_iff_of_cylinder {X Y : SimplicialObject A}
    (H : tensor (SSet.stdSimplex.{w}.obj ⦋1⦌) X ⟶ Y) :
    QuasiIso ((normalizedMooreComplex A).map (endpoint0.{u, v, w} H)) ↔
      QuasiIso ((normalizedMooreComplex A).map (endpoint1.{u, v, w} H)) :=
  quasiIso_normalizedMooreComplex_iff_of_homotopy (cylinderHomotopy H)

/-- The collapse map `collapse Δ[n] X : tensor Δ[n] X ⟶ X` is a normalized quasi-isomorphism. -/
theorem quasiIso_normalizedMooreComplex_collapse (n : SimplexCategory)
    (X : SimplicialObject A) :
    QuasiIso ((normalizedMooreComplex A).map (collapse (SSet.stdSimplex.{w}.obj n) X)) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨HomologicalComplex.homologyMap
      ((normalizedMooreComplex A).map (vertexSection.{u, v, w} n 0 X)) i, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp,
      map_normalizedHomology_eq_of_homotopy (collapseSectionHomotopy.{u, v, w} n X) i,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp,
      vertexSection_comp_collapse, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

/-- The vertex-0 section `vertexSection n 0 X : X ⟶ tensor Δ[n] X` is a normalized
quasi-isomorphism. -/
theorem quasiIso_normalizedMooreComplex_vertexSection (n : SimplexCategory)
    (X : SimplicialObject A) :
    QuasiIso ((normalizedMooreComplex A).map (vertexSection.{u, v, w} n 0 X)) := by
  have : QuasiIso ((normalizedMooreComplex A).map (collapse (SSet.stdSimplex.{w}.obj n) X)) :=
    quasiIso_normalizedMooreComplex_collapse.{u, v, w} n X
  rw [← quasiIso_iff_comp_right _
    ((normalizedMooreComplex A).map (collapse (SSet.stdSimplex.{w}.obj n) X)),
    ← CategoryTheory.Functor.map_comp, vertexSection_comp_collapse,
    CategoryTheory.Functor.map_id]
  infer_instance

/-- For a classically projective object `P` in an arbitrary abelian category `A`, applying
`preadditiveCoyoneda.obj (op P) : A ⥤ AddCommGrpCat.{v}` degreewise preserves normalized
quasi-isomorphisms of simplicial objects. -/
theorem quasiIso_normalizedMooreComplex_preadditiveCoyoneda_map (P : A) [Projective P]
    {X Y : SimplicialObject A} (f : X ⟶ Y)
    [QuasiIso ((normalizedMooreComplex A).map f)] :
    QuasiIso ((normalizedMooreComplex AddCommGrpCat.{v}).map
      (((SimplicialObject.whiskering A AddCommGrpCat.{v}).obj
        (preadditiveCoyoneda.obj (op P))).map f)) := by
  let F : A ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op P)
  have : F.PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).1 inferInstance
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  have : QuasiIso ((alternatingFaceMapComplex A).map f) :=
    (quasiIso_normalizedMooreComplex_iff_alternatingFaceMapComplex f).1 inferInstance
  rw [quasiIso_normalizedMooreComplex_iff_alternatingFaceMapComplex]
  let e := alternatingFaceMapComplexCompMapHomologicalComplexIso F
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
      ((alternatingFaceMapComplex A).map f)) := inferInstance
  have hnat : (e.hom.app X) ≫
      (alternatingFaceMapComplex AddCommGrpCat.{v}).map
        (((SimplicialObject.whiskering A AddCommGrpCat.{v}).obj F).map f) =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        ((alternatingFaceMapComplex A).map f) ≫ e.hom.app Y :=
    (e.hom.naturality f).symm
  rw [← quasiIso_iff_comp_left (e.hom.app X), hnat, quasiIso_iff_comp_right _ (e.hom.app Y)]
  infer_instance

end AbelianQuasiIso

/-! ### 3. Reduced-sphere copower receiver and Dold–Kan identification -/

/-- Non-basepoint degree-`m` simplices of the reduced sphere `Δ[n]/∂Δ[n]`: epimorphisms
`⦋m⦌ ⟶ ⦋n⦌` in `SimplexCategory`. -/
abbrev Label (n m : ℕ) := { a : ⦋m⦌ ⟶ ⦋n⦌ // Epi a }

theorem label_finite (n m : ℕ) : Finite (Label n m) := inferInstance

/-- The unique top-dimensional non-basepoint label `id : ⦋n⦌ ⟶ ⦋n⦌`. -/
abbrev idLabel (n : ℕ) : Label n n := ⟨𝟙 _, inferInstance⟩

/-- The unique label in degree `n` is `idLabel n`. -/
theorem label_center_eq (n : ℕ) (a : Label n n) : a = idLabel n := by
  apply Subtype.ext
  let : Epi a.val := a.property
  exact SimplexCategory.eq_id_of_epi a.val

/-- Joint degeneracy tag `(i, b) ↦ σ_i ≫ b` from `Fin (m + 1) × Label n m` to `Label n (m + 1)`. -/
def degenTag (n m : ℕ) (p : Fin (m + 1) × Label n m) : Label n (m + 1) :=
  letI : Epi p.2.val := p.2.property
  ⟨SimplexCategory.σ p.1 ≫ p.2.val, inferInstance⟩

/-- Above degree `n`, every epimorphism `⦋m + 1⦌ ⟶ ⦋n⦌` factors through some degeneracy `σ_i`. -/
theorem degenTag_surj {n m : ℕ} (h : n < m + 1) : Function.Surjective (degenTag n m) := by
  intro a
  have hninj : ¬ Function.Injective a.val.toOrderHom := by
    intro hi
    let : Mono a.val := SimplexCategory.mono_iff_injective.2 hi
    exact (not_le_of_gt h) (SimplexCategory.le_of_mono a.val)
  obtain ⟨i, b, hb⟩ := SimplexCategory.eq_σ_comp_of_not_injective a.val hninj
  let : Epi a.val := a.property
  have : Epi (SimplexCategory.σ i ≫ b) := hb ▸ a.property
  have : Epi b := epi_of_epi (SimplexCategory.σ i) b
  exact ⟨(i, ⟨b, inferInstance⟩), Subtype.ext hb.symm⟩

/-- Explicit degreewise section of `degenTag n m` for `n < m + 1`. -/
noncomputable def degenTagSection {n m : ℕ} (h : n < m + 1) :
    Label n (m + 1) → Fin (m + 1) × Label n m :=
  fun a => Classical.choose (degenTag_surj h a)

theorem degenTagSection_spec {n m : ℕ} (h : n < m + 1) (a : Label n (m + 1)) :
    degenTag n m (degenTagSection h a) = a :=
  Classical.choose_spec (degenTag_surj h a)

namespace ReducedSphereModule

open SimplexCategory

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- Module-level reduced-sphere copower `B M n m = Label n m →₀ M`. -/
abbrev B (n m : ℕ) := Label n m →₀ M

/-- Original reduced copower restriction: precompose a label by `f` if the composite remains
epic, and send it to `0` otherwise. -/
noncomputable def restrict {n l m : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) :
    B M n m →ₗ[R] B M n l := by
  classical
  exact Finsupp.lsum ℕ (fun a : Label n m =>
    if h : Epi (f ≫ a.val) then Finsupp.lsingle ⟨f ≫ a.val, h⟩ else 0)

theorem restrict_single_of_epi {n l m : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌)
    (a : Label n m) (h : Epi (f ≫ a.val)) (x : M) :
    restrict R M f (Finsupp.single a x) = Finsupp.single ⟨f ≫ a.val, h⟩ x := by
  classical
  rw [restrict, Finsupp.lsum_single, dite_eq_left h, Finsupp.lsingle_apply]

theorem restrict_single_of_not_epi {n l m : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌)
    (a : Label n m) (h : ¬ Epi (f ≫ a.val)) (x : M) :
    restrict R M f (Finsupp.single a x) = 0 := by
  classical
  rw [restrict, Finsupp.lsum_single, dite_eq_right h, LinearMap.zero_apply]

theorem restrict_id (n m : ℕ) :
    restrict R M (n := n) (𝟙 ⦋m⦌) = LinearMap.id := by
  classical
  apply Finsupp.lhom_ext
  intro a x
  let : Epi a.val := a.property
  rw [restrict_single_of_epi R M _ a (inferInstance : Epi (𝟙 _ ≫ a.val))]
  change Finsupp.single ⟨𝟙 _ ≫ a.val, _⟩ x = Finsupp.single a x
  congr 1
  exact Subtype.ext (Category.id_comp a.val)

theorem restrict_comp {n k l m : ℕ} (f : ⦋l⦌ ⟶ ⦋m⦌) (g : ⦋k⦌ ⟶ ⦋l⦌) :
    restrict R M (n := n) (g ≫ f) =
      (restrict R M g).comp (restrict R M f) := by
  classical
  apply Finsupp.lhom_ext
  intro a x
  rw [LinearMap.comp_apply]
  by_cases h : Epi (f ≫ a.val)
  · rw [restrict_single_of_epi R M f a h x]
    by_cases h' : Epi (g ≫ (f ≫ a.val))
    · have h'' : Epi ((g ≫ f) ≫ a.val) := by simpa only [Category.assoc] using h'
      rw [restrict_single_of_epi R M _ a h'' x,
        restrict_single_of_epi R M g ⟨f ≫ a.val, h⟩ h' x]
      congr 1
    · have h'' : ¬ Epi ((g ≫ f) ≫ a.val) := by simpa only [Category.assoc] using h'
      rw [restrict_single_of_not_epi R M _ a h'' x,
        restrict_single_of_not_epi R M g ⟨f ≫ a.val, h⟩ h' x]
  · have h' : ¬ Epi ((g ≫ f) ≫ a.val) := by
      intro he
      let : Epi (g ≫ (f ≫ a.val)) := by simpa only [Category.assoc] using he
      exact h (epi_of_epi g (f ≫ a.val))
    rw [restrict_single_of_not_epi R M f a h x, map_zero,
      restrict_single_of_not_epi R M _ a h' x]

/-- Below degree `n`, `B M n m` vanishes because there are no epimorphisms `⦋m⦌ ⟶ ⦋n⦌`. -/
theorem below_zero {n m : ℕ} (h : m < n) (v : B M n m) : v = 0 := by
  apply Finsupp.ext
  intro a
  let : Epi a.val := a.property
  exact ((not_le_of_gt h) (le_of_epi a.val)).elim

/-- Linear equivalence `B M n n ≃ₗ[R] M` in the central degree `n`. -/
noncomputable def centerEquiv (n : ℕ) : B M n n ≃ₗ[R] M := by
  letI : Subsingleton (Label n n) := ⟨fun a b =>
    (label_center_eq n a).trans (label_center_eq n b).symm⟩
  exact { toAddEquiv := Finsupp.uniqueAddEquiv (idLabel n), map_smul' _ _ := rfl }

/-- Submodule of `B M n (m + 1)` generated by the images of all degeneracy restrictions. -/
noncomputable def degens (n m : ℕ) : Submodule R (B M n (m + 1)) :=
  ⨆ i : Fin (m + 1), LinearMap.range (restrict R M (n := n) (SimplexCategory.σ i))

/-- Joint degeneracy map on `Fin (m + 1) × Label n m →₀ M`. -/
noncomputable def combinedDeg (n m : ℕ) :
    (Fin (m + 1) × Label n m →₀ M) →ₗ[R] B M n (m + 1) :=
  Finsupp.lmapDomain M R (degenTag n m)

/-- Above degree `n`, the joint degeneracy map is degreewise split surjective. -/
theorem combinedDeg_split {n m : ℕ} (h : n < m + 1) :
    (combinedDeg R M n m).comp (Finsupp.lmapDomain M R (degenTagSection h)) =
      LinearMap.id := by
  rw [combinedDeg, ← Finsupp.lmapDomain_comp]
  have he : degenTag n m ∘ degenTagSection h = id := funext (degenTagSection_spec h)
  rw [he, Finsupp.lmapDomain_id]

theorem combinedDeg_on_tag {n m : ℕ} (i : Fin (m + 1)) (b : Label n m) (x : M) :
    combinedDeg R M n m (Finsupp.single (i, b) x) =
      restrict R M (SimplexCategory.σ i) (Finsupp.single b x) := by
  let : Epi b.val := b.property
  rw [combinedDeg, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    restrict_single_of_epi R M _ b (inferInstance : Epi (SimplexCategory.σ i ≫ b.val))]
  rfl

theorem degen_of_single {n m : ℕ} (h : n < m + 1) (a : Label n (m + 1)) (x : M) :
    Finsupp.single a x ∈ degens R M n m := by
  obtain ⟨⟨i, b⟩, hb⟩ := degenTag_surj h a
  let : Epi b.val := b.property
  have he : restrict R M (SimplexCategory.σ i)
      (Finsupp.single b x) = Finsupp.single a x := by
    rw [restrict_single_of_epi R M _ b (inferInstance : Epi (SimplexCategory.σ i ≫ b.val))]
    congr 1
  exact Submodule.mem_iSup_of_mem i ⟨Finsupp.single b x, he⟩

/-- Above degree `n`, the degeneracy submodule equals `⊤`. -/
theorem degens_top {n m : ℕ} (h : n < m + 1) : degens R M n m = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← Finsupp.sum_single v]
  exact Submodule.sum_mem _ fun a _ => degen_of_single R M h a (v a)

/-- In positive central degree `m + 1`, the degeneracy submodule vanishes (`⊥`). -/
theorem degens_center (m : ℕ) : degens R M (m + 1) m = ⊥ := by
  apply le_antisymm _ bot_le
  refine iSup_le fun i => ?_
  rintro x ⟨v, rfl⟩
  rw [below_zero M (Nat.lt_succ_self m) v, map_zero]
  exact Submodule.zero_mem _

/-- All faces of the positive central degree `m + 1` vanish. -/
theorem center_face_zero (m : ℕ) (i : Fin (m + 2)) (v : B M (m + 1) (m + 1)) :
    restrict R M (SimplexCategory.δ i) v = 0 :=
  below_zero M (Nat.lt_succ_self m) _

end ReducedSphereModule

section AbelianReducedSphere

variable {A : Type u} [Category.{v} A]

section Copower

variable [Preadditive A] [HasFiniteCoproducts A]

/-- The reduced-sphere simplicial object `B_k(M, n) = ⨁_{σ : ⦋k⦌ ↠ ⦋n⦌} M` in a preadditive
category with finite coproducts. -/
noncomputable abbrev reducedSphereCopower (n : ℕ) (M : A) : SimplicialObject A where
  obj d := ∐ fun _ : Label n d.unop.len => M
  map {d e} θ := by
    classical
    exact Sigma.desc fun a =>
      if h : Epi (θ.unop ≫ a.val) then
        Sigma.ι (fun _ : Label n e.unop.len => M) ⟨θ.unop ≫ a.val, h⟩
      else 0
  map_id d := by
    classical
    apply Sigma.hom_ext
    intro a
    let : Epi a.val := a.property
    have h : Epi ((𝟙 d).unop ≫ a.val) := by
      change Epi (𝟙 d.unop ≫ a.val)
      infer_instance
    rw [Sigma.ι_comp_desc, dite_eq_left h, Category.comp_id]
    congr 1
    exact Subtype.ext (Category.id_comp a.val)
  map_comp {d e f} θ η := by
    classical
    apply Sigma.hom_ext
    intro a
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    by_cases h : Epi (θ.unop ≫ a.val)
    · rw [dite_eq_left h, Sigma.ι_comp_desc]
      by_cases h' : Epi (η.unop ≫ θ.unop ≫ a.val)
      · have h'' : Epi ((θ ≫ η).unop ≫ a.val) := by
          simpa only [unop_comp, Category.assoc] using h'
        rw [dite_eq_left h'', dite_eq_left h']
        congr 1
      · have h'' : ¬ Epi ((θ ≫ η).unop ≫ a.val) := by
          simpa only [unop_comp, Category.assoc] using h'
        rw [dite_eq_right h'', dite_eq_right h']
    · have h'' : ¬ Epi ((θ ≫ η).unop ≫ a.val) := by
        intro he
        let : Epi (η.unop ≫ (θ.unop ≫ a.val)) := by
          simpa only [unop_comp, Category.assoc] using he
        exact h (epi_of_epi η.unop (θ.unop ≫ a.val))
      rw [dite_eq_right h, dite_eq_right h'', zero_comp]

@[reassoc]
theorem reducedSphereCopower_ι_map_of_epi (n : ℕ) (M : A) {d e : SimplexCategoryᵒᵖ}
    (θ : d ⟶ e) (a : Label n d.unop.len) (h : Epi (θ.unop ≫ a.val)) :
    Sigma.ι (fun _ : Label n d.unop.len => M) a ≫ (reducedSphereCopower n M).map θ =
      Sigma.ι (fun _ : Label n e.unop.len => M) ⟨θ.unop ≫ a.val, h⟩ := by
  classical
  change Sigma.ι _ a ≫ Sigma.desc _ = _
  rw [Sigma.ι_comp_desc, dite_eq_left h]

@[reassoc]
theorem reducedSphereCopower_ι_map_of_not_epi (n : ℕ) (M : A) {d e : SimplexCategoryᵒᵖ}
    (θ : d ⟶ e) (a : Label n d.unop.len) (h : ¬ Epi (θ.unop ≫ a.val)) :
    Sigma.ι (fun _ : Label n d.unop.len => M) a ≫ (reducedSphereCopower n M).map θ = 0 := by
  classical
  change Sigma.ι _ a ≫ Sigma.desc _ = 0
  rw [Sigma.ι_comp_desc, dite_eq_right h]

/-- Functorial action `M ↦ reducedSphereCopower n M : A ⥤ SimplicialObject A`. -/
noncomputable def reducedSphereCopowerFunctor (n : ℕ) : A ⥤ SimplicialObject A where
  obj := reducedSphereCopower n
  map {M N} f :=
    { app := fun d => Sigma.desc fun a => f ≫ Sigma.ι (fun _ : Label n d.unop.len => N) a
      naturality := fun d e θ => by
        apply Sigma.hom_ext
        intro a
        by_cases h : Epi (θ.unop ≫ a.val)
        · rw [reducedSphereCopower_ι_map_of_epi_assoc n M θ a h, Sigma.ι_comp_desc,
            Sigma.ι_comp_desc_assoc, Category.assoc,
            reducedSphereCopower_ι_map_of_epi n N θ a h]
        · rw [reducedSphereCopower_ι_map_of_not_epi_assoc n M θ a h, zero_comp,
            Sigma.ι_comp_desc_assoc, Category.assoc,
            reducedSphereCopower_ι_map_of_not_epi n N θ a h, comp_zero] }
  map_id M := by
    apply NatTrans.ext
    funext d
    apply Sigma.hom_ext
    intro a
    simp
  map_comp f g := by
    apply NatTrans.ext
    funext d
    apply Sigma.hom_ext
    intro a
    simp

/-- Degreewise joint degeneracy map into `(reducedSphereCopower n M) _⦋m + 1⦌`. -/
noncomputable def reducedSphereJointDeg (n m : ℕ) (M : A) :
    (∐ fun _ : Fin (m + 1) × Label n m => M) ⟶ (reducedSphereCopower n M) _⦋m + 1⦌ :=
  Sigma.desc fun p =>
    Sigma.ι (fun _ : Label n m => M) p.2 ≫ (reducedSphereCopower n M).σ p.1

/-- Explicit degreewise section of `reducedSphereJointDeg n m M` for `n < m + 1`. -/
noncomputable def reducedSphereJointDegSection {n m : ℕ} (h : n < m + 1) (M : A) :
    (reducedSphereCopower n M) _⦋m + 1⦌ ⟶ (∐ fun _ : Fin (m + 1) × Label n m => M) :=
  Sigma.desc fun a =>
    Sigma.ι (fun _ : Fin (m + 1) × Label n m => M) (degenTagSection h a)

theorem reducedSphereJointDegSection_comp {n m : ℕ} (h : n < m + 1) (M : A) :
    reducedSphereJointDegSection h M ≫ reducedSphereJointDeg n m M =
      𝟙 ((reducedSphereCopower n M) _⦋m + 1⦌) := by
  apply Sigma.hom_ext
  intro a
  rw [reducedSphereJointDegSection, Sigma.ι_comp_desc_assoc, reducedSphereJointDeg,
    Sigma.ι_comp_desc, Category.comp_id]
  let p := degenTagSection h a
  let : Epi p.2.val := p.2.property
  have hepi : Epi ((SimplexCategory.σ p.1).op.unop ≫ p.2.val) := by
    change Epi (SimplexCategory.σ p.1 ≫ p.2.val)
    infer_instance
  rw [SimplicialObject.σ, reducedSphereCopower_ι_map_of_epi n M (SimplexCategory.σ p.1).op p.2 hepi]
  congr 1
  exact degenTagSection_spec h a

/-- Above degree `n`, the joint degeneracy map on `reducedSphereCopower n M` is degreewise a
split epimorphism. -/
theorem reducedSphereJointDeg_isSplitEpi {n m : ℕ} (h : n < m + 1) (M : A) :
    IsSplitEpi (reducedSphereJointDeg n m M) :=
  ⟨⟨reducedSphereJointDegSection h M, reducedSphereJointDegSection_comp h M⟩⟩

end Copower

section DoldKanComparison

variable [Abelian A]

private lemma single_isZero_of_ne (n : ℕ) (M : A) {k : ℕ} (hk : k ≠ n) :
    IsZero (((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M).X k) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) n M k hk

/-- Component map `reducedSphereCopower n M ⟶ Γ(M[n])` in degree `d`. -/
noncomputable def toDoldKanGammaApp (n : ℕ) (M : A) (d : SimplexCategoryᵒᵖ) :
    (reducedSphereCopower n M).obj d ⟶
      ((Abelian.DoldKan.Γ (A := A)).obj
        ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M)).obj d :=
  Sigma.desc fun a =>
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n M).inv ≫
      letI : Epi a.val := a.property
      ((DoldKan.Γ₀.splitting
        ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M)).cofan d).inj
        (SimplicialObject.Splitting.IndexSet.mk a.val)

/-- Inverse component map `Γ(M[n]) ⟶ reducedSphereCopower n M` in degree `d`. -/
noncomputable def fromDoldKanGammaApp (n : ℕ) (M : A) (d : SimplexCategoryᵒᵖ) :
    ((Abelian.DoldKan.Γ (A := A)).obj
        ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M)).obj d ⟶
      (reducedSphereCopower n M).obj d :=
  (DoldKan.Γ₀.splitting
    ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M)).desc d fun idx =>
      if h : idx.1.unop.len = n then
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.down ℕ) n M idx.1.unop.len h).hom ≫
          Sigma.ι (fun _ : Label n d.unop.len => M)
            ⟨idx.e ≫ eqToHom (SimplexCategory.ext h),
              by let : Epi idx.e := idx.2.2; infer_instance⟩
      else 0

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `toDoldKanGammaApp`. -/
theorem toDoldKanGammaApp_naturality (n : ℕ) (M : A)
    {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
    (reducedSphereCopower n M).map θ ≫ toDoldKanGammaApp n M e =
      toDoldKanGammaApp n M d ≫
        ((Abelian.DoldKan.Γ (A := A)).obj
          ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M)).map θ := by
  cases d with
  | op d =>
    cases d with
    | mk m =>
      let K := (HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M
      apply Sigma.hom_ext
      intro a
      let : Epi a.val := a.property
      by_cases h : Epi (θ.unop ≫ a.val)
      · rw [reducedSphereCopower_ι_map_of_epi_assoc n M θ a h]
        dsimp only [toDoldKanGammaApp, Abelian.DoldKan.Γ, Idempotents.DoldKan.Γ]
        rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc]
        have hmap := DoldKan.Γ₀.Obj.map_on_summand K
          (SimplicialObject.Splitting.IndexSet.mk a.val) θ
          (Δ'' := ⦋n⦌) (e := θ.unop ≫ a.val) (i := 𝟙 ⦋n⦌) (by
            simp [SimplicialObject.Splitting.IndexSet.mk, SimplicialObject.Splitting.IndexSet.e])
        erw [hmap, DoldKan.Γ₀.Obj.Termwise.mapMono_id, Category.id_comp]
      · rw [reducedSphereCopower_ι_map_of_not_epi_assoc n M θ a h, zero_comp]
        dsimp only [toDoldKanGammaApp, Abelian.DoldKan.Γ, Idempotents.DoldKan.Γ]
        rw [Sigma.ι_comp_desc_assoc, Category.assoc]
        have hmap := DoldKan.Γ₀.Obj.map_on_summand' K
          (SimplicialObject.Splitting.IndexSet.mk a.val) θ
        erw [hmap]
        have hne : (image (θ.unop ≫ a.val)).len ≠ n := by
          intro heq
          have hlen : image (θ.unop ≫ a.val) = ⦋n⦌ := SimplexCategory.ext heq
          have hi : IsIso (image.ι (θ.unop ≫ a.val)) := by
            have hmono : Mono (image.ι (θ.unop ≫ a.val)) := inferInstance
            have : image.ι (θ.unop ≫ a.val) = eqToHom hlen := by
              have := SimplexCategory.eq_id_of_mono
                (eqToHom hlen.symm ≫ image.ι (θ.unop ≫ a.val))
              simpa using congrArg (eqToHom hlen ≫ ·) this
            rw [this]
            infer_instance
          have hepi : Epi (θ.unop ≫ a.val) := by
            rw [← image.fac (θ.unop ≫ a.val)]
            infer_instance
          exact h hepi
        have hz : IsZero (K.X (image (θ.unop ≫ a.val)).len) := single_isZero_of_ne n M hne
        have hzero : DoldKan.Γ₀.Obj.Termwise.mapMono K
            (image.ι (θ.unop ≫ (SimplicialObject.Splitting.IndexSet.mk a.val).e)) = 0 :=
          hz.eq_of_tgt _ 0
        rw [hzero, zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
theorem toDoldKanGamma_comp_from (n : ℕ) (M : A) (d : SimplexCategoryᵒᵖ) :
    toDoldKanGammaApp n M d ≫ fromDoldKanGammaApp n M d =
      𝟙 ((reducedSphereCopower n M).obj d) := by
  apply Sigma.hom_ext
  intro a
  let : Epi a.val := a.property
  dsimp only [toDoldKanGammaApp, fromDoldKanGammaApp]
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, SimplicialObject.Splitting.ι_desc, Category.comp_id]
  dsimp only [SimplicialObject.Splitting.IndexSet.mk, unop_op]
  rw [dite_eq_left rfl]
  change (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n M).inv ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n M).hom ≫
      Sigma.ι (fun _ : Label n d.unop.len => M) ⟨a.val ≫ 𝟙 ⦋n⦌, _⟩ = _
  rw [Iso.inv_hom_id_assoc]
  congr 1
  exact Subtype.ext (Category.comp_id a.val)

set_option backward.isDefEq.respectTransparency false in
theorem fromDoldKanGamma_comp_to (n : ℕ) (M : A) (d : SimplexCategoryᵒᵖ) :
    fromDoldKanGammaApp n M d ≫ toDoldKanGammaApp n M d =
      𝟙 (((Abelian.DoldKan.Γ (A := A)).obj
        ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M)).obj d) := by
  let K := (HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M
  dsimp only [Abelian.DoldKan.Γ, Idempotents.DoldKan.Γ]
  apply (DoldKan.Γ₀.splitting K).hom_ext'
  intro idx
  erw [Category.comp_id]
  dsimp only [fromDoldKanGammaApp, toDoldKanGammaApp]
  erw [SimplicialObject.Splitting.ι_desc_assoc]
  by_cases h : idx.1.unop.len = n
  · rw [dite_eq_left h, Category.assoc, Sigma.ι_comp_desc]
    rcases idx with ⟨⟨Δ⟩, e, he⟩
    dsimp at h ⊢
    cases Δ with
    | mk len =>
      dsimp at h
      subst h
      simp only [eqToHom_refl]
      change (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) len M).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) len M).inv ≫ _ = _
      rw [Iso.hom_inv_id_assoc]
      rfl
  · rw [dite_eq_right h, zero_comp]
    have hz : IsZero (K.X idx.1.unop.len) := single_isZero_of_ne n M h
    exact hz.eq_of_src _ _

/-- Natural isomorphism identifying `reducedSphereCopower n M` with Mathlib's Dold–Kan
functor `Abelian.DoldKan.Γ` applied to the single-degree chain complex `M[n]`. -/
noncomputable def reducedSphereCopowerIsoDoldKanGamma (n : ℕ) (M : A) :
    reducedSphereCopower n M ≅
      (Abelian.DoldKan.Γ (A := A)).obj
        ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M) :=
  NatIso.ofComponents
    (fun d =>
      { hom := toDoldKanGammaApp n M d
        inv := fromDoldKanGammaApp n M d
        hom_inv_id := toDoldKanGamma_comp_from n M d
        inv_hom_id := fromDoldKanGamma_comp_to n M d })
    (fun θ => toDoldKanGammaApp_naturality n M θ)

set_option backward.isDefEq.respectTransparency false in
/-- Natural isomorphism of functors `reducedSphereCopowerFunctor n ≅ single n ⋙ DoldKan.Γ`. -/
noncomputable def reducedSphereCopowerFunctorIsoDoldKanGamma (n : ℕ) :
    reducedSphereCopowerFunctor (A := A) n ≅
      HomologicalComplex.single A (ComplexShape.down ℕ) n ⋙ Abelian.DoldKan.Γ (A := A) :=
  NatIso.ofComponents (reducedSphereCopowerIsoDoldKanGamma n) (by
    intro M N f
    apply NatTrans.ext
    funext d
    cases d with
    | op d =>
      cases d with
      | mk m =>
        apply Sigma.hom_ext
        intro a
        let : Epi a.val := a.property
        change Sigma.ι _ a ≫ ((reducedSphereCopowerFunctor n).map f).app (op ⦋m⦌) ≫
            toDoldKanGammaApp n N (op ⦋m⦌) =
          Sigma.ι _ a ≫ toDoldKanGammaApp n M (op ⦋m⦌) ≫
            ((Abelian.DoldKan.Γ (A := A)).map
              ((HomologicalComplex.single A (ComplexShape.down ℕ) n).map f)).app (op ⦋m⦌)
        dsimp only [reducedSphereCopowerFunctor, toDoldKanGammaApp,
          Abelian.DoldKan.Γ, Idempotents.DoldKan.Γ]
        rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
          Category.assoc]
        have hnat : ((DoldKan.Γ₀.splitting
            ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj M)).cofan (op ⦋m⦌)).inj
            (SimplicialObject.Splitting.IndexSet.mk a.val) ≫
            (DoldKan.Γ₀.map ((HomologicalComplex.single A (ComplexShape.down ℕ) n).map f)).app
              (op ⦋m⦌) =
          ((HomologicalComplex.single A (ComplexShape.down ℕ) n).map f).f n ≫
            ((DoldKan.Γ₀.splitting
              ((HomologicalComplex.single A (ComplexShape.down ℕ) n).obj N)).cofan (op ⦋m⦌)).inj
              (SimplicialObject.Splitting.IndexSet.mk a.val) := by
          dsimp only [DoldKan.Γ₀.map]
          exact SimplicialObject.Splitting.ι_desc _ (op ⦋m⦌) _
            (SimplicialObject.Splitting.IndexSet.mk a.val)
        erw [hnat, HomologicalComplex.single_map_f_self]
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc])

end DoldKanComparison

end AbelianReducedSphere

/-! ### 4. Unconditional `Ext¹` projectivity criterion -/

section ExtProjectivity

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- For a classically projective object `P`, all positive derived `Ext` groups vanish (with no
enough-projectives hypothesis on `A`). -/
theorem subsingleton_ext_succ_of_projective [HasExt.{w} A] (P M : A) [Projective P] (n : ℕ) :
    Subsingleton (Abelian.Ext.{w} P M (n + 1)) :=
  Abelian.Ext.subsingleton_of_projective P M n

/-- If `Ext¹(P, M)` vanishes for every `M : A`, then `P` is classically projective (with no
enough-projectives hypothesis on `A`). -/
theorem projective_of_forall_subsingleton_ext_one [HasExt.{w} A] (P : A)
    (h : ∀ M : A, Subsingleton (Abelian.Ext.{w} P M 1)) :
    Projective P where
  factors {U V} a e _ := by
    let S : ShortComplex A := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _
      (kernelIsKernel e)) inferInstance inferInstance
    have h0 : (Abelian.Ext.mk₀ a).comp hS.extClass (zero_add 1) = 0 :=
      (h S.X₁).elim _ 0
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ P hS (Abelian.Ext.mk₀ a)
      (zero_add 1) h0
    refine ⟨Abelian.Ext.homEquiv₀ x₂, ?_⟩
    apply (Abelian.Ext.mk₀_bijective P V).1
    rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply]
    exact hx₂

/-- Unconditional `Ext¹` projectivity criterion in an arbitrary abelian category `A`:
`P` is classically projective iff `Ext¹(P, M)` is a subsingleton for all `M : A`. -/
theorem projective_iff_forall_subsingleton_ext_one [HasExt.{w} A] (P : A) :
    Projective P ↔ ∀ M : A, Subsingleton (Abelian.Ext.{w} P M 1) :=
  ⟨fun _ M => subsingleton_ext_succ_of_projective P M 0,
    projective_of_forall_subsingleton_ext_one P⟩

/-- Higher-`Ext` projectivity criterion in an arbitrary abelian category `A`. -/
theorem projective_iff_forall_subsingleton_ext_succ [HasExt.{w} A] (P : A) :
    Projective P ↔ ∀ (M : A) (n : ℕ), Subsingleton (Abelian.Ext.{w} P M (n + 1)) :=
  ⟨fun _ M n => subsingleton_ext_succ_of_projective P M n,
    fun h => projective_of_forall_subsingleton_ext_one P (fun M => h M 0)⟩

/-- Unconditional `Ext¹` projectivity criterion using Mathlib's `HasExt.standard` (requiring no
explicit `[HasExt]` instance and no enough-projectives hypothesis). -/
theorem projective_iff_forall_subsingleton_ext_one_standard (P : A) :
    Projective P ↔
      ∀ M : A, Subsingleton (@Abelian.Ext.{max u v} A _ _ (HasExt.standard A) P M 1) := by
  let : HasExt.{max u v} A := HasExt.standard A
  exact projective_iff_forall_subsingleton_ext_one P

end ExtProjectivity

end HigherToposTheory.ConnectiveDerivedProjectiveStalks
