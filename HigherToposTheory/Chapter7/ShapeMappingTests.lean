module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter7.RelativeSingularPresheaf
public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Topology.Homotopy.Equiv

import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Continuous-family mapping spaces and shape-equivalence tests

This module develops the simplicial mapping-space test family and two-target
homotopy-equivalence detector used on the topological side of
[HTT Proposition 7.1.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732),
April 2017, pp. 714–715.

* `ShapeMappingTests.family A Z`: the simplicial set `Map_Top(A, Z)` whose
  `n`-simplices are continuous maps `A × |Δⁿ| → Z`, with functorial
  precomposition `pre` and postcomposition `post` in every simplicial degree.
* `ShapeMappingTests.sectionIso` and `ShapeMappingTests.topSectionIso`:
  explicit simplicial isomorphisms identifying `relativeSingularSet` of the
  product projection `X × T → X` over an open `V : Opens X` (and over `⊤`)
  with `family V T` (and `family X T`), compatible with arbitrary continuous
  source precomposition (`sectionIso_pre`, `topSectionIso_pre`), target
  postcomposition (`sectionIso_post`, `topSectionIso_post`), and open
  restriction (`sectionIso_restrict`).
* `ShapeMappingTests.family_kanComplex`: transports
  `relativeSingularSet_kanComplex` across `topSectionIso` to show that
  `family A Z` is a Kan complex for all topological spaces `A` and `Z`, so
  `simplicialGeometricWeakEquivalences (pre p)` agrees with
  `HasSimplicialHomotopyInverse (pre p)`.
* `ShapeMappingTests.vertex_iff` and `ShapeMappingTests.vertex_surj`: identify
  `π₀ (family X T)` with ordinary unbased homotopy classes of continuous maps
  `X → T` using the actual `Δ¹` faces.
* `ShapeMappingTests.exists_homotopyEquiv_of_twoTargetPiZeroTest` and
  `ShapeMappingTests.exists_homotopyEquiv_iff_twoTargetPiZeroTest`: for spaces
  `W`, `X` of the homotopy types of `A`, `B`, recover a two-sided homotopy
  inverse to the given map `p : C(W, X)` from surjectivity on `π₀` at target `A`
  and injectivity on `π₀` at target `B`, and conversely show that homotopy
  equivalences induce simplicial homotopy equivalences (and `π₀`-bijections)
  at every target.

## Scope

This module provides the mapping-space side and the two-target CW/ANR homotopy
detector for HTT 7.1.6.8. It does **not** construct the shape functor `Sh` on
∞-topoi or identify the unit-induced shape morphism with `pre` through
paracompact constant-sheaf comparisons; full HTT Proposition 7.1.6.8 remains
open until those comparisons are assembled in a natural square.
-/

public section

open CategoryTheory Convexity MonoidalCategory Opposite SSet TopologicalSpace ContinuousMap
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse simplicialHomotopyOfCylinder
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory

namespace ShapeMappingTests

noncomputable section

/-! ### Simplex-to-interval parameter for simplicial cylinder homotopies -/

private def simplexInterval {n : SimplexCategory} (c : (Δ[1] : SSet.{u}).obj (op n)) :
    C(StdSimplex ℝ (Fin (n.len + 1)), I) :=
  (⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ :
    C(StdSimplex ℝ (Fin 2), I)).comp
    ⟨_, StdSimplex.continuous_map ℝ (SSet.stdSimplex.objEquiv c).toOrderHom⟩

private theorem simplexInterval_map {m n : SimplexCategory} (f : m ⟶ n)
    (c : (Δ[1] : SSet.{u}).obj (op n)) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    simplexInterval ((Δ[1] : SSet.{u}).map f.op c) t =
      simplexInterval c (t.map f.toOrderHom) := by
  change StdSimplex.homeomorphI _ = StdSimplex.homeomorphI _
  apply congrArg StdSimplex.homeomorphI
  change t.map (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map f.op c)).toOrderHom =
    (t.map f.toOrderHom).map (SSet.stdSimplex.objEquiv c).toOrderHom
  rw [StdSimplex.map_map]
  rfl

private theorem simplexInterval_zero {K : SSet.{u}} {n : SimplexCategory}
    (a : K.obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    simplexInterval (SSet.ι₀.app (op n) a).2 t = 0 := by
  have h : ⇑(SSet.stdSimplex.objEquiv (SSet.ι₀.app (op n) a).2).toOrderHom =
      (fun _ ↦ (0 : Fin 2)) := by
    funext j
    exact SSet.ι₀_app_snd_apply a j
  change StdSimplex.homeomorphI (t.map _) = 0
  rw [h, StdSimplex.map_const, StdSimplex.homeomorphI_single_zero]

private theorem simplexInterval_one {K : SSet.{u}} {n : SimplexCategory}
    (a : K.obj (op n)) (t : StdSimplex ℝ (Fin (n.len + 1))) :
    simplexInterval (SSet.ι₁.app (op n) a).2 t = 1 := by
  have h : ⇑(SSet.stdSimplex.objEquiv (SSet.ι₁.app (op n) a).2).toOrderHom =
      (fun _ ↦ (1 : Fin 2)) := by
    funext j
    exact SSet.ι₁_app_snd_apply a j
  change StdSimplex.homeomorphI (t.map _) = 1
  rw [h, StdSimplex.map_const, StdSimplex.homeomorphI_single_one]

/-! ### Product projections and relative singular precomposition -/

section ProductOver

variable {X W U : Type u} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace U]
  (T : Type u) [TopologicalSpace T]

/-- The product projection `X × T ⟶ X` viewed as an object over `TopCat.of X`. -/
abbrev productOver (X : Type u) [TopologicalSpace X] : Over (TopCat.of X) :=
  Over.mk (TopCat.ofHom (ContinuousMap.fst : C(X × T, X)))

/-- Postcomposition in the fiber of the trivial product projection `X × T ⟶ X`. -/
@[expose] def productArrow (X : Type u) [TopologicalSpace X]
    {T S : Type u} [TopologicalSpace T] [TopologicalSpace S] (f : C(T, S)) :
    productOver T X ⟶ productOver S X :=
  Over.homMk (TopCat.ofHom ((ContinuousMap.id X).prodMap f)) rfl

variable {T}

/-- Precomposition along a continuous map `g : V' ⟶ V` between open subsets on
relative singular sets of trivial product projections. -/
@[expose] def singularPrecomp {V : Opens X} {V' : Opens W} (g : C(V', V)) :
    relativeSingularSet (productOver T X) V ⟶ relativeSingularSet (productOver T W) V' where
  app _ := ↾fun s ↦ ⟨⟨fun z ↦ ((z.1 : W), (s.val (g z.1, z.2)).2), by fun_prop⟩, fun _ ↦ rfl⟩
  naturality _ _ _ := rfl

/-- Evaluation formula for `singularPrecomp` in every simplicial degree. -/
theorem singularPrecomp_val {V : Opens X} {V' : Opens W} (g : C(V', V)) {n}
    (s : (relativeSingularSet (productOver T X) V).obj n) (z) :
    ((singularPrecomp g).app n s).val z = ((z.1 : W), (s.val (g z.1, z.2)).2) :=
  rfl

/-- Precomposition with the identity on an open set is the identity simplicial map. -/
theorem singularPrecomp_id (V : Opens X) :
    singularPrecomp (T := T) (ContinuousMap.id V) = 𝟙 _ := by
  ext n s
  apply Subtype.ext
  ext z
  exact Prod.ext (s.property z).symm rfl

/-- Precomposition on relative singular sets is contravariantly functorial. -/
theorem singularPrecomp_comp {V : Opens X} {V' : Opens W} {V'' : Opens U}
    (g : C(V', V)) (h : C(V'', V')) :
    singularPrecomp (T := T) (g.comp h) = singularPrecomp g ≫ singularPrecomp h := by
  ext n s
  apply Subtype.ext
  ext z
  rfl

/-- Open restriction of `relativeSingularSet (productOver T X)` agrees with
`singularPrecomp` along the open inclusion. -/
theorem relativeSingularRestrict_productOver {V₁ V₂ : Opens X} (h : V₁ ⟶ V₂) :
    relativeSingularRestrict (productOver T X) h =
      singularPrecomp (T := T) ((Opens.toTopCat (TopCat.of X)).map h).hom := by
  ext n s
  apply Subtype.ext
  ext z
  exact Prod.ext (s.property (((Opens.toTopCat (TopCat.of X)).map h) z.1, z.2)) rfl

/-- Homotopic maps between open subsets induce simplicially homotopic
precompositions on relative singular sets of trivial product projections. -/
def singularPrecompHomotopy {V : Opens X} {V' : Opens W} {g g' : C(V', V)}
    (H : g.Homotopy g') : SSet.Homotopy (singularPrecomp (T := T) g) (singularPrecomp g') :=
  simplicialHomotopyOfCylinder
    { app _ := ↾fun a ↦ ⟨⟨fun z ↦ ((z.1 : W), (a.1.val (H (simplexInterval a.2 z.2, z.1), z.2)).2),
        by fun_prop⟩, fun _ ↦ rfl⟩
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, c⟩
        apply Subtype.ext
        ext z
        refine Prod.ext rfl ?_
        change (a.val (H (simplexInterval ((Δ[1] : SSet.{u}).map f c) z.2, z.1), z.2.map f.unop)).2 =
          (a.val (H (simplexInterval c (z.2.map f.unop), z.1), z.2.map f.unop)).2
        have h := simplexInterval_map f.unop c z.2
        rw [Quiver.Hom.op_unop] at h
        rw [h]
        rfl }
    (by
      ext n a
      apply Subtype.ext
      ext z
      refine Prod.ext rfl ?_
      change (a.val (H (simplexInterval (SSet.ι₀.app n a).2 z.2, z.1), z.2)).2 = _
      rw [simplexInterval_zero, H.apply_zero]
      rfl)
    (by
      ext n a
      apply Subtype.ext
      ext z
      refine Prod.ext rfl ?_
      change (a.val (H (simplexInterval (SSet.ι₁.app n a).2 z.2, z.1), z.2)).2 = _
      rw [simplexInterval_one, H.apply_one]
      rfl)

/-- A homotopy equivalence between open subsets induces a simplicial homotopy
equivalence on relative singular sets of trivial product projections. -/
theorem hasSimplicialHomotopyInverse_singularPrecomp_of_homotopyEquiv
    {V : Opens X} {V' : Opens W} (e : ContinuousMap.HomotopyEquiv V' V) :
    HasSimplicialHomotopyInverse (singularPrecomp (T := T) e.toFun) := by
  obtain ⟨H⟩ := e.right_inv
  obtain ⟨H'⟩ := e.left_inv
  refine ⟨singularPrecomp e.invFun, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [← singularPrecomp_comp, ← singularPrecomp_id (T := T) V]
    exact singularPrecompHomotopy H
  · refine ⟨?_⟩
    rw [← singularPrecomp_comp, ← singularPrecomp_id (T := T) V']
    exact singularPrecompHomotopy H'

end ProductOver

/-! ### The simplicial set `Map_Top(A, Z)` of continuous simplex-parameterized families -/

section Family

variable {W X U T S R : Type u}
  [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace R]

/-- The type of `n`-simplices of `family A Z`: continuous maps `A × |Δⁿ| → Z`. -/
abbrev FamilySimplex (A Z : Type u) [TopologicalSpace A] [TopologicalSpace Z]
    (n : SimplexCategory) : Type u :=
  C(A × StdSimplex ℝ (Fin (n.len + 1)), Z)

/-- The simplicial set `Map_Top(A, Z)` whose `n`-simplices are continuous maps
`A × |Δⁿ| → Z` (HTT Proposition 7.1.6.8, printed p. 715). -/
@[expose, implicit_reducible]
def family (A Z : Type u) [TopologicalSpace A] [TopologicalSpace Z] : SSet.{u} where
  obj n := FamilySimplex A Z n.unop
  map f := ↾fun s ↦ s.comp ((ContinuousMap.id _).prodMap ⟨_, StdSimplex.continuous_map ℝ f.unop⟩)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro s
    ext z
    change s (z.1, z.2.map id) = s z
    rw [StdSimplex.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    ext z
    change s (z.1, z.2.map (g.unop ≫ f.unop)) = s (z.1, (z.2.map g.unop).map f.unop)
    rw [StdSimplex.map_map]
    rfl

/-- View an `n`-simplex of `family A Z` as a continuous map `A × |Δⁿ| → Z`. -/
@[expose] def toContinuousMap {A Z : Type u} [TopologicalSpace A] [TopologicalSpace Z]
    {n : SimplexCategoryᵒᵖ} (s : (family A Z).obj n) : FamilySimplex A Z n.unop :=
  s

/-- Simplex operators on `family A Z` precompose in the simplex coordinate. -/
theorem family_map_apply (A Z : Type u) [TopologicalSpace A] [TopologicalSpace Z]
    {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (s : FamilySimplex A Z m.unop)
    (a : A) (t : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    toContinuousMap ((family A Z).map θ s) (a, t) = s (a, t.map θ.unop) :=
  rfl

/-- Precomposition in the source space on `family`: `Map_Top(X, T) ⟶ Map_Top(W, T)`. -/
@[expose] def pre (g : C(W, X)) : family X T ⟶ family W T where
  app _ := ↾fun s ↦ s.comp (g.prodMap (ContinuousMap.id _))
  naturality _ _ _ := rfl

/-- Evaluation formula for `pre` in every simplicial degree. -/
theorem pre_app_apply (g : C(W, X)) {n : SimplexCategoryᵒᵖ}
    (s : FamilySimplex X T n.unop) (w : W) (t : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    toContinuousMap ((pre (T := T) g).app n s) (w, t) = s (g w, t) :=
  rfl

/-- Precomposition with the identity is the identity morphism on `family`. -/
theorem pre_id : pre (T := T) (ContinuousMap.id X) = 𝟙 (family X T) := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

/-- Precomposition on `family` is contravariantly functorial. -/
theorem pre_comp (g : C(W, X)) (h : C(U, W)) :
    pre (T := T) (g.comp h) = pre g ≫ pre h := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

/-- Postcomposition in the target space on `family`: `Map_Top(X, T) ⟶ Map_Top(X, S)`. -/
@[expose] def post (f : C(T, S)) : family X T ⟶ family X S where
  app _ := ↾fun s ↦ f.comp s
  naturality _ _ _ := rfl

/-- Evaluation formula for `post` in every simplicial degree. -/
theorem post_app_apply (f : C(T, S)) {n : SimplexCategoryᵒᵖ}
    (s : FamilySimplex X T n.unop) (x : X) (t : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    toContinuousMap ((post (X := X) f).app n s) (x, t) = f (s (x, t)) :=
  rfl

/-- Postcomposition with the identity is the identity morphism on `family`. -/
theorem post_id : post (X := X) (ContinuousMap.id T) = 𝟙 (family X T) := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

/-- Postcomposition on `family` is covariantly functorial. -/
theorem post_comp (f : C(T, S)) (k : C(S, R)) :
    post (X := X) (k.comp f) = post f ≫ post k := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

/-- Precomposition in the source commutes with postcomposition in the target. -/
theorem pre_post (g : C(W, X)) (f : C(T, S)) :
    pre (T := T) g ≫ post f = post f ≫ pre g :=
  rfl

/-- Homotopic source maps induce simplicially homotopic precomposition maps on `family`. -/
def preHomotopy {g g' : C(W, X)} (H : g.Homotopy g') :
    SSet.Homotopy (pre (T := T) g) (pre g') :=
  simplicialHomotopyOfCylinder
    { app n := ↾fun (a : FamilySimplex X T n.unop × (Δ[1] : SSet.{u}).obj n) ↦
        (⟨fun z ↦ a.1 (H (simplexInterval a.2 z.2, z.1), z.2), by fun_prop⟩ :
          FamilySimplex W T n.unop)
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨(a : FamilySimplex X T m.unop), c⟩
        apply ContinuousMap.ext
        intro z
        change a (H (simplexInterval ((Δ[1] : SSet.{u}).map f c) z.2, z.1), z.2.map f.unop) =
          a (H (simplexInterval c (z.2.map f.unop), z.1), z.2.map f.unop)
        have h := simplexInterval_map f.unop c z.2
        rw [Quiver.Hom.op_unop] at h
        rw [h]
        rfl }
    (by
      ext n a
      apply ContinuousMap.ext
      intro z
      let s : FamilySimplex X T n.unop := a
      change s (H (simplexInterval (SSet.ι₀.app n a).2 z.2, z.1), z.2) = s (g z.1, z.2)
      rw [simplexInterval_zero, H.apply_zero])
    (by
      ext n a
      apply ContinuousMap.ext
      intro z
      let s : FamilySimplex X T n.unop := a
      change s (H (simplexInterval (SSet.ι₁.app n a).2 z.2, z.1), z.2) = s (g' z.1, z.2)
      rw [simplexInterval_one, H.apply_one])

/-- Homotopic target maps induce simplicially homotopic postcomposition maps on `family`. -/
def postHomotopy {f f' : C(T, S)} (H : f.Homotopy f') :
    SSet.Homotopy (post (X := X) f) (post f') :=
  simplicialHomotopyOfCylinder
    { app n := ↾fun (a : FamilySimplex X T n.unop × (Δ[1] : SSet.{u}).obj n) ↦
        (⟨fun z ↦ H (simplexInterval a.2 z.2, a.1 z), by fun_prop⟩ :
          FamilySimplex X S n.unop)
      naturality m n θ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨(a : FamilySimplex X T m.unop), c⟩
        apply ContinuousMap.ext
        intro z
        change H (simplexInterval ((Δ[1] : SSet.{u}).map θ c) z.2, a (z.1, z.2.map θ.unop)) =
          H (simplexInterval c (z.2.map θ.unop), a (z.1, z.2.map θ.unop))
        have h := simplexInterval_map θ.unop c z.2
        rw [Quiver.Hom.op_unop] at h
        rw [h]
        rfl }
    (by
      ext n a
      apply ContinuousMap.ext
      intro z
      let s : FamilySimplex X T n.unop := a
      change H (simplexInterval (SSet.ι₀.app n a).2 z.2, s z) = f (s z)
      rw [simplexInterval_zero, H.apply_zero])
    (by
      ext n a
      apply ContinuousMap.ext
      intro z
      let s : FamilySimplex X T n.unop := a
      change H (simplexInterval (SSet.ι₁.app n a).2 z.2, s z) = f' (s z)
      rw [simplexInterval_one, H.apply_one])

/-- A homotopy equivalence in the source induces a simplicial homotopy equivalence
on `family` for every target space `T`. -/
theorem hasSimplicialHomotopyInverse_pre_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv W X) :
    HasSimplicialHomotopyInverse (pre (T := T) e.toFun) := by
  obtain ⟨H⟩ := e.right_inv
  obtain ⟨H'⟩ := e.left_inv
  refine ⟨pre e.invFun, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [← pre_comp, ← pre_id (X := X) (T := T)]
    exact preHomotopy H
  · refine ⟨?_⟩
    rw [← pre_comp, ← pre_id (X := W) (T := T)]
    exact preHomotopy H'

/-- A homotopy equivalence in the target induces a simplicial homotopy equivalence
on `family` for every source space `X`. -/
theorem hasSimplicialHomotopyInverse_post_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv T S) :
    HasSimplicialHomotopyInverse (post (X := X) e.toFun) := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨H'⟩ := e.right_inv
  refine ⟨post e.invFun, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [← post_comp, ← post_id (X := X) (T := T)]
    exact postHomotopy H
  · refine ⟨?_⟩
    rw [← post_comp, ← post_id (X := X) (T := S)]
    exact postHomotopy H'

/-- A homotopy equivalence in the source induces a geometric weak equivalence
on `family` for every target space `T`. -/
theorem simplicialGeometricWeakEquivalences_pre_of_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv W X) :
    simplicialGeometricWeakEquivalences (pre (T := T) e.toFun) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_pre_of_homotopyEquiv e)

end Family

/-! ### Comparison with the relative singular set and the Kan property -/

section SectionComparison

variable {W X T S : Type u}
  [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace S]

/-- On every open subset `V : Opens X`, the relative singular set of the trivial
product projection `X × T ⟶ X` is isomorphic to `family V T`. The forward map
forgets the prescribed base coordinate and the inverse reinstates it. -/
@[expose] def sectionIso (V : Opens X) :
    relativeSingularSet (productOver T X) V ≅ family V T where
  hom :=
    { app _ := ↾fun s ↦ ContinuousMap.snd.comp s.val
      naturality _ _ _ := rfl }
  inv :=
    { app n := ↾fun (f : FamilySimplex V T n.unop) ↦
        ⟨⟨fun z ↦ ((z.1 : X), f z),
          (continuous_subtype_val.comp continuous_fst).prodMk f.continuous⟩, fun _ ↦ rfl⟩
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n s
    apply Subtype.ext
    ext z
    exact Prod.ext (s.property z).symm rfl
  inv_hom_id := rfl

/-- The section isomorphism intertwines `singularPrecomp` with `pre` in every degree. -/
theorem sectionIso_pre {V : Opens X} {V' : Opens W} (g : C(V', V)) :
    singularPrecomp (T := T) g ≫ (sectionIso V').hom = (sectionIso V).hom ≫ pre g := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

/-- The section isomorphism intertwines `relativeSingularPostcomp` with `post`
in every degree. -/
theorem sectionIso_post (V : Opens X) (f : C(T, S)) :
    relativeSingularPostcomp (productArrow X f) V ≫ (sectionIso V).hom =
      (sectionIso V).hom ≫ post f := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

/-- The section isomorphism intertwines open restriction of `relativeSingularPresheaf`
with `pre` along the open inclusion. -/
theorem sectionIso_restrict {V₁ V₂ : Opens X} (h : V₁ ⟶ V₂) :
    relativeSingularRestrict (productOver T X) h ≫ (sectionIso V₁).hom =
      (sectionIso V₂).hom ≫ pre ((Opens.toTopCat (TopCat.of X)).map h).hom := by
  rw [relativeSingularRestrict_productOver]
  exact sectionIso_pre ((Opens.toTopCat (TopCat.of X)).map h).hom

/-- The map between top opens induced by a continuous map `p : C(W, X)`. -/
@[expose] def topPreimageMap (p : C(W, X)) : C((⊤ : Opens W), (⊤ : Opens X)) :=
  ⟨fun w ↦ ⟨p w.1, trivial⟩, by fun_prop⟩

/-- Global sections over `⊤ : Opens X` of the relative singular set of `X × T ⟶ X`
are isomorphic to `family X T`. -/
@[expose] def topSectionIso (X T : Type u) [TopologicalSpace X] [TopologicalSpace T] :
    relativeSingularSet (productOver T X) ⊤ ≅ family X T where
  hom :=
    { app _ := ↾fun s ↦
        (ContinuousMap.snd.comp s.val).comp
          ((⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩ : C(X, (⊤ : Opens X))).prodMap (ContinuousMap.id _))
      naturality _ _ _ := rfl }
  inv :=
    { app n := ↾fun (f : FamilySimplex X T n.unop) ↦
        ⟨⟨fun z ↦ ((z.1 : X), f (z.1.1, z.2)), by fun_prop⟩, fun _ ↦ rfl⟩
      naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n s
    apply Subtype.ext
    ext z
    exact Prod.ext (s.property z).symm rfl
  inv_hom_id := rfl

/-- The global-sections isomorphism intertwines `singularPrecomp (topPreimageMap p)`
with `pre p` in every simplicial degree. -/
theorem topSectionIso_pre (p : C(W, X)) :
    singularPrecomp (T := T) (topPreimageMap p) ≫ (topSectionIso W T).hom =
      (topSectionIso X T).hom ≫ pre p := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

/-- The global-sections isomorphism intertwines `relativeSingularPostcomp` on `⊤`
with `post f` in every simplicial degree. -/
theorem topSectionIso_post (f : C(T, S)) :
    relativeSingularPostcomp (productArrow X f) ⊤ ≫ (topSectionIso X S).hom =
      (topSectionIso X T).hom ≫ post f := by
  ext n s
  apply ContinuousMap.ext
  intro z
  rfl

private theorem kanComplex_of_iso {A B : SSet.{u}} [A.KanComplex] (e : A ≅ B) :
    B.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n i f hf
  have hf' : SSet.horn.IsCompatible (fun j hj ↦ f j hj ≫ e.inv) := by
    obtain ⟨h, hh⟩ := hf.exists_desc
    simpa only [← Category.assoc, hh] using SSet.horn.IsCompatible.of_hom (h ≫ e.inv)
  obtain ⟨g, hg⟩ := (SSet.KanComplex.iff.1 inferInstance) _ hf'
  refine ⟨g ≫ e.hom, fun j hj ↦ ?_⟩
  rw [← Category.assoc, hg j hj, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- The continuous-family mapping simplicial set `family A Z` is a Kan complex
for every pair of topological spaces `A` and `Z`, obtained by transporting
`relativeSingularSet_kanComplex` across `topSectionIso`. -/
theorem family_kanComplex (A Z : Type u) [TopologicalSpace A] [TopologicalSpace Z] :
    (family A Z).KanComplex :=
  haveI : (relativeSingularSet (productOver Z A) ⊤).KanComplex :=
    relativeSingularSet_kanComplex _ _
  kanComplex_of_iso (topSectionIso A Z)

/-- Since `family X T` and `family W T` are Kan complexes, precomposition `pre p`
is a geometric weak equivalence if and only if it admits a simplicial homotopy inverse. -/
theorem simplicialGeometricWeakEquivalences_pre_iff_hasSimplicialHomotopyInverse (p : C(W, X)) :
    simplicialGeometricWeakEquivalences (pre (T := T) p) ↔
      HasSimplicialHomotopyInverse (pre (T := T) p) :=
  haveI : (family X T).KanComplex := family_kanComplex X T
  haveI : (family W T).KanComplex := family_kanComplex W T
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (pre (T := T) p)).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan (pre (T := T) p))

end SectionComparison

/-! ### Path components and the two-target homotopy equivalence detector -/

section HomotopyDetector

variable {W X T S : Type u}
  [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace S]

/-- The unique point of the topological `0`-simplex `|Δ⁰|`. -/
abbrev zeroSimplex : StdSimplex ℝ (Fin 1) := .single 0

private theorem zeroFace :
    zeroSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom =
      (StdSimplex.single 0 : StdSimplex ℝ (Fin 2)) := by
  rw [zeroSimplex, StdSimplex.map_single]
  rfl

private theorem oneFace :
    zeroSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom =
      (StdSimplex.single 1 : StdSimplex ℝ (Fin 2)) := by
  rw [zeroSimplex, StdSimplex.map_single]
  rfl

/-- View a continuous map `X → T` as a `0`-simplex of `family X T`. -/
@[expose] def vertex (f : C(X, T)) : (family X T) _⦋0⦌ :=
  f.comp ContinuousMap.fst

/-- Evaluate a `0`-simplex of `family X T` at the unique point of `|Δ⁰|`. -/
@[expose] def ofVertex (v : (family X T) _⦋0⦌) : C(X, T) :=
  (v : FamilySimplex X T ⦋0⦌).comp
    ((ContinuousMap.id X).prodMk (ContinuousMap.const _ zeroSimplex))

theorem ofVertex_vertex (f : C(X, T)) : ofVertex (vertex f) = f :=
  rfl

theorem vertex_ofVertex (v : (family X T) _⦋0⦌) : vertex (ofVertex v) = v := by
  let s : FamilySimplex X T ⦋0⦌ := v
  apply ContinuousMap.ext
  intro z
  change s (z.1, zeroSimplex) = s z
  rw [Subsingleton.elim zeroSimplex z.2]

private abbrev valV (a : (family X T) _⦋0⦌) : FamilySimplex X T ⦋0⦌ := a

private theorem edgeHt {a b : (family X T) _⦋0⦌} (e : SSet.Edge a b) :
    (ofVertex a).Homotopic (ofVertex b) := by
  let q : FamilySimplex X T ⦋1⦌ := e.edge
  refine ⟨{ toFun := fun z ↦ q (z.2, StdSimplex.homeomorphI.symm z.1)
            continuous_toFun := q.continuous.comp
              (continuous_snd.prodMk (StdSimplex.homeomorphI.symm.continuous.comp continuous_fst))
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    have h := congrArg (fun (v : (family X T) _⦋0⦌) ↦ valV v (x, zeroSimplex)) e.src_eq
    change q (x, zeroSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom) =
      valV a (x, zeroSimplex) at h
    change q (x, StdSimplex.homeomorphI.symm 0) = valV a (x, zeroSimplex)
    rwa [StdSimplex.homeomorphI_symm_zero, ← zeroFace]
  · intro x
    have h := congrArg (fun (v : (family X T) _⦋0⦌) ↦ valV v (x, zeroSimplex)) e.tgt_eq
    change q (x, zeroSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom) =
      valV b (x, zeroSimplex) at h
    change q (x, StdSimplex.homeomorphI.symm 1) = valV b (x, zeroSimplex)
    rwa [StdSimplex.homeomorphI_symm_one, ← oneFace]

/-- Two continuous maps represent the same path component in `family X T` if and
only if they are continuously homotopic. -/
theorem vertex_iff (f g : C(X, T)) :
    π₀.mk (vertex f) = π₀.mk (vertex g) ↔ f.Homotopic g := by
  constructor
  · intro h
    have aux {a b : (family X T) _⦋0⦌} (r : Relation.EqvGen SSet.π₀Rel a b) :
        (ofVertex a).Homotopic (ofVertex b) := by
      induction r with
      | rel _ _ e => exact edgeHt e.some
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ hi hj => exact hi.trans hj
    exact aux ((π₀.mk_eq_mk_iff _ _).mp h)
  · rintro ⟨H⟩
    let q : (family X T) _⦋1⦌ :=
      ⟨fun z ↦ H (StdSimplex.homeomorphI z.2, z.1),
        H.continuous.comp ((StdSimplex.homeomorphI.continuous.comp continuous_snd).prodMk
          continuous_fst)⟩
    apply π₀.sound (.mk q ?_ ?_)
    · apply ContinuousMap.ext
      rintro ⟨x, z⟩
      have hz := Subsingleton.elim z zeroSimplex
      subst z
      change H (StdSimplex.homeomorphI
        (zeroSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom), x) = f x
      rw [zeroFace, StdSimplex.homeomorphI_single_zero, H.apply_zero]
    · apply ContinuousMap.ext
      rintro ⟨x, z⟩
      have hz := Subsingleton.elim z zeroSimplex
      subst z
      change H (StdSimplex.homeomorphI
        (zeroSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom), x) = g x
      rw [oneFace, StdSimplex.homeomorphI_single_one, H.apply_one]

/-- Every path component of `family X T` is represented by `vertex f` for some
continuous map `f : C(X, T)`. -/
theorem vertex_surj : Function.Surjective (fun f : C(X, T) ↦ π₀.mk (vertex f)) := by
  intro c
  obtain ⟨v, rfl⟩ := c.mk_surjective
  exact ⟨ofVertex v, congrArg π₀.mk (vertex_ofVertex v)⟩

/-- Action of `pre p` on `π₀` in terms of `vertex`. -/
theorem pre_vertex (p : C(W, X)) (f : C(X, T)) :
    SSet.mapπ₀ (pre p) (π₀.mk (vertex f)) = π₀.mk (vertex (f.comp p)) :=
  rfl

/-- Action of `post f` on `π₀` in terms of `vertex`. -/
theorem post_vertex (f : C(T, S)) (g : C(X, T)) :
    SSet.mapπ₀ (post f) (π₀.mk (vertex g)) = π₀.mk (vertex (f.comp g)) :=
  rfl

/-- Simplicially homotopic maps induce the same map on `π₀`. -/
theorem mapπ₀_eq_of_homotopy {K L : SSet.{u}} {f g : K ⟶ L} (H : SSet.Homotopy f g) :
    SSet.mapπ₀ f = SSet.mapπ₀ g := by
  funext c
  obtain ⟨v, rfl⟩ := c.mk_surjective
  let deg : K _⦋1⦌ := K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let cyl : (K ⊗ (Δ[1] : SSet.{u})) _⦋1⦌ := (deg, id1)
  let edge : L _⦋1⦌ := H.h.app (op ⦋1⦌) cyl
  apply π₀.sound (.mk edge ?_ ?_)
  · change (L.map (SimplexCategory.δ (1 : Fin 2)).op) (H.h.app (op ⦋1⦌) cyl) =
      f.app (op ⦋0⦌) v
    have hnat := NatTrans.naturality_apply H.h (SimplexCategory.δ (1 : Fin 2)).op cyl
    have h0 := congrArg (fun φ : K _⦋0⦌ ⟶ L _⦋0⦌ ↦ φ v) (NatTrans.congr_app H.h₀ (op ⦋0⦌))
    rw [← hnat, ← h0]
    change H.h.app (op ⦋0⦌) _ = H.h.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) v)
    apply congrArg (H.h.app (op ⦋0⦌))
    apply Prod.ext
    · change (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
        K.map (SimplexCategory.δ (1 : Fin 2)).op) v = v
      rw [← K.map_comp]
      have hid : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.δ (1 : Fin 2)).op =
          𝟙 (op ⦋0⦌) := by
        apply Quiver.Hom.unop_inj
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [hid, K.map_id]
      rfl
    · apply SSet.stdSimplex.objEquiv.injective
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have hleft : (SSet.stdSimplex.objEquiv (((K ⊗ (Δ[1] : SSet.{u})).map
          (SimplexCategory.δ (1 : Fin 2)).op) cyl).2).toOrderHom 0 = 0 := by
        rfl
      have hright : (SSet.stdSimplex.objEquiv (SSet.ι₀.app (op ⦋0⦌) v).2).toOrderHom 0 = 0 :=
        SSet.ι₀_app_snd_apply v 0
      exact congrArg Fin.val (hleft.trans hright.symm)
  · change (L.map (SimplexCategory.δ (0 : Fin 2)).op) (H.h.app (op ⦋1⦌) cyl) =
      g.app (op ⦋0⦌) v
    have hnat := NatTrans.naturality_apply H.h (SimplexCategory.δ (0 : Fin 2)).op cyl
    have h1 := congrArg (fun φ : K _⦋0⦌ ⟶ L _⦋0⦌ ↦ φ v) (NatTrans.congr_app H.h₁ (op ⦋0⦌))
    rw [← hnat, ← h1]
    change H.h.app (op ⦋0⦌) _ = H.h.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) v)
    apply congrArg (H.h.app (op ⦋0⦌))
    apply Prod.ext
    · change (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫
        K.map (SimplexCategory.δ (0 : Fin 2)).op) v = v
      rw [← K.map_comp]
      have hid : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.δ (0 : Fin 2)).op =
          𝟙 (op ⦋0⦌) := by
        apply Quiver.Hom.unop_inj
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      rw [hid, K.map_id]
      rfl
    · apply SSet.stdSimplex.objEquiv.injective
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have hleft : (SSet.stdSimplex.objEquiv (((K ⊗ (Δ[1] : SSet.{u})).map
          (SimplexCategory.δ (0 : Fin 2)).op) cyl).2).toOrderHom 0 = 1 := by
        rfl
      have hright : (SSet.stdSimplex.objEquiv (SSet.ι₁.app (op ⦋0⦌) v).2).toOrderHom 0 = 1 :=
        SSet.ι₁_app_snd_apply v 0
      exact congrArg Fin.val (hleft.trans hright.symm)

/-- A simplicial map with a simplicial homotopy inverse induces a bijection on `π₀`. -/
theorem bijective_mapπ₀_of_hasSimplicialHomotopyInverse {K L : SSet.{u}} {f : K ⟶ L}
    (hf : HasSimplicialHomotopyInverse f) : Function.Bijective (SSet.mapπ₀ f) := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hf
  have hL : Function.LeftInverse (SSet.mapπ₀ g) (SSet.mapπ₀ f) := by
    intro c
    have h := congrFun (mapπ₀_eq_of_homotopy H) c
    simpa only [SSet.mapπ₀_comp_apply, SSet.mapπ₀_id_apply] using h
  have hR : Function.RightInverse (SSet.mapπ₀ g) (SSet.mapπ₀ f) := by
    intro c
    have h := congrFun (mapπ₀_eq_of_homotopy H') c
    simpa only [SSet.mapπ₀_comp_apply, SSet.mapπ₀_id_apply] using h
  exact ⟨hL.injective, hR.surjective⟩

/-- **Two-target homotopy-equivalence detector.** Given `p : C(W, X)` and
homotopy equivalences `a : W ≃ₕ A` and `b : X ≃ₕ B`, if precomposition along
`p` is surjective on `π₀` at target `A` and injective on `π₀` at target `B`,
then `p` itself admits a two-sided homotopy inverse. -/
theorem exists_homotopyEquiv_of_twoTargetPiZeroTest
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(W, X))
    (a : ContinuousMap.HomotopyEquiv W A) (b : ContinuousMap.HomotopyEquiv X B)
    (hs : Function.Surjective (SSet.mapπ₀ (pre (T := A) p)))
    (hi : Function.Injective (SSet.mapπ₀ (pre (T := B) p))) :
    ∃ e : ContinuousMap.HomotopyEquiv W X, e.toFun = p := by
  obtain ⟨r0, hr⟩ := hs (π₀.mk (vertex a.toFun))
  obtain ⟨r, rfl⟩ := vertex_surj r0
  have har : (r.comp p).Homotopic a.toFun := (vertex_iff _ _).mp hr
  let g : C(X, W) := a.invFun.comp r
  have left : (g.comp p).Homotopic (ContinuousMap.id W) :=
    ((Homotopic.refl a.invFun).comp har).trans a.left_inv
  let q : C(X, X) := p.comp g
  have qp : (q.comp p).Homotopic p := (Homotopic.refl p).comp left
  have hbq : (b.toFun.comp q).Homotopic b.toFun := by
    apply (vertex_iff _ _).mp
    apply hi
    exact (vertex_iff _ _).mpr ((Homotopic.refl b.toFun).comp qp)
  have right : q.Homotopic (ContinuousMap.id X) :=
    (b.left_inv.comp (Homotopic.refl q)).symm.trans
      (((Homotopic.refl b.invFun).comp hbq).trans b.left_inv)
  exact ⟨⟨p, g, left, right⟩, rfl⟩

/-- A homotopy equivalence induces a bijection on `π₀ (family · T)` for every target `T`. -/
theorem pre_bijective_mapπ₀_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv W X) :
    Function.Bijective (SSet.mapπ₀ (pre (T := T) e.toFun)) :=
  bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_pre_of_homotopyEquiv e)

/-- Two-target characterization of homotopy equivalences in terms of `π₀` of
`family` when `W` and `X` have the homotopy types of `A` and `B`. -/
theorem exists_homotopyEquiv_iff_twoTargetPiZeroTest
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(W, X))
    (a : ContinuousMap.HomotopyEquiv W A) (b : ContinuousMap.HomotopyEquiv X B) :
    (∃ e : ContinuousMap.HomotopyEquiv W X, e.toFun = p) ↔
      Function.Surjective (SSet.mapπ₀ (pre (T := A) p)) ∧
      Function.Injective (SSet.mapπ₀ (pre (T := B) p)) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨(pre_bijective_mapπ₀_of_homotopyEquiv (T := A) e).2,
      (pre_bijective_mapπ₀_of_homotopyEquiv (T := B) e).1⟩
  · rintro ⟨hs, hi⟩
    exact exists_homotopyEquiv_of_twoTargetPiZeroTest p a b hs hi

/-- Two-target characterization of homotopy equivalences in terms of simplicial
homotopy equivalences on `family` when `W` and `X` have the homotopy types of
`A` and `B`. -/
theorem exists_homotopyEquiv_iff_twoTargetSimplicialHomotopyInverse
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(W, X))
    (a : ContinuousMap.HomotopyEquiv W A) (b : ContinuousMap.HomotopyEquiv X B) :
    (∃ e : ContinuousMap.HomotopyEquiv W X, e.toFun = p) ↔
      HasSimplicialHomotopyInverse (pre (T := A) p) ∧
      HasSimplicialHomotopyInverse (pre (T := B) p) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨hasSimplicialHomotopyInverse_pre_of_homotopyEquiv e,
      hasSimplicialHomotopyInverse_pre_of_homotopyEquiv e⟩
  · rintro ⟨hA, hB⟩
    exact exists_homotopyEquiv_of_twoTargetPiZeroTest p a b
      (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hA).2
      (bijective_mapπ₀_of_hasSimplicialHomotopyInverse hB).1

end HomotopyDetector

end

end ShapeMappingTests

end HigherToposTheory
