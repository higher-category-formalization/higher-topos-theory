module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.NerveEdgeLocalization
public import HigherToposTheory.Chapter1.StrictCoherentDiagrams
public import HigherToposTheory.Chapter4.MixedNerveInvariance
public import LeanFormalizations.Quasicategories.WalkingIdempotent
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.DiscreteNerves
import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import all HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter1.StrictCoherentDiagrams
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.TopologicalNerveUniverse
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CategoricalInverses
import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise

/-!
# Strict functors and homotopy coherent diagrams

[HTT Remark 1.2.6.1, printed p. 38](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=56)
(April 9, 2017).

Let `I` be an ordinary category and `C` a topological category (with hom spaces in `Type u`
and objects in an independent universe `Type v`).

1. **Strict functors induce constant-homotopy coherent diagrams**:
   Every ordinary functor `F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C`
   induces a map of simplicial sets `coherentDiagramOfFunctor F : nerve I ⟶ topologicalNerve C`
   (and `coherentDiagramOfSmallFunctor` when `I` is small and `C` has objects in an arbitrary
   universe `Type v`). When `u = v`, this coincides with
   `TopologicalCategory.coherentDiagramOfStrict F`. On vertices it recovers `F.obj`, on edges it
   recovers `F.map`, and on every higher simplex every enriched hom map factors through the
   terminal simplicial set and evaluates to the constant continuous map at the strict composite
   `underlyingPoint (F.map (c.map (homOfLE h)))`.
2. **Coherent lifting along topological equivalences (mixed universes)**:
   For any topological equivalence `Φ : C ⟶ D` between topological categories in
   `TopologicalCategory.{u, v}`, postcomposition on coherent diagrams is a categorical equivalence
   and every coherent diagram in `D` (in particular every strict diagram) lifts up to equivalence
   in `Fun(K, N(C))`.
3. **Failure of the converse (strict inequality)**:
   On the walking 2-simplex `ULift (Fin 3)` into `TopologicalCategory.unitIntervalMonoid`, an
   explicit homotopy coherent triangle witnesses `1/2 * 1/2 = 1/4 ≃ 1` by a non-constant linear
   homotopy and is not equal to `coherentDiagramOfFunctor F` for any strict functor `F`.
4. **Failure of the converse even up to equivalence, and failure of strict lifting**:
   The additive submonoid `{0} ∪ [1, ∞)` of `ℝ` (lifted to universe `u`) forms a one-object
   topological category `rayCategory` with a genuine topological equivalence `collapseRay` onto
   `discreteTopologicalCategory WalkingIdem`. The strict identity diagram of the walking
   idempotent lifts coherently along `collapseRay` to a homotopy coherent diagram `q`, whereas
   no strict functor into `rayCategory` lifts it even up to equivalence; consequently `q` is not
   equivalent (`¬ AreHomotopic`) to `coherentDiagramOfFunctor F` for any strict functor `F`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory EnrichedOrdinaryCategory
  Functor.LaxMonoidal MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory Topology

universe u v

namespace HigherToposTheory
namespace CoherentDiagramComparison

noncomputable section

/-! ### 1. Strict functors induce constant-homotopy coherent diagrams -/

/-- The canonical functor from the underlying ordinary category of a topological category
to the underlying ordinary category of its singular simplicial enrichment. Each point of a
hom space is sent to its constant singular vertex. -/
@[expose] def underlyingToSingular (C : TopologicalCategory.{u, v}) :
    ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C ⥤
      ForgetEnrichment SSet.{u} (singularEnrichment C) where
  obj x := ForgetEnrichment.of SSet.{u}
    (show singularEnrichment C from
      ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x)
  map {x y} f := ForgetEnrichment.homOf SSet.{u}
    (X := (show singularEnrichment C from
      ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x))
    (Y := (show singularEnrichment C from
      ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) y))
    (ε cgSingular.{u} ≫ cgSingular.{u}.map
      (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) f))
  map_id x := by
    rw [ForgetEnrichment.homTo_id, ← ForgetEnrichment.homOf_eId SSet.{u}]
    rfl
  map_comp {x y z} f g := by
    rw [← ForgetEnrichment.homOf_comp]
    congr 1
    change ε cgSingular.{u} ≫ cgSingular.{u}.map
      ((λ_ (𝟙_ CompactlyGeneratedWeakHausdorff.{u})).inv ≫
        (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) f ⊗ₘ
          ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) g) ≫
        eComp CompactlyGeneratedWeakHausdorff.{u}
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x)
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) y)
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) z)) =
      (λ_ (𝟙_ SSet.{u})).inv ≫
        ((ε cgSingular.{u} ≫ cgSingular.{u}.map
            (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) f)) ⊗ₘ
          (ε cgSingular.{u} ≫ cgSingular.{u}.map
            (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) g))) ≫
        μ cgSingular.{u} _ _ ≫ cgSingular.{u}.map
          (eComp CompactlyGeneratedWeakHausdorff.{u}
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) y)
            (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) z))
    rw [unitPoint_tensorHom_comp_μ_assoc, ← Functor.map_comp, Category.assoc]

/-- The functor between underlying ordinary categories induced by an enriched functor of
topological categories. -/
@[expose] def forgetEnrichmentFunctor {C D : TopologicalCategory.{u, v}} (H : C ⟶ D) :
    ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C ⥤
      ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} D where
  obj x := ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u}
    (H.obj (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x))
  map {x y} f := ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
    (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) f ≫
      H.map (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) y))
  map_id x := by
    rw [ForgetEnrichment.homTo_id, H.map_id]
    exact ForgetEnrichment.homOf_eId CompactlyGeneratedWeakHausdorff.{u}
      (H.obj (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x))
  map_comp {x y z} f g := by
    rw [← ForgetEnrichment.homOf_comp]
    congr 1
    simp only [ForgetEnrichment.homTo_comp, Category.assoc,
      H.map_comp, tensorHom_comp_tensorHom_assoc]

/-- Evaluating the constant singular simplex associated to an underlying morphism at any
topological simplex point recovers the morphism point itself. -/
theorem underlyingToSingular_map_apply {C : TopologicalCategory.{u, v}}
    {x y : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} (f : x ⟶ y)
    (d : SimplexCategoryᵒᵖ) (t : Convexity.StdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv _ d
      ((singularEnrichmentHomIso C
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x)
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) y)).hom.app d
        ((eHomEquiv SSet.{u} ((underlyingToSingular C).map f)).app d PUnit.unit)) t =
      TopologicalCategory.underlyingPoint f :=
  congrArg (cgContinuousMap (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) f))
    (Subsingleton.elim (α := PUnit.{u + 1}) _ _)

/-- Passing from underlying morphisms of a topological category to its singular enrichment is
faithful (injective on hom sets). -/
theorem underlyingToSingular_map_injective {C : TopologicalCategory.{u, v}}
    {x y : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C} {f g : x ⟶ y}
    (h : (underlyingToSingular C).map f = (underlyingToSingular C).map g) : f = g := by
  have hpt : TopologicalCategory.underlyingPoint f = TopologicalCategory.underlyingPoint g :=
    congrArg (fun m ↦
      TopCat.toSSetObjEquiv _ (op ⦋0⦌)
        ((singularEnrichmentHomIso C
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) x)
          (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) y)).hom.app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} m).app (op ⦋0⦌) PUnit.unit))
        (Convexity.StdSimplex.single (R := ℝ) (0 : Fin 1))) h
  have hhom : ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) f =
      ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C) g := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro p
    cases p
    exact hpt
  exact congrArg (ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u} (C := C)) hhom

/-- **HTT Remark 1.2.6.1**: every strict functor
`F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C` from an ordinary category `I`
into a topological category `C` determines a homotopy coherent diagram `N(I) ⟶ N(C)` with
constant higher homotopies, in arbitrary independent universes `u, v`. -/
@[expose] def coherentDiagramOfFunctor {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) :
    nerve I ⟶ topologicalNerve C :=
  nerveMap (F ⋙ underlyingToSingular C) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (singularEnrichment C))

/-- The universe-lifted ordinary nerve map associated to a small diagram in a mixed-universe
topological category. -/
@[expose] def smallFunctorOrdinaryNerve {I : Type u} [SmallCategory I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) :
    SSet.uliftFunctor.{v, u}.obj (nerve I) ⟶
      nerve (ForgetEnrichment SSet.{u} (singularEnrichment C)) where
  app _ := ↾fun c ↦ c.down ⋙ F ⋙ underlyingToSingular C
  naturality _ _ _ := rfl

/-- The small-index version of `coherentDiagramOfFunctor`: a strict functor from a small
category `I : Type u` into a topological category `C` with hom spaces in `Type u` and objects
in an arbitrary universe `Type v` (such as `CG`) determines a coherent diagram out of the
universe-lifted nerve of `I`. -/
@[expose] def coherentDiagramOfSmallFunctor {I : Type u} [SmallCategory I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) :
    SSet.uliftFunctor.{v, u}.obj (nerve I) ⟶ topologicalNerve C :=
  smallFunctorOrdinaryNerve F ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (singularEnrichment C))

/-- On vertices, `coherentDiagramOfSmallFunctor F` recovers `F.obj i`. -/
theorem coherentDiagramOfSmallFunctor_vertex {I : Type u} [SmallCategory I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) (i : I) :
    TopologicalCategory.originalNerveVertexEquiv C
      ((coherentDiagramOfSmallFunctor F).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm i))) =
      ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) (F.obj i) := by
  unfold coherentDiagramOfSmallFunctor smallFunctorOrdinaryNerve
    TopologicalCategory.originalNerveVertexEquiv simplicialNerveVertexEquiv
  rfl

/-- All higher homotopies of `coherentDiagramOfSmallFunctor F` are pointwise constant at the
strict composite `underlyingPoint (F.map (c.map (homOfLE h)))`. -/
theorem coherentDiagramOfSmallFunctor_homotopy_const {I : Type u} [SmallCategory I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {n : ℕ} (c : (nerve I) _⦋n⦌)
    (a b : SimplicialThickening (ULift.{u} (Fin (n + 1)))) (h : a.as.down ≤ b.as.down)
    (d : SimplexCategoryᵒᵖ) (p : (a ⟶[SSet.{u}] b).obj d)
    (t : Convexity.StdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv _ d
      ((singularEnrichmentHomIso C
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C)
          (F.obj (c.obj a.as.down)))
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C)
          (F.obj (c.obj b.as.down)))).hom.app d
        ((((coherentDiagramOfSmallFunctor F).app (op ⦋n⦌) (ULift.up c)).map a b).app d p)) t =
      TopologicalCategory.underlyingPoint (F.map (c.map (homOfLE h))) := by
  have hmap : ((coherentDiagramOfSmallFunctor F).app (op ⦋n⦌) (ULift.up c)).map a b =
      toUnit _ ≫ eHomEquiv SSet.{u} ((underlyingToSingular C).map (F.map (c.map (homOfLE h)))) :=
    ordinaryChainSimplex_map (c ⋙ F ⋙ underlyingToSingular C) a b h
  rw [hmap]
  exact underlyingToSingular_map_apply (F.map (c.map (homOfLE h))) d t

/-- On an `n`-simplex `c` of `nerve I`, `coherentDiagramOfFunctor F` produces the constant
enriched simplex `ordinaryChainSimplex (c ⋙ F ⋙ underlyingToSingular C)`. -/
theorem coherentDiagramOfFunctor_app {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    (d : SimplexCategoryᵒᵖ) (c : (nerve I).obj d) :
    (coherentDiagramOfFunctor F).app d c =
      ordinaryChainSimplex (c ⋙ F ⋙ underlyingToSingular C) :=
  rfl

/-- In a common ambient universe (`u = v`), `coherentDiagramOfFunctor F` coincides literally
with `TopologicalCategory.coherentDiagramOfStrict F`. -/
theorem coherentDiagramOfFunctor_eq_coherentDiagramOfStrict {I : Type u} [SmallCategory I]
    {C : TopologicalCategory.{u, u}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) :
    coherentDiagramOfFunctor F = TopologicalCategory.coherentDiagramOfStrict F := by
  ext d c
  rw [TopologicalCategory.coherentDiagramOfStrict, TopologicalCategory.coherentDiagramOfEnriched,
    discreteTopologicalNerveIso_hom]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  change (ordinaryChainSimplex (c ⋙ F ⋙ underlyingToSingular C)).map i j ≫ 𝟙 _ =
    (((discreteNerveChain c).map i j ≫ (discreteSingularComparison I).map _ _) ≫
      (enrichedFunctorTransport (C := TopologicalCategory.discreteTopologicalCategory I) (D := C)
        cgSingular.{u} (TopologicalCategory.strictDiagramEnrichment F)).map _ _)
  rw [Category.comp_id]
  by_cases h : i.as.down ≤ j.as.down
  · rw [ordinaryChainSimplex_map (c ⋙ F ⋙ underlyingToSingular C) i j h]
    ext q : 2
    ext p
    let p : ComposableArrows (SimplicialThickening.Path i.as j.as) q.unop.len := p
    have hle : homOfLE (pathDownLE (i := i) (j := j) (p.obj 0)) = homOfLE h :=
      Subsingleton.elim _ _
    apply ULift.ext
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro t
    change TopologicalCategory.underlyingPoint (F.map (c.map (homOfLE h))) =
      TopologicalCategory.underlyingPoint
        (F.map (c.map (homOfLE (pathDownLE (i := i) (j := j) (p.obj 0)))))
    rw [hle]
  · ext q : 2
    ext p
    let p : ComposableArrows (SimplicialThickening.Path i.as j.as) q.unop.len := p
    exact (h (pathDownLE (i := i) (j := j) (p.obj 0))).elim

/-- On vertices (0-simplices), `coherentDiagramOfFunctor F` evaluates to the object `F.obj i`. -/
theorem coherentDiagramOfFunctor_vertex {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) (i : I) :
    TopologicalCategory.originalNerveVertexEquiv C
      ((coherentDiagramOfFunctor F).app (op ⦋0⦌) (nerveEquiv.symm i)) =
      ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C) (F.obj i) := by
  unfold coherentDiagramOfFunctor TopologicalCategory.originalNerveVertexEquiv
    simplicialNerveVertexEquiv
  rfl

/-- On any `n`-simplex, the object assignment of the resulting thickened-ordinal functor is
given pointwise by `F.obj`. -/
theorem coherentDiagramOfFunctor_app_obj {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {n : ℕ} (c : (nerve I) _⦋n⦌) (k : SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
    ((coherentDiagramOfFunctor F).app (op ⦋n⦌) c).obj k =
      ForgetEnrichment.of SSet.{u}
        (show singularEnrichment C from
          ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C)
            (F.obj (c.obj k.as.down))) :=
  rfl

/-- On edges (1-simplices), the enriched hom map of `coherentDiagramOfFunctor F` is constant
at the singular vertex of `F.map f`. -/
theorem coherentDiagramOfFunctor_edge {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {i j : I} (f : i ⟶ j) :
    ((coherentDiagramOfFunctor F).app (op ⦋1⦌) (ComposableArrows.mk₁ f)).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) =
    toUnit _ ≫ eHomEquiv SSet.{u} ((underlyingToSingular C).map (F.map f)) :=
  ordinaryChainSimplex_map (ComposableArrows.mk₁ f ⋙ F ⋙ underlyingToSingular C)
    (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) (by decide)

/-- Reading off the underlying morphism of the edge `(coherentDiagramOfFunctor F)(f)` recovers
`(underlyingToSingular C).map (F.map f)`. -/
theorem simplicialNerveEdgeHom_coherentDiagramOfFunctor {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {i j : I} (f : i ⟶ j) :
    simplicialNerveEdgeHom
      ((coherentDiagramOfFunctor F).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (underlyingToSingular C).map (F.map f) := by
  apply (eHomEquiv SSet.{u}).injective
  refine (eHomEquiv_thickeningFunctorHom _ _).trans ?_
  refine (congrArg (_ ≫ ·) (coherentDiagramOfFunctor_edge F f)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ (𝟙 _))).trans
    (Category.id_comp _)

/-- **Constant higher homotopies (simplicial form)**: for every `n`-simplex `c` of `nerve I`
and every pair `a ≤ b` in `Fin (n + 1)`, the enriched hom map on the cubical parameter space
`(a ⟶[SSet] b)` factors through the terminal simplicial set `𝟙_ SSet` at the strict composite
`F.map (c.map (homOfLE h))`. -/
theorem coherentDiagramOfFunctor_map_eq_const {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {n : ℕ} (c : (nerve I) _⦋n⦌)
    (a b : SimplicialThickening (ULift.{u} (Fin (n + 1)))) (h : a.as.down ≤ b.as.down) :
    ((coherentDiagramOfFunctor F).app (op ⦋n⦌) c).map a b =
      toUnit _ ≫ eHomEquiv SSet.{u} ((underlyingToSingular C).map (F.map (c.map (homOfLE h)))) :=
  ordinaryChainSimplex_map (c ⋙ F ⋙ underlyingToSingular C) a b h

/-- **Constant higher homotopies (pointwise topological form)**: for every `n`-simplex `c`
of `nerve I`, every pair `a ≤ b`, every simplicial degree `d`, every cubical parameter simplex
`p`, and every point `t` of the topological `d`-simplex, the induced continuous map into the
topological hom space is identically equal to `underlyingPoint (F.map (c.map (homOfLE h)))`. -/
theorem coherentDiagramOfFunctor_homotopy_const {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C)
    {n : ℕ} (c : (nerve I) _⦋n⦌)
    (a b : SimplicialThickening (ULift.{u} (Fin (n + 1)))) (h : a.as.down ≤ b.as.down)
    (d : SimplexCategoryᵒᵖ) (p : (a ⟶[SSet.{u}] b).obj d)
    (t : Convexity.StdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv _ d
      ((singularEnrichmentHomIso C
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C)
          (F.obj (c.obj a.as.down)))
        (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} (C := C)
          (F.obj (c.obj b.as.down)))).hom.app d
        ((((coherentDiagramOfFunctor F).app (op ⦋n⦌) c).map a b).app d p)) t =
      TopologicalCategory.underlyingPoint (F.map (c.map (homOfLE h))) := by
  rw [coherentDiagramOfFunctor_map_eq_const F c a b h]
  exact underlyingToSingular_map_apply (F.map (c.map (homOfLE h))) d t

/-- Naturality of `coherentDiagramOfFunctor` with respect to reindexing along an ordinary
functor `G : J ⥤ I`. -/
@[reassoc]
theorem nerveMap_comp_coherentDiagramOfFunctor {J I : Type v} [Category.{u} J] [Category.{u} I]
    {C : TopologicalCategory.{u, v}} (G : J ⥤ I)
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) :
    nerveMap G ≫ coherentDiagramOfFunctor F = coherentDiagramOfFunctor (G ⋙ F) := by
  ext d c
  rfl

/-- Functoriality of `coherentDiagramOfFunctor` with respect to postcomposition with an
enriched functor `H : C ⟶ D` of topological categories. -/
@[reassoc]
theorem coherentDiagramOfFunctor_comp_topologicalNerve {I : Type v} [Category.{u} I]
    {C D : TopologicalCategory.{u, v}}
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C) (H : C ⟶ D) :
    coherentDiagramOfFunctor F ≫ topologicalNerveFunctor.map H =
      coherentDiagramOfFunctor (F ⋙ forgetEnrichmentFunctor H) := by
  ext d c
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
  change ((ordinaryChainSimplex (c ⋙ F ⋙ underlyingToSingular C)).map a b ≫
      (enrichedFunctorTransport (C := C) (D := D) cgSingular.{u} H).map _ _) ≫ 𝟙 _ =
    (ordinaryChainSimplex
      (c ⋙ (F ⋙ forgetEnrichmentFunctor H) ⋙ underlyingToSingular D)).map a b
  rw [Category.comp_id]
  by_cases h : a.as.down ≤ b.as.down
  · rw [ordinaryChainSimplex_map _ a b h, ordinaryChainSimplex_map _ a b h]
    refine (Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) ?_)
    change (ε cgSingular.{u} ≫ cgSingular.{u}.map
        (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C)
          (F.map (c.map (homOfLE h))))) ≫
      cgSingular.{u}.map (H.map _ _) =
      ε cgSingular.{u} ≫ cgSingular.{u}.map
        (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := C)
          (F.map (c.map (homOfLE h))) ≫ H.map _ _)
    rw [Category.assoc, ← Functor.map_comp]
  · ext q : 2
    ext p
    let p : ComposableArrows (SimplicialThickening.Path a.as b.as) q.unop.len := p
    exact (h (pathDownLE (i := a) (j := b) (p.obj 0))).elim

/-- Distinct strict functors induce distinct homotopy coherent diagrams. -/
theorem coherentDiagramOfFunctor_injective {I : Type v} [Category.{u} I]
    {C : TopologicalCategory.{u, v}} :
    Function.Injective (coherentDiagramOfFunctor (I := I) (C := C)) := by
  intro F G hFG
  have hobj : ∀ i : I, F.obj i = G.obj i := fun i ↦ by
    have h0 := congrArg (fun φ : nerve I ⟶ topologicalNerve C ↦
      TopologicalCategory.originalNerveVertexEquiv C (φ.app (op ⦋0⦌) (nerveEquiv.symm i))) hFG
    exact congrArg (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} (C := C)) h0
  refine CategoryTheory.Functor.ext hobj fun i j f ↦ ?_
  have h1s : (coherentDiagramOfFunctor F).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (coherentDiagramOfFunctor G).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    congrArg (fun φ : nerve I ⟶ topologicalNerve C ↦ φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hFG
  have h1 : HEq (simplicialNerveEdgeHom
      ((coherentDiagramOfFunctor F).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
      (simplicialNerveEdgeHom
        ((coherentDiagramOfFunctor G).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :=
    congr_arg_heq simplicialNerveEdgeHom h1s
  rw [simplicialNerveEdgeHom_coherentDiagramOfFunctor,
    simplicialNerveEdgeHom_coherentDiagramOfFunctor] at h1
  have hpt_of_heq : ∀ {x y x' y' : ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C}
      (hx : x = x') (hy : y = y') (f₁ : x ⟶ y) (f₂ : x' ⟶ y'),
      HEq ((underlyingToSingular C).map f₁) ((underlyingToSingular C).map f₂) →
      f₁ = eqToHom hx ≫ f₂ ≫ eqToHom hy.symm := by
    intro x y x' y' hx hy f₁ f₂ hm
    subst hx hy
    simpa using underlyingToSingular_map_injective (eq_of_heq hm)
  exact hpt_of_heq (hobj i) (hobj j) (F.map f) (G.map f) h1

/-! ### 2. Coherent lifting along topological equivalences (mixed universes) -/

/-- For any topological equivalence `Φ : C ⟶ D` between topological categories in arbitrary
independent universes `u, v`, postcomposition on coherent diagram quasicategories is a
categorical equivalence. -/
theorem coherentDiagramPostcomposition_isCategoricalEquivalence_mixed
    {C D : TopologicalCategory.{u, v}} (Φ : C ⟶ D)
    (hΦ : TopologicalCategory.IsGeometricEquivalence Φ) (K : SSet.{max u v}) :
    SimplicialMap.IsCategoricalEquivalence ((ihom K).map (topologicalNerveFunctor.map Φ)) := by
  let : (topologicalNerveFunctor.obj C).Quasicategory := topologicalNerve_quasicategory C
  let : (topologicalNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory D
  exact ((TopologicalCategory.isGeometricEquivalence_iff_mixedNerve Φ).1 hΦ).functorSimplicialSet_postcomp K

/-- **HTT Remark 1.2.6.1 (coherent lifting, mixed universes)**: any coherent diagram
`p : K ⟶ topologicalNerve D` lifts up to equivalence in `Fun(K, N(D))` along any topological
equivalence `Φ : C ⟶ D`. -/
theorem exists_coherentDiagramLift_mixed {C D : TopologicalCategory.{u, v}} (Φ : C ⟶ D)
    (hΦ : TopologicalCategory.IsGeometricEquivalence Φ)
    {K : SSet.{max u v}} (p : K ⟶ topologicalNerve D) :
    ∃ q : K ⟶ topologicalNerve C, AreHomotopic (q ≫ topologicalNerveFunctor.map Φ) p := by
  let : (topologicalNerve C).Quasicategory := topologicalNerve_quasicategory C
  let : (topologicalNerve D).Quasicategory := topologicalNerve_quasicategory D
  have hf : SSet.categoricalEquivalences (topologicalNerveMap Φ) :=
    ((TopologicalCategory.isGeometricEquivalence_iff_mixedNerve Φ).1 hΦ).categoricalEquivalences
  obtain ⟨g, -, hg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1 hf
  have h := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg
  refine ⟨p ≫ g, ?_⟩
  change AreHomotopic ((p ≫ g) ≫ topologicalNerveMap Φ) p
  simpa only [Category.assoc, Category.comp_id] using h.comp_left p

/-- In particular, any strictly commutative diagram
`F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} D` lifts up to equivalence along
any topological equivalence `Φ : C ⟶ D` to a homotopy coherent diagram
`q : nerve I ⟶ topologicalNerve C`. -/
theorem exists_coherentDiagramLift_of_strict_mixed {I : Type v} [Category.{u} I]
    {C D : TopologicalCategory.{u, v}} (Φ : C ⟶ D)
    (hΦ : TopologicalCategory.IsGeometricEquivalence Φ)
    (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} D) :
    ∃ q : nerve I ⟶ topologicalNerve C,
      AreHomotopic (q ≫ topologicalNerveFunctor.map Φ) (coherentDiagramOfFunctor F) :=
  exists_coherentDiagramLift_mixed Φ hΦ (coherentDiagramOfFunctor F)

/-! ### 3. Explicit non-strict homotopy coherent triangle (failure of strict equality) -/

section NonStrictTriangle

private abbrev UMonoid := TopologicalCategory.unitIntervalMonoid.{u, u}

private abbrev halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev quarterI : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
private abbrev oneI : unitInterval := 1

private abbrev uPoint : UMonoid.{u} := PUnit.unit

private def uHom (t : unitInterval) :
    ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} uPoint.{u} ⟶
      ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} uPoint.{u} :=
  ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
    (cgHom (ContinuousMap.const _ (ULift.up t)))

private def uSingHom (t : unitInterval) :
    ForgetEnrichment.of SSet.{u} (show singularEnrichment UMonoid.{u} from uPoint.{u}) ⟶
      ForgetEnrichment.of SSet.{u} (show singularEnrichment UMonoid.{u} from uPoint.{u}) :=
  (underlyingToSingular UMonoid.{u}).map (uHom t)

private theorem uSingHom_oneI :
    uSingHom.{u} oneI =
      𝟙 (ForgetEnrichment.of SSet.{u} (show singularEnrichment UMonoid.{u} from uPoint.{u})) := by
  have h1 : uHom.{u} oneI =
      𝟙 (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} uPoint.{u}) := by
    have hhom : ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := UMonoid.{u})
        (uHom.{u} oneI) =
        ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} (C := UMonoid.{u})
          (𝟙 (ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} uPoint.{u})) := by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro p
      cases p
      rfl
    exact congrArg (ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u} (C := UMonoid.{u})) hhom
  exact (congrArg (underlyingToSingular UMonoid.{u}).map h1).trans
    ((underlyingToSingular UMonoid.{u}).map_id _)

/-- The non-constant linear path in `[0, 1]` from `1` to `1/4`, regarded as a 1-simplex in the
singular complex of the hom space of `unitIntervalMonoid`. -/
private def trianglePathSimplex :
    (cgSingular.{u}.obj (uPoint.{u} ⟶[CompactlyGeneratedWeakHausdorff.{u}] uPoint.{u})) _⦋1⦌ :=
  ULift.up <| cgHom ⟨fun z ↦ ULift.up <|
    Set.Icc.convexComb oneI quarterI
      ⟨z.down.weights 1, z.down.weights_nonneg 1, z.down.weights_apply_le_one 1⟩,
    continuous_uliftUp.comp <|
      (Set.Icc.continuous_convexComb oneI quarterI).comp <|
        Continuous.subtype_mk
          (((continuous_apply (1 : Fin 2)).comp
            (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous).comp
            continuous_uliftDown) _⟩

/-- Classify paths from `0` to `2` in `Fin 3` by whether they pass through `1`. -/
private def classifyMidPath :
    SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up 2) ⥤ ULift.{u} (Fin 2) where
  obj p := by
    classical
    exact if ULift.up (1 : Fin 3) ∈ p.I then ULift.up 1 else ULift.up 0
  map {p q} h := by
    classical
    refine homOfLE ?_
    have hsub : p.I ⊆ q.I := leOfHom h.hom
    by_cases hp : ULift.up (1 : Fin 3) ∈ p.I
    · simp only [hp, hsub hp, ↓reduceIte, le_rfl]
    · simp only [hp, ↓reduceIte]
      split_ifs
      · exact Fin.zero_le 1
      · exact le_rfl

private def nonStrictLongMap :
    (SimplicialThickening.mk (ULift.up (0 : Fin 3)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up (2 : Fin 3))) ⟶
    (show singularEnrichment UMonoid.{u} from uPoint.{u}) ⟶[SSet.{u}] uPoint.{u} :=
  nerveMap classifyMidPath.{u} ≫
    (stdSimplex.isoNerve.{u} 1).inv ≫
    SSet.yonedaEquiv.symm trianglePathSimplex.{u}

private theorem eq_of_downward_fin3 {i j : SimplicialThickening (ULift.{u} (Fin 3))}
    (h : j.as < i.as) {X Y : SSet.{u}} (r : X ⟶ (i ⟶[SSet.{u}] j)) (f g : X ⟶ Y) : f = g := by
  ext d x
  exact (not_le_of_gt h (SimplicialThickening.Path.le
    (show SimplicialThickening.Path i.as j.as from (r.app d x).obj 0))).elim

private def nonStrictTriangleMap (i j : SimplicialThickening (ULift.{u} (Fin 3))) :
    (i ⟶[SSet.{u}] j) ⟶
      ((show singularEnrichment UMonoid.{u} from uPoint.{u}) ⟶[SSet.{u}] uPoint.{u}) :=
  if h0 : i.as.down = 0 ∧ j.as.down = 2 then
    eqToHom (by
      cases i with | mk a => cases a with | up a =>
      cases j with | mk b => cases b with | up b =>
      dsimp at h0
      rw [h0.1, h0.2]) ≫ nonStrictLongMap.{u}
  else if h1 : i.as.down = j.as.down then
    toUnit _ ≫ eHomEquiv SSet.{u} (uSingHom oneI)
  else if h2 : i.as.down < j.as.down then
    toUnit _ ≫ eHomEquiv SSet.{u} (uSingHom halfI)
  else
    (simplicialThickening_isInitial_of_lt i j
      (show j.as < i.as from lt_of_le_of_ne (not_lt.mp h2)
        (fun h ↦ h1 (congrArg ULift.down h.symm)))).to _

private theorem toTop_const_apply (b : Fin 2) (d : SimplexCategory)
    (t : SimplexCategory.toTop.{u}.obj d) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.const d ⦋1⦌ b) t =
      ULift.up (Convexity.StdSimplex.single b) :=
  ULift.ext (Convexity.StdSimplex.map_const t.down b)

private theorem trianglePathSimplex_eval_const (b : Fin 2)
    (d : SimplexCategoryᵒᵖ) (t : (cgSimplex.{u}.obj d.unop).obj) :
    let α : d.unop ⟶ ⦋1⦌ := SimplexCategory.const d.unop ⦋1⦌ b
    (cgContinuousMap (((cgSingular.{u}.obj
      (uPoint.{u} ⟶[CompactlyGeneratedWeakHausdorff.{u}] uPoint.{u})).map α.op
      trianglePathSimplex.{u}).down) t).down =
      if b = 0 then oneI else quarterI := by
  intro α
  apply Subtype.ext
  change ((Set.Icc.convexComb oneI quarterI
    ⟨(SimplexCategory.toTop.{u}.map α t).down.weights 1,
      (SimplexCategory.toTop.{u}.map α t).down.weights_nonneg 1,
      (SimplexCategory.toTop.{u}.map α t).down.weights_apply_le_one 1⟩ : unitInterval) : ℝ) = _
  have hw : (SimplexCategory.toTop.{u}.map α t).down.weights 1 = if b = 0 then 0 else 1 := by
    rw [toTop_const_apply b d.unop t]
    fin_cases b <;> simp
  change ((1 - (SimplexCategory.toTop.{u}.map α t).down.weights 1) * (oneI : ℝ) +
    (SimplexCategory.toTop.{u}.map α t).down.weights 1 * (quarterI : ℝ)) = _
  rw [hw]
  fin_cases b
  · norm_num [oneI]
  · norm_num [quarterI]

private theorem nonStrictLongMap_eval (d : SimplexCategoryᵒᵖ)
    (p : (SimplicialThickening.mk (ULift.up (0 : Fin 3)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up (2 : Fin 3))).obj d)
    (hp : ∀ k : Fin (d.unop.len + 1), ULift.up (1 : Fin 3) ∈ (p.obj k).I)
    (t : (cgSimplex.{u}.obj d.unop).obj) :
    (cgContinuousMap ((nonStrictLongMap.{u}.app d p).down) t).down = quarterI := by
  rcases d with ⟨⟨m⟩⟩
  have hmap : ((nerveMap classifyMidPath.{u} ≫ (stdSimplex.isoNerve.{u} 1).inv).app (op ⦋m⦌) p) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1) := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SimplexCategory.Hom.ext
    ext k
    have hinv := SSet.stdSimplex.isoNerve_inv_app_apply (n := 1) (d := m)
      ((nerveMap classifyMidPath.{u}).app (op ⦋m⦌) p) k
    have hk : ((stdSimplex.isoNerve.{u} 1).inv.app (op ⦋m⦌)
        ((nerveMap classifyMidPath.{u}).app (op ⦋m⦌) p)) k = (1 : Fin 2) := by
      rw [hinv]
      change (classifyMidPath.{u}.obj (p.obj k)).down = 1
      simp [classifyMidPath, hp k]
    exact congrArg Fin.val hk
  have h1 : nonStrictLongMap.{u}.app (op ⦋m⦌) p =
      (cgSingular.{u}.obj (uPoint.{u} ⟶[CompactlyGeneratedWeakHausdorff.{u}] uPoint.{u})).map
        (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1).op trianglePathSimplex.{u} := by
    change (SSet.yonedaEquiv.symm trianglePathSimplex.{u}).app (op ⦋m⦌)
      ((nerveMap classifyMidPath.{u} ≫ (stdSimplex.isoNerve.{u} 1).inv).app (op ⦋m⦌) p) = _
    rw [hmap]
    rfl
  rw [h1]
  simpa using trianglePathSimplex_eval_const 1 (op ⦋m⦌) t

private theorem nonStrictLongMap_direct_vertex :
    let direct : SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up 2) :=
      thickeningEndpointPath (ULift.up (0 : Fin 3)) (ULift.up 2) (by decide)
    (cgContinuousMap ((nonStrictLongMap.{u}.app (op ⦋0⦌) (nerveEquiv.symm direct)).down)
      (ULift.up (Convexity.StdSimplex.single 0))).down = oneI := by
  intro direct
  have hnot : ULift.up (1 : Fin 3) ∉ direct.I := by
    intro h
    change ULift.up (1 : Fin 3) ∈ ({ULift.up (0 : Fin 3), ULift.up (2 : Fin 3)} : Set _) at h
    rcases Set.mem_insert_iff.mp h with h0 | h2
    · exact (by decide : (1 : Fin 3) ≠ 0) (congrArg ULift.down h0)
    · exact (by decide : (1 : Fin 3) ≠ 2) (congrArg ULift.down (Set.mem_singleton_iff.mp h2))
  have hmap : ((nerveMap classifyMidPath.{u} ≫ (stdSimplex.isoNerve.{u} 1).inv).app (op ⦋0⦌)
      (nerveEquiv.symm direct)) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply SimplexCategory.Hom.ext
    ext k
    fin_cases k
    have hinv := SSet.stdSimplex.isoNerve_inv_app_apply (n := 1) (d := 0)
      ((nerveMap classifyMidPath.{u}).app (op ⦋0⦌) (nerveEquiv.symm direct)) 0
    have hk : ((stdSimplex.isoNerve.{u} 1).inv.app (op ⦋0⦌)
        ((nerveMap classifyMidPath.{u}).app (op ⦋0⦌) (nerveEquiv.symm direct))) 0 = (0 : Fin 2) := by
      rw [hinv]
      change (classifyMidPath.{u}.obj direct).down = 0
      simp [classifyMidPath, hnot]
    exact congrArg Fin.val hk
  have h1 : nonStrictLongMap.{u}.app (op ⦋0⦌) (nerveEquiv.symm direct) =
      (cgSingular.{u}.obj (uPoint.{u} ⟶[CompactlyGeneratedWeakHausdorff.{u}] uPoint.{u})).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op trianglePathSimplex.{u} := by
    change (SSet.yonedaEquiv.symm trianglePathSimplex.{u}).app (op ⦋0⦌)
      ((nerveMap classifyMidPath.{u} ≫ (stdSimplex.isoNerve.{u} 1).inv).app (op ⦋0⦌)
        (nerveEquiv.symm direct)) = _
    rw [hmap]
    rfl
  rw [h1]
  simpa using trianglePathSimplex_eval_const 0 (op ⦋0⦌) (ULift.up (Convexity.StdSimplex.single 0))

private theorem cgSingular_μ_apply {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    (d : SimplexCategoryᵒᵖ) (a : (cgSingular.{u}.obj X).obj d)
    (b : (cgSingular.{u}.obj Y).obj d) (t : (cgSimplex.{u}.obj d.unop).obj) :
    cgContinuousMap (((μ cgSingular.{u} X Y).app d (a, b)).down) t =
      (cgContinuousMap a.down t, cgContinuousMap b.down t) := by
  apply Prod.ext
  · have h := congrArg (fun k ↦ k (a, b))
      (NatTrans.congr_app (Functor.Monoidal.μ_fst cgSingular.{u} X Y) d)
    exact congrArg (fun f : (cgSingular.{u}.obj X).obj d ↦ cgContinuousMap f.down t) h
  · have h := congrArg (fun k ↦ k (a, b))
      (NatTrans.congr_app (Functor.Monoidal.μ_snd cgSingular.{u} X Y) d)
    exact congrArg (fun f : (cgSingular.{u}.obj Y).obj d ↦ cgContinuousMap f.down t) h

private theorem uSingHom_comp_apply (d : SimplexCategoryᵒᵖ)
    (a b : (cgSingular.{u}.obj (uPoint.{u} ⟶[CompactlyGeneratedWeakHausdorff.{u}] uPoint.{u})).obj d)
    (t : (cgSimplex.{u}.obj d.unop).obj) :
    (cgContinuousMap (((eComp SSet.{u}
      (ForgetEnrichment.of SSet.{u} (show singularEnrichment UMonoid.{u} from uPoint.{u}))
      (ForgetEnrichment.of SSet.{u} (show singularEnrichment UMonoid.{u} from uPoint.{u}))
      (ForgetEnrichment.of SSet.{u} (show singularEnrichment UMonoid.{u} from uPoint.{u}))).app d
      (a, b)).down) t).down =
    (cgContinuousMap a.down t).down * (cgContinuousMap b.down t).down := by
  let X := uPoint.{u} ⟶[CompactlyGeneratedWeakHausdorff.{u}] uPoint.{u}
  have hμ := cgSingular_μ_apply (X := X) (Y := X) d a b t
  change (cgContinuousMap (eComp CompactlyGeneratedWeakHausdorff.{u} uPoint.{u} uPoint.{u} uPoint.{u})
    (cgContinuousMap (((μ cgSingular.{u} X X).app d (a, b)).down) t)).down = _
  rw [hμ]
  rfl

/-- The explicit 2-simplex of `topologicalNerve unitIntervalMonoid` with edges `1/2`, `1/2`, `1`
and non-constant linear homotopy `1 ≃ 1/4 = (1/2) * (1/2)`. -/
private def nonStrictTriangleSimplex : (topologicalNerve UMonoid.{u}) _⦋2⦌ where
  obj _ := ForgetEnrichment.of SSet.{u} uPoint.{u}
  map := nonStrictTriangleMap.{u}
  map_id i := by
    have hneq : ¬ (i.as.down = 0 ∧ i.as.down = 2) := by
      rintro ⟨h0, h2⟩
      rw [h0] at h2
      exact (by decide : (0 : Fin 3) ≠ 2) h2
    have hmap : nonStrictTriangleMap.{u} i i = toUnit _ ≫ eHomEquiv SSet.{u} (uSingHom oneI) := by
      unfold nonStrictTriangleMap
      simp [hneq]
      rfl
    rw [hmap, comp_toUnit_assoc, toUnit_unit, Category.id_comp, uSingHom_oneI, eHomEquiv_id]
  map_comp i j k := by
    rcases i with ⟨⟨i⟩⟩
    rcases j with ⟨⟨j⟩⟩
    rcases k with ⟨⟨k⟩⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      first
      | exact eq_of_downward_fin3 (i := ⟨⟨_⟩⟩) (j := ⟨⟨_⟩⟩) (by decide) (fst _ _) _ _
      | exact eq_of_downward_fin3 (i := ⟨⟨_⟩⟩) (j := ⟨⟨_⟩⟩) (by decide) (snd _ _) _ _
      | (ext d : 2; ext p;
          rcases p with ⟨p, q⟩;
          apply ULift.ext; apply ObjectProperty.hom_ext; apply ConcreteCategory.hom_ext; intro t;
          simp only [nonStrictTriangleMap, NatTrans.comp_app,
            eqToHom_refl, Category.id_comp, ↓reduceDIte])
    · -- (0, 0, 0)
      apply ULift.ext
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      exact (one_mul oneI).symm
    · -- (0, 0, 1)
      apply ULift.ext
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      exact (one_mul halfI).symm
    · -- (0, 0, 2)
      apply ULift.ext
      have hq : (eComp SSet.{u} (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
          (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
          (SimplicialThickening.mk (ULift.up (2 : Fin 3)))).app d (p, q) = q := by
        refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun _ _ _ ↦ by
          apply InducedCategory.Hom.ext; exact Subsingleton.elim _ _)
        apply SimplicialThickening.Path.ext
        change (p.obj r).I ∪ (q.obj r).I = (q.obj r).I
        have hp : (p.obj r).I = {ULift.up (0 : Fin 3)} := by
          ext x
          exact ⟨fun hx ↦ le_antisymm ((p.obj r).le_right x hx) ((p.obj r).left_le x hx),
            fun hx ↦ by rw [hx]; exact (p.obj r).left⟩
        rw [hp]
        exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (q.obj r).left)
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      change (cgContinuousMap ((nonStrictLongMap.{u}.app d
          ((eComp SSet.{u} (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
            (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
            (SimplicialThickening.mk (ULift.up (2 : Fin 3)))).app d (p, q))).down) t).down =
        oneI * (cgContinuousMap ((nonStrictLongMap.{u}.app d q).down) t).down
      rw [hq, one_mul]
    · -- (0, 1, 1)
      apply ULift.ext
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      exact (mul_one halfI).symm
    · -- (0, 1, 2)
      apply ULift.ext
      have hcomp : ∀ r : Fin (d.unop.len + 1),
          ULift.up (1 : Fin 3) ∈
            ((((eComp SSet.{u} (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
              (SimplicialThickening.mk (ULift.up (1 : Fin 3)))
              (SimplicialThickening.mk (ULift.up (2 : Fin 3)))).app d (p, q)).obj r).I) := by
        intro r
        exact Or.inl (p.obj r).right
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      change (cgContinuousMap ((nonStrictLongMap.{u}.app d
          ((eComp SSet.{u} (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
            (SimplicialThickening.mk (ULift.up (1 : Fin 3)))
            (SimplicialThickening.mk (ULift.up (2 : Fin 3)))).app d (p, q))).down) t).down =
        halfI * halfI
      rw [nonStrictLongMap_eval d _ hcomp t]
      apply Subtype.ext
      change (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ)
      norm_num
    · -- (0, 2, 2)
      apply ULift.ext
      have hp : (eComp SSet.{u} (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
          (SimplicialThickening.mk (ULift.up (2 : Fin 3)))
          (SimplicialThickening.mk (ULift.up (2 : Fin 3)))).app d (p, q) = p := by
        refine CategoryTheory.Functor.ext (fun r ↦ ?_) (fun _ _ _ ↦ by
          apply InducedCategory.Hom.ext; exact Subsingleton.elim _ _)
        apply SimplicialThickening.Path.ext
        change (p.obj r).I ∪ (q.obj r).I = (p.obj r).I
        have hq : (q.obj r).I = {ULift.up (2 : Fin 3)} := by
          ext x
          exact ⟨fun hx ↦ le_antisymm ((q.obj r).le_right x hx) ((q.obj r).left_le x hx),
            fun hx ↦ by rw [hx]; exact (q.obj r).left⟩
        rw [hq]
        exact Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (p.obj r).right)
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      change (cgContinuousMap ((nonStrictLongMap.{u}.app d
          ((eComp SSet.{u} (SimplicialThickening.mk (ULift.up (0 : Fin 3)))
            (SimplicialThickening.mk (ULift.up (2 : Fin 3)))
            (SimplicialThickening.mk (ULift.up (2 : Fin 3)))).app d (p, q))).down) t).down =
        (cgContinuousMap ((nonStrictLongMap.{u}.app d p).down) t).down * oneI
      rw [hp, mul_one]
    · -- (1, 1, 1)
      apply ULift.ext
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      exact (one_mul oneI).symm
    · -- (1, 1, 2)
      apply ULift.ext
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      exact (one_mul halfI).symm
    · -- (1, 2, 2)
      apply ULift.ext
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      exact (mul_one halfI).symm
    · -- (2, 2, 2)
      apply ULift.ext
      refine Eq.trans ?_ (uSingHom_comp_apply d _ _ t).symm
      exact (one_mul oneI).symm

/-- An explicit homotopy coherent diagram `N(Fin 3) ⟶ N(unitIntervalMonoid)` witnessing
the homotopy-commuting triangle `1/2 * 1/2 = 1/4 ≃ 1` with `1/4 ≠ 1`. -/
def nonStrictTriangle :
    nerve (ULift.{u} (Fin 3)) ⟶ topologicalNerve TopologicalCategory.unitIntervalMonoid.{u, u} :=
  (stdSimplex.isoNerve.{u} 2).inv ≫ SSet.yonedaEquiv.symm nonStrictTriangleSimplex.{u}

/-- The 2-simplex homotopy of `nonStrictTriangle` is genuinely non-constant: it assigns distinct
points (`1` versus `1/4`) to the direct path `{0, 2}` and the composite path `{0, 1, 2}`. -/
theorem nonStrictTriangle_homotopy_nonconst :
    let idChain : (nerve (ULift.{u} (Fin 3))) _⦋2⦌ :=
      SSet.yonedaEquiv (stdSimplex.isoNerve.{u} 2).hom
    let direct : SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up 2) :=
      thickeningEndpointPath (ULift.up (0 : Fin 3)) (ULift.up 2) (by decide)
    let viaMid : SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up 2) :=
      SimplicialThickening.Path.Icc (by decide)
    (((nonStrictTriangle.{u}).app (op ⦋2⦌) idChain).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 2))).app (op ⦋0⦌)
      (nerveEquiv.symm direct) ≠
    (((nonStrictTriangle.{u}).app (op ⦋2⦌) idChain).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 2))).app (op ⦋0⦌)
      (nerveEquiv.symm viaMid) := by
  intro idChain direct viaMid h
  have hid : (nonStrictTriangle.{u}).app (op ⦋2⦌) idChain = nonStrictTriangleSimplex.{u} := by
    have hinv : (stdSimplex.isoNerve.{u} 2).inv.app (op ⦋2⦌) idChain =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
      change ((stdSimplex.isoNerve.{u} 2).hom ≫ (stdSimplex.isoNerve.{u} 2).inv).app (op ⦋2⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = _
      rw [(stdSimplex.isoNerve.{u} 2).hom_inv_id]
      rfl
    change (SSet.yonedaEquiv.symm nonStrictTriangleSimplex.{u}).app (op ⦋2⦌)
      ((stdSimplex.isoNerve.{u} 2).inv.app (op ⦋2⦌) idChain) = _
    rw [hinv]
    exact SSet.yonedaEquiv.apply_symm_apply nonStrictTriangleSimplex.{u}
  rw [hid] at h
  have heval := congrArg (fun σ : (cgSingular.{u}.obj
      (uPoint.{u} ⟶[CompactlyGeneratedWeakHausdorff.{u}] uPoint.{u})).obj (op ⦋0⦌) ↦
    ((cgContinuousMap σ.down (ULift.up (Convexity.StdSimplex.single (0 : Fin 1)))).down : ℝ)) h
  have h0 : ((cgContinuousMap
      ((nonStrictLongMap.{u}.app (op ⦋0⦌) (nerveEquiv.symm direct)).down)
      (ULift.up (Convexity.StdSimplex.single (0 : Fin 1)))).down : ℝ) = 1 :=
    congrArg Subtype.val nonStrictLongMap_direct_vertex.{u}
  have h1 : ((cgContinuousMap
      ((nonStrictLongMap.{u}.app (op ⦋0⦌) (nerveEquiv.symm viaMid)).down)
      (ULift.up (Convexity.StdSimplex.single (0 : Fin 1)))).down : ℝ) = 1 / 4 := by
    have hmem : ∀ k : Fin 1, ULift.up (1 : Fin 3) ∈ ((nerveEquiv.symm viaMid).obj k).I := fun k ↦ by
      fin_cases k
      show ULift.up (1 : Fin 3) ∈ viaMid.I
      rw [show viaMid = SimplicialThickening.Path.Icc (by decide) from rfl,
        SimplicialThickening.Path.Icc_I]
      exact ⟨by decide, by decide⟩
    exact congrArg Subtype.val
      (nonStrictLongMap_eval (op ⦋0⦌) (nerveEquiv.symm viaMid) hmem
        (ULift.up (Convexity.StdSimplex.single (0 : Fin 1))))
  change ((cgContinuousMap ((nonStrictLongMap.{u}.app (op ⦋0⦌) (nerveEquiv.symm direct)).down) _).down : ℝ) =
    ((cgContinuousMap ((nonStrictLongMap.{u}.app (op ⦋0⦌) (nerveEquiv.symm viaMid)).down) _).down : ℝ) at heval
  rw [h0, h1] at heval
  norm_num at heval

/-- The homotopy coherent triangle `nonStrictTriangle` is not equal to `coherentDiagramOfFunctor F`
for any strict functor `F : ULift (Fin 3) ⥤ ForgetEnrichment CG unitIntervalMonoid`. -/
theorem nonStrictTriangle_ne_coherentDiagramOfFunctor
    (F : ULift.{u} (Fin 3) ⥤
      ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u}
        TopologicalCategory.unitIntervalMonoid.{u, u}) :
    coherentDiagramOfFunctor F ≠ nonStrictTriangle.{u} := by
  intro hEq
  let e01 : (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)) ⟶ ULift.up 1 := homOfLE (by decide)
  let e12 : (ULift.up (1 : Fin 3) : ULift.{u} (Fin 3)) ⟶ ULift.up 2 := homOfLE (by decide)
  let e02 : (ULift.up (0 : Fin 3) : ULift.{u} (Fin 3)) ⟶ ULift.up 2 := homOfLE (by decide)
  have hcomp : F.map e02 = F.map e01 ≫ F.map e12 := by
    rw [← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  let idChain : (nerve (ULift.{u} (Fin 3))) _⦋2⦌ :=
    SSet.yonedaEquiv (stdSimplex.isoNerve.{u} 2).hom
  have hid : (nonStrictTriangle.{u}).app (op ⦋2⦌) idChain = nonStrictTriangleSimplex.{u} := by
    have hinv : (stdSimplex.isoNerve.{u} 2).inv.app (op ⦋2⦌) idChain =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
      change ((stdSimplex.isoNerve.{u} 2).hom ≫ (stdSimplex.isoNerve.{u} 2).inv).app (op ⦋2⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = _
      rw [(stdSimplex.isoNerve.{u} 2).hom_inv_id]
      rfl
    change (SSet.yonedaEquiv.symm nonStrictTriangleSimplex.{u}).app (op ⦋2⦌)
      ((stdSimplex.isoNerve.{u} 2).inv.app (op ⦋2⦌) idChain) = _
    rw [hinv]
    exact SSet.yonedaEquiv.apply_symm_apply nonStrictTriangleSimplex.{u}
  have h2 : (coherentDiagramOfFunctor F).app (op ⦋2⦌) idChain = nonStrictTriangleSimplex.{u} := by
    rw [hEq, hid]
  have evalAt (a b : Fin 3) (hab : a ≤ b) :
      let pa : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨ULift.up a⟩
      let pb : SimplicialThickening (ULift.{u} (Fin 3)) := ⟨ULift.up b⟩
      let path : SimplicialThickening.Path (ULift.up a) (ULift.up b) :=
        thickeningEndpointPath (ULift.up a) (ULift.up b) hab
      (TopologicalCategory.underlyingPoint
        (F.map (homOfLE (show ULift.up a ≤ ULift.up b from hab)))).down =
        (cgContinuousMap (((nonStrictTriangleSimplex.{u}.map pa pb).app (op ⦋0⦌)
          (nerveEquiv.symm path)).down) (ULift.up (Convexity.StdSimplex.single 0))).down := by
    intro pa pb path
    have hm := congrArg (fun S : (topologicalNerve UMonoid.{u}) _⦋2⦌ ↦
      (cgContinuousMap (((S.map pa pb).app (op ⦋0⦌) (nerveEquiv.symm path)).down)
        (ULift.up (Convexity.StdSimplex.single 0))).down) h2
    have hlhs : (cgContinuousMap
        ((((coherentDiagramOfFunctor F).app (op ⦋2⦌) idChain).map pa pb).app (op ⦋0⦌)
          (nerveEquiv.symm path)).down
        (ULift.up (Convexity.StdSimplex.single 0))).down =
      (TopologicalCategory.underlyingPoint
        (F.map (homOfLE (show ULift.up a ≤ ULift.up b from hab)))).down := by
      have hconst := coherentDiagramOfFunctor_map_eq_const F idChain pa pb hab
      rw [hconst]
      have hcid : idChain.map (homOfLE hab) = homOfLE (show ULift.up a ≤ ULift.up b from hab) :=
        Subsingleton.elim _ _
      rw [hcid]
      rfl
    exact hlhs.symm.trans hm
  have hv01 : (TopologicalCategory.underlyingPoint (F.map e01)).down = halfI := by
    have h := evalAt 0 1 (by decide)
    exact h.trans rfl
  have hv12 : (TopologicalCategory.underlyingPoint (F.map e12)).down = halfI := by
    have h := evalAt 1 2 (by decide)
    exact h.trans rfl
  have hv02 : (TopologicalCategory.underlyingPoint (F.map e02)).down = oneI := by
    have h0 := evalAt 0 2 (by decide)
    have h1 := nonStrictLongMap_direct_vertex.{u}
    simpa [e02, nonStrictTriangleSimplex, nonStrictTriangleMap] using h0.trans h1
  have hmul : (TopologicalCategory.underlyingPoint (F.map e02)).down =
      (TopologicalCategory.underlyingPoint (F.map e01)).down *
        (TopologicalCategory.underlyingPoint (F.map e12)).down := by
    rw [hcomp]
    rfl
  rw [hv02, hv01, hv12] at hmul
  have hreal := congrArg Subtype.val hmul
  change (1 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) at hreal
  norm_num at hreal

/-- **HTT Remark 1.2.6.1 (failure of strict equality)**: there exists a homotopy coherent
diagram `N(I) ⟶ N(C)` (on `I = ULift (Fin 3)` into `unitIntervalMonoid`) which is not equal
to `coherentDiagramOfFunctor F` for any strict functor `F`. -/
theorem exists_nonStrict_coherentDiagram :
    ∃ (I : Type u) (_ : SmallCategory I) (C : TopologicalCategory.{u, u})
      (p : nerve I ⟶ topologicalNerve C),
      ∀ F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C,
        coherentDiagramOfFunctor F ≠ p :=
  ⟨ULift.{u} (Fin 3), inferInstance, TopologicalCategory.unitIntervalMonoid.{u, u},
    nonStrictTriangle.{u}, nonStrictTriangle_ne_coherentDiagramOfFunctor⟩

end NonStrictTriangle

/-! ### 4. Failure of the converse even up to equivalence & failure of strict lifting -/

section NotEquivalentToStrict

/-- The additive submonoid `{0} ∪ [1, ∞)` of `ℝ`, lifted to universe `u`. -/
abbrev RayMonoid := ULift.{u} { x : ℝ // x = 0 ∨ 1 ≤ x }

/-- Universe-`u` small walking idempotent category (one object, two endomorphisms `1` and `e`
with `e ∘ e = e`). -/
@[expose] def WalkingIdem : Type u := PUnit.{u + 1}

instance : Subsingleton WalkingIdem.{u} :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

instance : SmallCategory WalkingIdem.{u} where
  Hom _ _ := ULift.{u} WalkingIdempotentEnd
  id _ := (1 : ULift.{u} WalkingIdempotentEnd)
  comp f g := g * f
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm

/-- The discrete topological category on the small walking idempotent `WalkingIdem`. -/
abbrev walkingIdemTarget : TopologicalCategory.{u, u} :=
  TopologicalCategory.discreteTopologicalCategory WalkingIdem.{u}

private abbrev RawRay := { x : ℝ // x = 0 ∨ 1 ≤ x }
private abbrev IdemEnd := ULift.{u} WalkingIdempotentEnd

private def zeroRay : RawRay := ⟨0, Or.inl rfl⟩
private def oneRay : RawRay := ⟨1, Or.inr le_rfl⟩

private theorem nonnegRay (x : RawRay) : 0 ≤ (x : ℝ) :=
  x.property.elim (fun h ↦ h.symm.le) (fun h ↦ zero_le_one.trans h)

private def addRay (x y : RawRay) : RawRay :=
  ⟨(x : ℝ) + y, x.property.elim
    (fun h ↦ by simpa only [h, zero_add] using y.property)
    (fun h ↦ Or.inr (by linarith [nonnegRay y]))⟩

private theorem zeroRay_clopen : IsClopen (Set.ofPred fun x : RawRay ↦ (x : ℝ) = 0) := by
  refine ⟨isClosed_eq continuous_subtype_val continuous_const, ?_⟩
  have h : (Set.ofPred fun x : RawRay ↦ (x : ℝ) = 0) = Subtype.val ⁻¹' Set.Iio (1 : ℝ) := by
    ext x
    change (x : ℝ) = 0 ↔ (x : ℝ) < 1
    exact ⟨fun hx ↦ by rw [hx]; norm_num, fun hx ↦ x.property.resolve_right hx.not_ge⟩
  rw [h]
  exact isOpen_Iio.preimage continuous_subtype_val

private def rayHomSpace : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of RayMonoid.{u}, isWeakHausdorff_of_t2 RayMonoid.{u}⟩

private theorem continuous_rayAdd :
    Continuous (fun p : RayMonoid.{u} × RayMonoid.{u} ↦ ULift.up.{u} (addRay p.1.down p.2.down)) :=
  continuous_uliftUp.comp <|
    (((continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst)).add
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))).subtype_mk _)

/-- The one-object topological category whose hom space is the CGWH additive monoid
`{0} ∪ [1, ∞)` (lifted to universe `u`). -/
def rayCategory : TopologicalCategory.{u, u} where
  Obj := PUnit.{u + 1}
  enrichment :=
    { Hom := fun _ _ ↦ rayHomSpace.{u}
      id := fun _ ↦ cgHom (ContinuousMap.const _ (ULift.up zeroRay))
      comp := fun _ _ _ ↦ cgHom ⟨fun p ↦ ULift.up (addRay p.1.down p.2.down),
        by exact continuous_le_dom (compactGeneration_refines _) continuous_rayAdd.{u}⟩
      id_comp := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        apply ULift.ext
        apply Subtype.ext
        exact zero_add (a.down : ℝ)
      comp_id := by
        intro _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        apply ULift.ext
        apply Subtype.ext
        exact add_zero (a.down : ℝ)
      assoc := by
        intro _ _ _ _
        apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro a
        apply ULift.ext
        apply Subtype.ext
        exact add_assoc (a.1.down : ℝ) a.2.1.down a.2.2.down }

private def projectRayVal (x : RawRay) : IdemEnd.{u} :=
  if (x : ℝ) = 0 then ⟨.identity⟩ else ⟨.idempotent⟩

private def projectRay : C(RayMonoid.{u}, TopCat.discrete.obj IdemEnd.{u}) where
  toFun x := projectRayVal x.down
  continuous_toFun := by
    have hclopen : IsClopen (Set.ofPred fun x : RayMonoid.{u} ↦ (x.down : ℝ) = 0) :=
      zeroRay_clopen.preimage continuous_uliftDown
    exact continuous_const.if
      (fun x hx ↦ by rw [hclopen.frontier_eq] at hx; exact hx.elim) continuous_const

private theorem projectRayVal_add (x y : RawRay) :
    projectRayVal.{u} (addRay x y) = projectRayVal.{u} y * projectRayVal.{u} x := by
  have h : ((addRay x y : RawRay) : ℝ) = 0 ↔ (x : ℝ) = 0 ∧ (y : ℝ) = 0 := by
    change (x : ℝ) + y = 0 ↔ _
    constructor
    · intro h
      exact ⟨by linarith [nonnegRay x, nonnegRay y], by linarith [nonnegRay x, nonnegRay y]⟩
    · rintro ⟨hx, hy⟩
      simp [hx, hy]
  unfold projectRayVal
  rw [if_congr h rfl rfl]
  by_cases hx : (x : ℝ) = 0 <;> by_cases hy : (y : ℝ) = 0 <;> simp [hx, hy] <;> rfl

/-- The enriched functor collapsing `[1, ∞)` to the absorbing idempotent of
`walkingIdemTarget`. -/
def collapseRay : rayCategory.{u} ⟶ walkingIdemTarget.{u} where
  obj _ := (PUnit.unit : WalkingIdem.{u})
  map _ _ := cgHom (Y := TopologicalCategory.discreteSpace _) projectRay.{u}
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    change projectRayVal.{u} zeroRay = (1 : IdemEnd.{u})
    norm_num [projectRayVal, zeroRay]
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro p
    change projectRayVal.{u} (addRay p.1.down p.2.down) =
      projectRayVal.{u} p.2.down * projectRayVal.{u} p.1.down
    exact projectRayVal_add p.1.down p.2.down

private def chooseRayPoint : C(TopCat.discrete.obj IdemEnd.{u}, RayMonoid.{u}) where
  toFun e := match e.down with
    | .identity => ULift.up zeroRay
    | .idempotent => ULift.up oneRay
  continuous_toFun := continuous_of_discreteTopology

private def rayHomotopyVal (t : unitInterval) (x : RawRay) : ℝ :=
  if (x : ℝ) = 0 then 0 else 1 + (t : ℝ) * ((x : ℝ) - 1)

private def rayHomotopy :
    (chooseRayPoint.{u}.comp projectRay.{u}).Homotopy (ContinuousMap.id RayMonoid.{u}) where
  toFun p := ULift.up ⟨rayHomotopyVal p.1 p.2.down, by
    unfold rayHomotopyVal
    split_ifs with h
    · exact Or.inl rfl
    · have hx := p.2.down.property.resolve_left h
      exact Or.inr (by linarith [mul_nonneg p.1.property.1 (sub_nonneg.mpr hx)])⟩
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    apply continuous_const.if
    · intro p hp
      have hcl : IsClopen
          (Set.ofPred fun q : unitInterval × RayMonoid.{u} ↦ (q.2.down : ℝ) = 0) :=
        zeroRay_clopen.preimage (continuous_uliftDown.comp continuous_snd)
      rw [hcl.frontier_eq] at hp
      exact hp.elim
    · exact continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)).sub
            continuous_const))
  map_zero_left x := by
    apply ULift.ext
    apply Subtype.ext
    change rayHomotopyVal 0 x.down =
      ((match (projectRayVal.{u} x.down).down with
        | .identity => ULift.up zeroRay
        | .idempotent => ULift.up oneRay : RayMonoid.{u}).down : ℝ)
    by_cases h : (x.down : ℝ) = 0 <;> simp [rayHomotopyVal, projectRayVal, zeroRay, oneRay, h]
  map_one_left x := by
    apply ULift.ext
    apply Subtype.ext
    by_cases h : (x.down : ℝ) = 0 <;> simp [rayHomotopyVal, h]

/-- `collapseRay` is a genuine equivalence of topological categories. -/
theorem collapseRay_isGeometricEquivalence :
    TopologicalCategory.IsGeometricEquivalence collapseRay.{u} := by
  apply (TopologicalCategory.isGeometricEquivalence_iff_weakHomotopyEquivalence
    collapseRay.{u}).2
  constructor
  · intro _ _
    apply isWeakHomotopyEquivalence_of_homotopyInverse projectRay.{u} chooseRayPoint.{u}
      rayHomotopy.{u}
    have h : projectRay.{u}.comp chooseRayPoint.{u} =
        ContinuousMap.id (TopCat.discrete.obj IdemEnd.{u}) := by
      ext ⟨e⟩
      cases e
      · change projectRayVal.{u} zeroRay = _
        norm_num [projectRayVal, zeroRay]
        rfl
      · change projectRayVal.{u} oneRay = _
        norm_num [projectRayVal, oneRay]
        rfl
    rw [h]
    exact ContinuousMap.Homotopy.refl _
  · intro d
    change WalkingIdem.{u} at d
    exact ⟨PUnit.unit, ⟨eqToIso (congrArg TopologicalCategory.toHo (Subsingleton.elim _ d))⟩⟩

/-- The canonical strict identity functor from `WalkingIdem` into the underlying
ordinary category of `walkingIdemTarget`. -/
@[expose] def walkingIdemIdFunctor :
    WalkingIdem.{u} ⥤
      ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} walkingIdemTarget.{u} where
  obj x := ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} (C := walkingIdemTarget.{u}) x
  map {x y} f := ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
    (C := walkingIdemTarget.{u}) (X := x) (Y := y) (cgHom (ContinuousMap.const _ f))
  map_id _ := rfl
  map_comp {x y z} f g := by
    have hhom : ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u}
        (C := walkingIdemTarget.{u})
        (ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
          (C := walkingIdemTarget.{u}) (X := x) (Y := z)
          (cgHom (ContinuousMap.const _ (f ≫ g)))) =
      ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u}
        (C := walkingIdemTarget.{u})
        (ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
          (C := walkingIdemTarget.{u}) (X := x) (Y := y)
          (cgHom (ContinuousMap.const _ f)) ≫
        ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
          (C := walkingIdemTarget.{u}) (X := y) (Y := z)
          (cgHom (ContinuousMap.const _ g))) := by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro p
      cases p
      change f ≫ g = TopologicalCategory.composePoints (C := walkingIdemTarget.{u}) f g
      exact (TopologicalCategory.discrete_composePoints WalkingIdem.{u} f g).symm
    exact congrArg (ForgetEnrichment.homOf CompactlyGeneratedWeakHausdorff.{u}
      (C := walkingIdemTarget.{u})) hhom

private theorem strictDiagramEnrichment_walkingIdemId :
    TopologicalCategory.strictDiagramEnrichment walkingIdemIdFunctor.{u} =
      𝟙 walkingIdemTarget.{u} := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  change (TopologicalCategory.strictDiagramEnrichment walkingIdemIdFunctor.{u}).map x y ≫ 𝟙 _ =
    (EnrichedFunctor.id CompactlyGeneratedWeakHausdorff.{u} walkingIdemTarget.{u}).map x y
  rw [Category.comp_id]
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro _
  rfl

private abbrev PointCat := Discrete PUnit.{u + 1}
private abbrev pointTopCat : TopologicalCategory.{u, u} :=
  TopologicalCategory.discreteTopologicalCategory PointCat.{u}
private def pointObj : PointCat.{u} := ⟨PUnit.unit⟩

private def forgetIdemToPoint : walkingIdemTarget.{u} ⟶ pointTopCat.{u} where
  obj _ := pointObj.{u}
  map _ _ := cgHom (ContinuousMap.const _ (𝟙 pointObj.{u}))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact (Category.id_comp (𝟙 pointObj.{u})).symm

private def insertPointToIdem : pointTopCat.{u} ⟶ walkingIdemTarget.{u} where
  obj _ := (PUnit.unit : WalkingIdem.{u})
  map _ _ := cgHom (ContinuousMap.const _ (1 : IdemEnd.{u}))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    exact (one_mul (1 : IdemEnd.{u})).symm

/-- Read off the underlying real number of a point in a hom space of `rayCategory`. -/
def rayHomVal {x y : rayCategory.{u}} (m : TopologicalCategory.homSpace x y) : ℝ :=
  (show RayMonoid.{u} from m).down.val

/-- Every strict functor from `WalkingIdem` into `rayCategory` sends every
endomorphism to `0` (the only additive idempotent of `{0} ∪ [1, ∞)`). -/
theorem strictFunctor_ray_trivial
    (F : WalkingIdem.{u} ⥤
      ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} rayCategory.{u})
    {x y : WalkingIdem.{u}} (f : x ⟶ y) :
    rayHomVal (TopologicalCategory.underlyingPoint (F.map f)) = 0 := by
  have hx : x = (PUnit.unit : WalkingIdem.{u}) := Subsingleton.elim _ _
  have hy : y = (PUnit.unit : WalkingIdem.{u}) := Subsingleton.elim _ _
  subst hx hy
  have hidem : f ≫ f = f := by
    obtain ⟨e⟩ := f
    cases e <;> rfl
  have hcomp := congrArg (fun m ↦ rayHomVal (TopologicalCategory.underlyingPoint m))
    (F.map_comp f f)
  change rayHomVal (TopologicalCategory.underlyingPoint (F.map (f ≫ f))) =
    rayHomVal (TopologicalCategory.underlyingPoint (F.map f)) +
      rayHomVal (TopologicalCategory.underlyingPoint (F.map f)) at hcomp
  rw [hidem] at hcomp
  linarith

private theorem strictEnriched_ray_projects_to_point
    (G : walkingIdemTarget.{u} ⟶ rayCategory.{u}) :
    G ≫ collapseRay.{u} = forgetIdemToPoint.{u} ≫ insertPointToIdem.{u} := by
  refine EnrichedFunctor.ext CompactlyGeneratedWeakHausdorff.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  change (G.map x y ≫ collapseRay.{u}.map (G.obj x) (G.obj y)) ≫ 𝟙 _ =
    forgetIdemToPoint.{u}.map x y ≫ insertPointToIdem.{u}.map pointObj.{u} pointObj.{u}
  change WalkingIdem.{u} at x y
  have hx : x = (PUnit.unit : WalkingIdem.{u}) := Subsingleton.elim _ _
  have hy : y = (PUnit.unit : WalkingIdem.{u}) := Subsingleton.elim _ _
  subst hx hy
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro f
  change IdemEnd.{u} at f
  let star : walkingIdemTarget.{u} := (PUnit.unit : WalkingIdem.{u})
  let mapG : IdemEnd.{u} → RayMonoid.{u} := cgContinuousMap (G.map star star)
  have hm (e : IdemEnd.{u}) (he : e * e = e) :
      ((mapG e).down : ℝ) = 0 := by
    have heval := congrArg (fun k ↦ ((cgContinuousMap k (e, e) : RayMonoid.{u}).down : ℝ))
      (G.map_comp star star star)
    change ((mapG (e * e)).down : ℝ) =
      ((mapG e).down : ℝ) + ((mapG e).down : ℝ) at heval
    rw [he] at heval
    linarith
  have hidem : f * f = f := by
    obtain ⟨e⟩ := f
    cases e <;> rfl
  change projectRayVal.{u} (mapG f).down = 1
  simp [projectRayVal, hm f hidem]
  rfl

private theorem factoring_through_point_not_homotopic_id
    (f : nerve WalkingIdem.{u} ⟶ nerve PointCat.{u})
    (g : nerve PointCat.{u} ⟶ nerve WalkingIdem.{u}) :
    ¬ AreHomotopic (f ≫ g) (𝟙 _) := by
  intro h
  have hh := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h
  have he : SSet.categoricalEquivalences (f ≫ g) :=
    (SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨𝟙 _, by simpa only [Category.comp_id] using hh,
        by simpa only [Category.id_comp] using hh⟩
  let : (SSet.mapHomotopyCategory (f ≫ g)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  let ed := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of WalkingIdem.{u}))
  let ep := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of PointCat.{u}))
  let x := ed.inverse.obj (PUnit.unit : WalkingIdem.{u})
  let a : x ⟶ x := ed.inverse.map (1 : IdemEnd.{u})
  let b : x ⟶ x :=
    ed.inverse.map (ULift.up WalkingIdempotentEnd.idempotent : IdemEnd.{u})
  have hab : (SSet.mapHomotopyCategory f).map a = (SSet.mapHomotopyCategory f).map b := by
    apply ep.functor.map_injective
    let y : PointCat.{u} := ep.functor.obj ((SSet.mapHomotopyCategory f).obj x)
    let : Subsingleton (y ⟶ y) := inferInstance
    exact @Subsingleton.elim (y ⟶ y) _ _ _
  have hh' : (SSet.mapHomotopyCategory (f ≫ g)).map a =
      (SSet.mapHomotopyCategory (f ≫ g)).map b := by
    have heq := congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)
    change SSet.mapHomotopyCategory (f ≫ g) =
      SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory g at heq
    rw [heq]
    exact congrArg ((SSet.mapHomotopyCategory g).map) hab
  have e := ed.inverse.map_injective ((SSet.mapHomotopyCategory (f ≫ g)).map_injective hh')
  exact (by decide : WalkingIdempotentEnd.identity ≠ .idempotent) (congrArg ULift.down e)

/-- No strict functor `F : WalkingIdem ⥤ ForgetEnrichment CG rayCategory` can lift
the identity diagram of `WalkingIdem` along `collapseRay`, even up to equivalence
in the functor quasicategory. -/
theorem strictFunctor_collapseRay_not_homotopic_id
    (F : WalkingIdem.{u} ⥤
      ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} rayCategory.{u}) :
    ¬ AreHomotopic
      (coherentDiagramOfFunctor F ≫ topologicalNerveFunctor.map collapseRay.{u})
      (coherentDiagramOfFunctor walkingIdemIdFunctor.{u}) := by
  intro h
  rw [coherentDiagramOfFunctor_eq_coherentDiagramOfStrict,
    coherentDiagramOfFunctor_eq_coherentDiagramOfStrict] at h
  unfold TopologicalCategory.coherentDiagramOfStrict at h
  rw [strictDiagramEnrichment_walkingIdemId,
    ← TopologicalCategory.coherentDiagramOfEnriched_comp,
    strictEnriched_ray_projects_to_point,
    TopologicalCategory.coherentDiagramOfEnriched_comp,
    TopologicalCategory.coherentDiagramOfEnriched_id] at h
  have hh := h.comp_right (discreteTopologicalNerveIso WalkingIdem.{u}).inv
  let j := discreteTopologicalNerveIso PointCat.{u}
  let f := TopologicalCategory.coherentDiagramOfEnriched forgetIdemToPoint.{u} ≫ j.inv
  let g := j.hom ≫ topologicalNerveMap insertPointToIdem.{u} ≫
    (discreteTopologicalNerveIso WalkingIdem.{u}).inv
  have hf : f ≫ g =
      (TopologicalCategory.coherentDiagramOfEnriched forgetIdemToPoint.{u} ≫
        topologicalNerveMap insertPointToIdem.{u}) ≫
      (discreteTopologicalNerveIso WalkingIdem.{u}).inv := by
    dsimp only [f, g]
    simp only [Category.assoc, j.inv_hom_id_assoc]
  apply factoring_through_point_not_homotopic_id f g
  rw [hf]
  exact (discreteTopologicalNerveIso WalkingIdem.{u}).hom_inv_id ▸ hh

/-- **HTT Remark 1.2.6.1 (failure of strict lifting vs. existence of coherent lifting)**:
there exist an ordinary category `I`, a topological equivalence `Φ : C' ⟶ C`, and a strict
functor `F : I ⥤ ForgetEnrichment CG C` which lifts up to equivalence to a homotopy coherent
diagram `q : nerve I ⟶ topologicalNerve C'`, yet cannot be lifted to any strict functor into
`C'`, even up to equivalence. -/
theorem exists_equivalence_strictDiagram_no_strictLift :
    ∃ (I : Type u) (_ : SmallCategory I) (C' C : TopologicalCategory.{u, u})
      (Φ : C' ⟶ C) (F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C),
      TopologicalCategory.IsGeometricEquivalence Φ ∧
      (∃ q : nerve I ⟶ topologicalNerve C',
        AreHomotopic (q ≫ topologicalNerveFunctor.map Φ) (coherentDiagramOfFunctor F)) ∧
      (∀ G : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C',
        ¬ AreHomotopic
          (coherentDiagramOfFunctor G ≫ topologicalNerveFunctor.map Φ)
          (coherentDiagramOfFunctor F)) := by
  refine ⟨WalkingIdem.{u}, inferInstance, rayCategory.{u}, walkingIdemTarget.{u},
    collapseRay.{u}, walkingIdemIdFunctor.{u}, collapseRay_isGeometricEquivalence.{u},
    exists_coherentDiagramLift_of_strict_mixed collapseRay.{u}
      collapseRay_isGeometricEquivalence.{u} walkingIdemIdFunctor.{u},
    strictFunctor_collapseRay_not_homotopic_id.{u}⟩

/-- **HTT Remark 1.2.6.1 (failure of the converse, even up to equivalence)**:
there exist an ordinary category `I`, a topological category `C`, and a homotopy coherent
diagram `q : nerve I ⟶ topologicalNerve C` which is not equivalent (`¬ AreHomotopic`) to
`coherentDiagramOfFunctor F` for any strict functor `F : I ⥤ ForgetEnrichment CG C`. -/
theorem exists_coherentDiagram_not_equivalent_to_strict :
    ∃ (I : Type u) (_ : SmallCategory I) (C : TopologicalCategory.{u, u})
      (q : nerve I ⟶ topologicalNerve C),
      ∀ F : I ⥤ ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C,
        ¬ AreHomotopic (coherentDiagramOfFunctor F) q := by
  obtain ⟨q, hq⟩ := exists_coherentDiagramLift_of_strict_mixed collapseRay.{u}
    collapseRay_isGeometricEquivalence.{u} walkingIdemIdFunctor.{u}
  refine ⟨WalkingIdem.{u}, inferInstance, rayCategory.{u}, q, fun F hF ↦ ?_⟩
  exact strictFunctor_collapseRay_not_homotopic_id F
    ((hF.comp_right (topologicalNerveFunctor.map collapseRay.{u})).trans hq)

end NotEquivalentToStrict

end

end CoherentDiagramComparison
end HigherToposTheory
