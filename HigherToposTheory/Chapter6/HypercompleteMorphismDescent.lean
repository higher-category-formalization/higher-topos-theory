module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.HypercompleteMorphisms
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.SliceTautologicalArrow

import HigherToposTheory.Chapter5.PrecompositionTransport
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.CechDecalage
import HigherToposTheory.Chapter6.CechDegeneracyConnectivity
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.CechAugmentationLocality
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Hypercomplete morphisms descend along effective epimorphisms

[HTT Remark 6.5.2.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=691) (April 9, 2017,
printed p. 673): whether a morphism `f : x ⟶ y` is hypercomplete can be checked after base change
along an effective epimorphism `y₀ ⟶ y`, or along a family `yᵢ ⟶ y` for which the induced morphism
from the coproduct of the `yᵢ` to `y` is an effective epimorphism.

## Main results

* `ConnectivityAmbient.isHypercompleteMorphism_iff_of_isPullbackSquare`: one effective epimorphism.
* `ConnectivityAmbient.isHypercompleteMorphism_iff_of_coproduct`: a family whose coproduct exists
  and is universal. In an `∞`-topos every small family is allowed, see
  `IsInfinityTopos.isHypercompleteMorphism_iff_of_coproduct`.
* `isHypercompleteMorphism_map_sliceProjection_iff`: a morphism of a slice is hypercomplete if and
  only if its image in the ambient `∞`-category is.

## Outline of the proof

Let `v` be the object `f` of the slice over `y`. We call `v` local along `e : u ⟶ y` if `Map(-, v)`
inverts the `∞`-connective morphisms of the slice over `y` whose target maps to `y` through `e`. So
`f` is hypercomplete when `v` is local along the identity of `y`.

1. If the base change of `f` along `e` is hypercomplete, then `v` is local along `e`.
2. `v` is local along the morphism from a universal colimit to `y` when it is local along its
   restriction to each term. For, an `∞`-connective morphism over the colimit is the colimit of its
   base changes, which are `∞`-connective, and `Map(-, v)` takes this colimit to a limit.
3. For a family, the second step applies first to the coproduct of the `yᵢ`, and then to the Čech
   nerve of the effective epimorphism from the coproduct to `y`.

The printed proof writes the mapping space `Map(a, v)` of the slice over `y` as the totalization of
the mapping spaces between the base changes of `a` and `v` to the Čech nerve. We do not use
totalizations, a factorization of `f`, or the disjointness of coproducts.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
  (compStruct_of_homMk_comp_eq evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

/-! ### Right fibrations -/

/-- Let `F` be a right fibration which preserves and detects `∞`-connective morphisms. Then `F`
preserves and detects hypercomplete morphisms. -/
theorem IsRightFibration.isHypercompleteMorphism_map_iff {D : SSet.{u}} [D.Quasicategory]
    {F : C ⟶ D} (hF : IsRightFibration F)
    (h : ∀ {a b : C _⦋0⦌} (g : Edge a b), IsNConnective ⊤ g ↔ IsNConnective ⊤ (g.map F))
    {x y : C _⦋0⦌} (f : Edge x y) :
    IsHypercompleteMorphism (f.map F) ↔ IsHypercompleteMorphism f := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let T := pointSliceMap F y
  have hT : trivialKanFibrations T := hF.trivialKanFibrations_pointSliceMap y
  have hproj : T ≫ simplicialOvercategoryProjection _ = simplicialOvercategoryProjection _ ≫ F :=
    pointSliceMap_projection F y
  have key (l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y : Δ[0] ⟶ C)) :
      ((l ≫ T) ≫ simplicialOvercategoryProjection _ ∈ connectiveEdges D ⊤ →
        IsIso (nativePrecomposition (overcategoryVertex (f.map F)) (l ≫ T))) ↔
      (l ≫ simplicialOvercategoryProjection _ ∈ connectiveEdges C ⊤ →
        IsIso (nativePrecomposition (overcategoryVertex f) l)) := by
    rw [← isIso_nativePrecomposition_comp_iff_of_trivialKanFibrations hT,
      pointSliceMap_overcategoryVertex, Category.assoc, hproj, ← Category.assoc]
    refine imp_congr_left ?_
    refine Iff.trans ?_ (h _).symm
    exact isNConnective_iff_of_edge_eq (SSet.yonedaEquiv_comp _ _) ⊤
  rw [isHypercompleteMorphism_iff_forall_isIso, isHypercompleteMorphism_iff_forall_isIso]
  refine ⟨fun H l ↦ (key l).1 (H _), fun H l ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hT
  obtain ⟨l, rfl⟩ : ∃ l', l' ≫ T = l := ⟨l ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩
  exact (key l).2 (H l)

/-- A morphism of a slice is hypercomplete if and only if its image in `C` is. -/
theorem isHypercompleteMorphism_map_sliceProjection_iff
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    (z : (Δ[0] : SSet.{u}) ⟶ C) {a b : (simplicialOvercategory z) _⦋0⦌} (f : Edge a b) :
    IsHypercompleteMorphism (f.map (simplicialOvercategoryProjection z)) ↔
      IsHypercompleteMorphism f := by
  let := quasicategory_simplicialOvercategory z
  exact (isRightFibration_simplicialOvercategoryProjection z).isHypercompleteMorphism_map_iff
    (fun g ↦ isNConnective_iff_map_sliceProjection z hC g ⊤) f

namespace HypercompleteDescent

/-! ### Arrows as vertices of `Fun(Δ¹, C)` -/

omit [C.Quasicategory] in
private theorem arrowVertex_comp_arrowEndpoint (f : (Δ[1] : SSet.{u}) ⟶ C) (i : Fin 2) :
    SSet.yonedaEquiv.symm (arrowVertex f) ≫ arrowEndpoint C i =
      SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  rw [arrowVertex, Equiv.symm_apply_apply, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    ← SSet.const_comp]
  rfl

omit [C.Quasicategory] in
private theorem arrowVertex_comp_ihom_map {D : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) (F : C ⟶ D) :
    SSet.yonedaEquiv.symm (arrowVertex f) ≫ (ihom (Δ[1] : SSet.{u})).map F =
      SSet.yonedaEquiv.symm (arrowVertex (f ≫ F)) := by
  rw [arrowVertex, arrowVertex, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← curry_natural_right, Category.assoc]

omit [C.Quasicategory] in
private theorem edgeOfArrowVertex_map {D : SSet.{u}} (F : C ⟶ D)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    edgeOfArrowVertex (((ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) v) =
      edgeOfArrowVertex v ≫ F := by
  rw [edgeOfArrowVertex, edgeOfArrowVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right,
    Category.assoc]

omit [C.Quasicategory] in
private theorem edgeTarget_edgeOfArrowVertex (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    edgeTarget (edgeOfArrowVertex v) = (arrowEndpoint C 1).app (op ⦋0⦌) v := by
  have h := edgeMap_target (arrowVertexEdge v)
  have h' : SSet.yonedaEquiv.symm (arrowVertexEdge v).edge = edgeOfArrowVertex v :=
    Equiv.symm_apply_apply _ _
  rwa [h'] at h

/-- The source of a Cartesian edge of `Fun(Δ¹, C)` is `∞`-connective if its target is. -/
private theorem mem_connectiveEdges_of_isCartesianEdge (hC : ConnectivityAmbient C)
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w)
    (hF : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge))
    (h : edgeOfArrowVertex w ∈ connectiveEdges C ⊤) :
    edgeOfArrowVertex v ∈ connectiveEdges C ⊤ := by
  let G := SSet.yonedaEquiv.symm F.edge
  have hside (i : Fin 2) : SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ uncurry G := by
    rw [show (F.map (arrowEndpoint C i)).edge = (arrowEndpoint C i).app _ F.edge from rfl,
      ← SSet.yonedaEquiv_symm_comp]
    refine Eq.trans ?_ (LeanFormalizations.Quasicategories.curry_arrowEndpoint i (uncurry G))
    rw [curry_uncurry]
  have hv : SSet.yonedaEquiv.symm v = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ G := by
    rw [← stdSimplex.δ_one_eq_const, F.δ_one_yonedaEquiv_symm]
  have hw : SSet.yonedaEquiv.symm w = SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ G := by
    rw [← stdSimplex.δ_zero_eq_const, F.δ_zero_yonedaEquiv_symm]
  have hs : IsSquareWithSides (uncurry G) (arrowVertexEdge v) (F.map (arrowEndpoint C 0))
      (F.map (arrowEndpoint C 1)) (arrowVertexEdge w) :=
    ⟨by rw [arrowVertexEdge_edge_of_eq G _ hv, Equiv.symm_apply_apply], hside 0, hside 1,
      by rw [arrowVertexEdge_edge_of_eq G _ hw, Equiv.symm_apply_apply]⟩
  have hedge (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
      edgeOfArrowVertex v ∈ connectiveEdges C ⊤ ↔ IsNConnective ⊤ (arrowVertexEdge v) :=
    isNConnective_iff_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv (edgeOfArrowVertex v)))
      (f' := arrowVertexEdge v) rfl ⊤
  exact (hedge v).2 (hC.isNConnective_of_isPullbackSquare
    ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hF) hs ((hedge w).1 h))

/-! ### Factoring a pullback square through a second one -/

private theorem isHypercompleteMorphism_evaluatedEdge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w}
    (hφ : IsCartesianHom (arrowEndpoint C 1) φ) (h : IsHypercompleteMorphism (evaluatedEdge w)) :
    IsHypercompleteMorphism (evaluatedEdge v) := by
  obtain ⟨F, -, hF⟩ := hφ
  have hside (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
      SSet.yonedaEquiv.symm (evaluatedEdge v).edge = edgeOfArrowVertex v := by
    rw [evaluatedEdge_edge_eq]
    exact Equiv.symm_apply_apply _ _
  rw [IsHypercompleteMorphism, hside] at h ⊢
  have := mem_rightOrthogonal_of_isPullback (S := connectiveEdges C ⊤)
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hF)
    (by rwa [show edgeTarget _ = w from edgeMap_target F])
  rwa [show edgeSource _ = v from edgeMap_source F] at this

/-- A Cartesian morphism `ψ` over `q` and a Cartesian morphism `φ` over `ρ ≫ q` differ by a
Cartesian morphism over `ρ`. -/
private theorem exists_isCartesianHom {E S : SSet.{u}} [E.Quasicategory] [S.Quasicategory]
    {p : E ⟶ S} [InnerFibration p] {a b c : E _⦋0⦌}
    {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
    {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c} (hφ : IsCartesianHom p φ)
    (hψ : IsCartesianHom p ψ)
    (ρ : HomotopyCategory.mk (p.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk (p.app (op ⦋0⦌) b))
    (h : ρ ≫ (mapHomotopyCategory p).map ψ = (mapHomotopyCategory p).map φ) :
    ∃ χ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, IsCartesianHom p χ := by
  obtain ⟨g, rfl, hg⟩ := hψ
  obtain ⟨f, rfl, hf⟩ := hφ
  obtain ⟨r, rfl⟩ := exists_homMk_eq ρ
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
    (show homMk r ≫ homMk (g.map p) = homMk (f.map p) from h)
  have hmap {x y : E _⦋0⦌} (e : Edge x y) : SSet.yonedaEquiv.symm (e.map p).edge =
      SSet.yonedaEquiv.symm e.edge ≫ p := (SSet.yonedaEquiv_symm_comp _ _).symm
  obtain ⟨σ, h₀, h₁, -⟩ := hg.exists_triangle (SSet.yonedaEquiv.symm f.edge)
    (by rw [f.δ_zero_yonedaEquiv_symm, g.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex) (by rw [t.δ_zero_yonedaEquiv_symm, hmap])
    (by rw [t.δ_one_yonedaEquiv_symm, hmap])
  have hc : IsCartesianEdge p (stdSimplex.δ 2 ≫ σ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p σ (by rw [h₀]; exact hg)).2
      (by rw [h₁]; exact hf)
  let e : Edge a b := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
          (stdSimplex.δ_comp_δ_self (i := (1 : Fin 2))).symm, Category.assoc, h₁,
        f.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
          stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide), Category.assoc, h₀,
        g.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  exact ⟨homMk e, e, rfl, (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm ▸ hc⟩

/-- Let `k` be a base change of `f'` along `β'`, let `f₀` be a base change of `f` along `q₀`, and
let `(i, j)` be an equivalence from `f'` to `f`. If `β'` factors through `q₀`, then `k` is a base
change of `f₀`; so `k` is hypercomplete if `f₀` is. -/
private theorem isHypercompleteMorphism_of_factorization
    (hX : IsCartesianFibration (arrowEndpoint C 1)) {p b x' y' x y x₀ y₀ : C _⦋0⦌}
    {k : Edge p b} {m : Edge p x'} {β' : Edge b y'} {f' : Edge x' y'}
    {s₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (h₁ : IsSquareWithSides s₁ k m β' f') {i : Edge x' x} {j : Edge y' y} {f : Edge x y}
    (hij : homMk f' ≫ homMk j = homMk i ≫ homMk f) (hi : IsIso (homMk i)) (hj : IsIso (homMk j))
    {f₀ : Edge x₀ y₀} {q' : Edge x₀ x} {q₀ : Edge y₀ y}
    {s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₂ : IsPullbackSquare s₂)
    (h₂ : IsSquareWithSides s₂ f₀ q' q₀ f)
    (ρ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk y₀)
    (hρ : ρ ≫ homMk q₀ = homMk β' ≫ homMk j) (hf₀ : IsHypercompleteMorphism f₀) :
    IsHypercompleteMorphism k := by
  have := hX.innerFibration
  obtain ⟨s₃, h₃⟩ := exists_square_of_comp_eq f' i j f hij
  obtain ⟨v₁, w₁, F₁, hF₁, ⟨rfl, rfl, hk⟩, ⟨rfl, rfl, hf'⟩, -, hβ⟩ := exists_edge_of_sides h₁
  obtain ⟨v₂, w₂, F₂, hF₂, ⟨rfl, rfl, hf₀'⟩, ⟨rfl, rfl, hf⟩, -, hq₀⟩ := exists_edge_of_sides h₂
  obtain ⟨v₃, w₃, F₃, -, ⟨-, -, h₃₁⟩, ⟨-, -, h₃₂⟩, hi', hj'⟩ := exists_edge_of_sides h₃
  obtain rfl := eq_of_evaluatedEdge (h₃₁.symm.trans hf')
  obtain rfl := eq_of_evaluatedEdge (h₃₂.symm.trans hf)
  obtain rfl := Edge.ext hi'
  obtain rfl := Edge.ext hj'
  obtain rfl := Edge.ext hβ
  obtain rfl := Edge.ext hq₀
  have hF₃ : IsIso (homMk F₃) := isIso_arrowHom _ hi hj
  have hφ : IsCartesianHom (arrowEndpoint C 1) (homMk F₁ ≫ homMk F₃) :=
    (isCartesianHom_of_isIso hF₃).comp_iff.2 ((isCartesianHom_homMk_iff F₁).2 (hF₁.1 hs₁))
  obtain ⟨χ, hχ⟩ := exists_isCartesianHom hφ ((isCartesianHom_homMk_iff F₂).2 (hF₂.1 hs₂)) ρ
    (by rw [CategoryTheory.Functor.map_comp]; exact hρ)
  exact (isHypercompleteMorphism_iff_of_edge_eq hk).2 (isHypercompleteMorphism_evaluatedEdge hχ
    ((isHypercompleteMorphism_iff_of_edge_eq hf₀').1 hf₀))

/-! ### Locality along a morphism to the base -/

variable {y : C _⦋0⦌}

/-- The object `v` of the slice over `y` is local for the `∞`-connective morphisms `l : a ⟶ b` of
the slice such that `b ⟶ y` factors through `q : u ⟶ y`. -/
private def LocalAlong [SSet.Quasicategory (sliceOver y)] (v : (sliceOver y) _⦋0⦌) {u : C _⦋0⦌}
    (q : HomotopyCategory.mk u ⟶ HomotopyCategory.mk y) : Prop :=
  ∀ l : (Δ[1] : SSet.{u}) ⟶ sliceOver y, l ≫ sliceProj y ∈ connectiveEdges C ⊤ →
    ∀ r : HomotopyCategory.mk ((sliceProj y).app (op ⦋0⦌) (edgeTarget l)) ⟶ HomotopyCategory.mk u,
      r ≫ q = homMk (structEdge y (edgeTarget l)) → IsIso (nativePrecomposition v l)

variable [SSet.Quasicategory (sliceOver (X := C) y)] {v : (sliceOver (X := C) y) _⦋0⦌}

omit [C.Quasicategory] in
private theorem LocalAlong.comp {u u' : C _⦋0⦌}
    {q : HomotopyCategory.mk u ⟶ HomotopyCategory.mk y} (h : LocalAlong v q)
    (r : HomotopyCategory.mk u' ⟶ HomotopyCategory.mk u) : LocalAlong v (r ≫ q) :=
  fun l hl r' hr' ↦ h l hl (r' ≫ r) (by rw [Category.assoc, hr'])

private theorem LocalAlong.isHypercompleteMorphism (h : LocalAlong v (𝟙 (HomotopyCategory.mk y))) :
    IsHypercompleteMorphism (structEdge y v) := by
  rw [isHypercompleteMorphism_iff_forall_isIso, overcategoryVertex_overVertexEdgeStruct]
  exact fun l hl ↦ h l hl _ (Category.comp_id _)

/-- **Base change.** If a base change of `v` along `q₀ : y₀ ⟶ y` is hypercomplete, then `v` is local
along `q₀`. For `l : a ⟶ b` over `y`, the adjunction between the slices over `b` and `y` identifies
`Map_y(l, v)` with `Map_b(l, b × v)`, and `b × v` is a base change of the hypercomplete morphism
`f₀`. -/
private theorem localAlong_of_isPullbackSquare (hC : ConnectivityAmbient C) {x₀ y₀ : C _⦋0⦌}
    {f₀ : Edge x₀ y₀} {q' : Edge x₀ ((sliceProj y).app (op ⦋0⦌) v)} {q₀ : Edge y₀ y}
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (h : IsSquareWithSides s f₀ q' q₀ (structEdge y v)) (hf₀ : IsHypercompleteMorphism f₀) :
    LocalAlong v (homMk q₀) := by
  intro l hl r hr
  let π := sliceProj y
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  let b := edgeTarget l
  let : (sliceOver b).Quasicategory := quasicategory_simplicialOvercategory _
  have hS := isCartesianFibration_arrowTarget_simplicialOvercategory hC.isCartesianFibration y
  have hfin : IsFinal (sliceOver y) (sliceOne y) := isFinal_overcategoryVertex_id y
  obtain ⟨G, hG, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection hS ⟨_, hfin⟩ b
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hG
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  -- A morphism of the slice over `b` which lies over `l`.
  obtain ⟨l', hl'⟩ : ∃ l' : (Δ[1] : SSet.{u}) ⟶ sliceOver b, l' ≫ sliceProj b = l := by
    obtain ⟨w, hw, -⟩ := (isRightFibration_simplicialOvercategoryProjection _).exists_arrow
      (p := sliceProj b) (arrowVertex l) (sliceOne b) (by
        rw [← edgeTarget_edgeOfArrowVertex, edgeOfArrowVertex_arrowVertex]
        exact (simplicialOvercategoryProjection_overcategoryVertex _).symm)
    refine ⟨edgeOfArrowVertex w, ?_⟩
    rw [← edgeOfArrowVertex_map, hw, edgeOfArrowVertex_arrowVertex]
  rw [← hl', hG.isIso_nativePrecomposition_comp_iff]
  let w := G.app (op ⦋0⦌) v
  have hw := (isHypercompleteMorphism_iff_forall_isIso (structEdge b w)).1 ?_ l' ?_
  · rwa [overcategoryVertex_overVertexEdgeStruct] at hw
  · refine (isHypercompleteMorphism_map_sliceProjection_iff hC.exists_isInfinityColimit _ _).1 ?_
    obtain ⟨ut₀, hu₁, hu₀⟩ := hfin.exists_hom b
    obtain ⟨vt₀, hv₁, hv₀⟩ := hfin.exists_hom v
    let ut : Edge b (sliceOne y) := Edge.mk ut₀ hu₁ hu₀
    let vt : Edge v (sliceOne y) := Edge.mk vt₀ hv₁ hv₀
    obtain ⟨S, hS', hsides⟩ := isPullbackSquare_counit b ε hS hε hfin v ut vt
    have hstruct : IsIso (homMk (structEdge y (sliceOne y))) := by
      refine isIso_homMk_of_edge_eq (Edge.id y) _
        (overVertexEdgeStruct_overcategoryVertex (Edge.id y)).symm ?_
      rw [HomotopyCategory.homMk_id]
      infer_instance
    refine isHypercompleteMorphism_of_factorization hC.isCartesianFibration
      ((isPullbackSquare_iff_comp_rightFibration hπ S).1 hS') (hsides.comp π)
      (i := Edge.id _) (j := structEdge y (sliceOne y)) (f := structEdge y v) ?_ ?_ hstruct hs h r
      ?_ hf₀
    · rw [HomotopyCategory.homMk_id, Category.id_comp]
      exact overEdge_comp_homMk y vt
    · rw [HomotopyCategory.homMk_id]; infer_instance
    · exact hr.trans (overEdge_comp_homMk y ut).symm
  · exact (isNConnective_iff_map_sliceProjection _ hC.exists_isInfinityColimit _ ⊤).2 <|
      (isNConnective_iff_of_edge_eq (SSet.yonedaEquiv_comp _ _) ⊤).1 (hl' ▸ hl)

/-- **Universal colimits.** Let `d` be a colimit diagram with cone point `u` and let `q : u ⟶ y`. If
`v` is local along every composite `d k ⟶ u ⟶ y`, then it is local along `q`. A morphism `l : a ⟶ b`
over `y` whose target maps to `u` is the colimit of its base changes along `d k ⟶ u`. -/
private theorem localAlong_of_isColimitDiagram (hC : ConnectivityAmbient C) {K : SSet.{u}}
    (hU : HasUniversalColimitsOfShape K C) (hK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C} (hd : IsColimitDiagram d)
    (q : HomotopyCategory.mk (colimitConeApex d) ⟶ HomotopyCategory.mk y)
    (h : ∀ k : K _⦋0⦌, LocalAlong v (homMk (colimitConeLeg d k) ≫ q)) : LocalAlong v q := by
  intro l hl r hr
  let π := sliceProj y
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  obtain ⟨r₀, rfl⟩ := exists_homMk_eq r
  -- Pull the diagram `d` back to the target of `l`.
  obtain ⟨γ, hγ, hγ₁, hγp, hγ₀⟩ := exists_isCartesianTransformation_isColimitDiagram hU hK hd
    (SSet.yonedaEquiv.symm (arrowVertex (SSet.yonedaEquiv.symm r₀.edge))) (by
      refine (arrowVertex_comp_arrowEndpoint _ _).trans
        ((congrArg SSet.const (edgeMap_target r₀)).trans ?_)
      apply SSet.yonedaEquiv.injective
      exact SSet.yonedaEquiv_const _)
  -- Pull `l` back along the legs of the new diagram.
  obtain ⟨α, hα, hα₁, hαp, hα₀⟩ := exists_isCartesianTransformation_isColimitDiagram hU hK hγ₀
    (SSet.yonedaEquiv.symm (arrowVertex (l ≫ π))) (by
      rw [arrowVertex_comp_arrowEndpoint, ← Category.assoc, hγp, arrowVertex_comp_arrowEndpoint]
      exact congrArg SSet.const (edgeMap_source r₀).symm)
  -- Lift the family of arrows to the slice over `y`.
  obtain ⟨A, hA₀, hA₁⟩ : ∃ A : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj (sliceOver y),
      simplicialJoinInr K Δ[0] ≫ A = SSet.yonedaEquiv.symm (arrowVertex l) ∧
        A ≫ (ihom Δ[1]).map π = α := by
    have hr := LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point K
    have : HasLiftingProperty (simplicialJoinInr K Δ[0]) ((ihom Δ[1]).map π) :=
      hr _ ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_ihom_map Δ[1] hπ))
    have sq : CommSq (SSet.yonedaEquiv.symm (arrowVertex l)) (simplicialJoinInr K Δ[0])
        ((ihom Δ[1]).map π) α := ⟨by
      rw [hαp]
      exact arrowVertex_comp_ihom_map l π⟩
    have := HasLiftingProperty.sq_hasLift sq
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hA : IsColimitDiagram A := by
    refine colimitDiagram_of_pointwise fun s ↦ ?_
    refine isColimitDiagram_of_isColimitDiagram_comp_projection _ _ ?_
    have hs : (A ≫ evalAtVertex s (sliceOver y)) ≫ π = α ≫ evalAtVertex s C := by
      rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, hA₁]
    refine hs ▸ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact hα₀
    · exact hα₁ ▸ hγ₀
  have key := representedEquivalences_colimit v (fun p ↦ by
    obtain ⟨c, hc, -⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp
      _ _ (hK (p ≫ π))
    exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
      (simplicialUndercategoryVertexEquiv p c).property,
      (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩) hA (fun k ↦ ?_)
  · rw [isIso_nativePrecomposition_iff_representedEdge]
    refine (congrArg (fun k ↦ IsEquivalenceEdge (representedEdge v k)) ?_).mp key
    refine (congrArg edgeOfArrowVertex ?_).trans (edgeOfArrowVertex_arrowVertex l)
    have := congrArg SSet.yonedaEquiv hA₀
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at this
    exact this
  · rw [← isIso_nativePrecomposition_iff_representedEdge]
    let x := (simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k
    let c : Edge x (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) :=
      (colimitConeLeg (𝟙 _) k).ofEq rfl (by rw [colimitConeApex, Category.comp_id])
    have hc : (colimitConeLeg d k).edge = d.app (op ⦋1⦌) c.edge := by
      change _ = d.app (op ⦋1⦌) (colimitConeLeg (𝟙 _) k).edge
      rw [colimitConeLeg_edge, colimitConeLeg_edge, Category.comp_id, ← SSet.yonedaEquiv_comp,
        Category.assoc]
    let l' := edgeOfArrowVertex (A.app (op ⦋0⦌) x)
    change IsIso (nativePrecomposition v l')
    have hAα (z : (simplicialJoin K (Δ[0] : SSet.{u})) _⦋0⦌) :
        edgeOfArrowVertex (A.app (op ⦋0⦌) z) ≫ π = edgeOfArrowVertex (α.app (op ⦋0⦌) z) := by
      rw [← edgeOfArrowVertex_map, ← hA₁]
      rfl
    have hpt : A.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) =
        arrowVertex l := by
      have := congrArg SSet.yonedaEquiv hA₀
      rwa [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at this
    have hl' : l' ≫ π ∈ connectiveEdges C ⊤ := by
      rw [hAα]
      refine mem_connectiveEdges_of_isCartesianEdge hC (c.map α) ?_ ?_
      · have := (isCartesianTransformation_iff_cartesianEdges α).1 hα (SSet.yonedaEquiv.symm c.edge)
        rwa [SSet.yonedaEquiv_symm_comp] at this
      · rw [← hAα, hpt, edgeOfArrowVertex_arrowVertex]
        exact hl
    -- The leg from the target of `l'` to the target of `l`.
    have ht : edgeTarget l' = (A ≫ arrowEndpoint _ 1).app (op ⦋0⦌) x :=
      edgeTarget_edgeOfArrowVertex _
    have ht' : (A ≫ arrowEndpoint _ 1).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}))) = edgeTarget l := by
      rw [← edgeOfArrowVertex_arrowVertex l, ← hpt, edgeTarget_edgeOfArrowVertex]
      rfl
    let e : Edge (edgeTarget l') (edgeTarget l) := (c.map (A ≫ arrowEndpoint _ 1)).ofEq ht.symm ht'
    have hAγ : (A ≫ arrowEndpoint _ 1) ≫ π = γ ≫ arrowEndpoint C 0 := by
      rw [← hα₁, ← hA₁, Category.assoc, Category.assoc]
      rfl
    have hγx : (arrowEndpoint C 0).app (op ⦋0⦌) (γ.app (op ⦋0⦌) x) =
        π.app (op ⦋0⦌) (edgeTarget l') := by
      rw [ht]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hAγ (op ⦋0⦌)) x).symm
    have hγx' : (arrowEndpoint C 1).app (op ⦋0⦌) (γ.app (op ⦋0⦌) x) =
        (colimitConeDiagram d).app (op ⦋0⦌) k :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hγ₁ (op ⦋0⦌)) x
    refine h k l' hl' (homMk ((arrowVertexEdge (γ.app (op ⦋0⦌) x)).ofEq hγx hγx')) ?_
    have hsq := comp_eq_comp_ofEq (c.map γ) (xa := (arrowVertexEdge (γ.app _ x)).ofEq hγx hγx')
      (xb := e.map π) (ac := colimitConeLeg d k) (bc := r₀) rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app hAγ (op ⦋1⦌)) c.edge)
      (hc.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hγ₁ (op ⦋1⦌)) c.edge).symm) (by
        have := congrArg SSet.yonedaEquiv hγp
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at this
        rw [this]
        change _ = SSet.yonedaEquiv (edgeOfArrowVertex _)
        rw [edgeOfArrowVertex_arrowVertex, Equiv.apply_symm_apply])
    rw [← Category.assoc, hsq, Category.assoc, hr]
    exact overEdge_comp_homMk y e

omit [C.Quasicategory] in
private theorem localAlong_congr {u u' t : C _⦋0⦌} {e : Edge u t} {e' : Edge u' t}
    (h : e.edge = e'.edge) {q : HomotopyCategory.mk t ⟶ HomotopyCategory.mk y}
    (he : LocalAlong v (homMk e ≫ q)) : LocalAlong v (homMk e' ≫ q) := by
  obtain rfl : u = u' := by rw [← e.src_eq, h, e'.src_eq]
  rwa [← Edge.ext h]

/-- An edge of the augmented index whose target is the empty ordinal, and whose source is not,
factors through the ordinal `[0]`. -/
private theorem homMk_comp_augmentation (V : AugmentedSimplicialObjectIn C)
    {a : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ} (r : a ⟶ augmentedZero)
    (e : Edge (augmentedOrdinalVertex a)
      (augmentedOrdinalVertex (op (AsSmall.up.obj WithInitial.star)))) :
    homMk (V.structureEdge r) ≫ homMk (V.structureEdge
      (augmentedEmptyIsTerminal.from augmentedZero)) = homMk (e.map V) := by
  have he : augmentedOrdinalEdge (r ≫ augmentedEmptyIsTerminal.from augmentedZero) = e :=
    nerve.homEquiv.injective (augmentedEmptyIsTerminal.hom_ext _ _)
  rw [AugmentedSimplicialObjectIn.homMk_structureEdge_comp,
    AugmentedSimplicialObjectIn.structureEdge, he]
  rfl

omit [C.Quasicategory] in
private theorem homMk_comp_ofEq_id {a b b' : C _⦋0⦌} (e : Edge a b) (h : b = b') :
    homMk e ≫ homMk ((Edge.id b).ofEq rfl h) = homMk (e.ofEq rfl h) := by
  subst h
  exact (congrArg (homMk e ≫ ·) (HomotopyCategory.homMk_id b)).trans (Category.comp_id _)

/-- **Effective epimorphisms.** The Čech nerve of an effective epimorphism `p : y₀ ⟶ y` is a
simplicial object with colimit `y`, and each of its terms maps to `y₀`. So an object which is local
along `p` is local along the identity of `y`. -/
private theorem localAlong_id (hC : ConnectivityAmbient C) {y₀ : C _⦋0⦌} {p : Edge y₀ y}
    (hp : IsEffectiveEpimorphism p) (h : LocalAlong v (homMk p)) :
    LocalAlong v (𝟙 (HomotopyCategory.mk y)) := by
  obtain ⟨V, hV, hres⟩ := hp
  rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply] at hres
  let g : augmentedZero.{u} ⟶ op (AsSmall.up.obj WithInitial.star) :=
    augmentedEmptyIsTerminal.from _
  have hg : (V.structureEdge g).edge = p.edge := by
    rw [← hV.2]
    exact congrArg (V.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      (augmentedEmptyIsTerminal.hom_ext _ _))
  obtain rfl : y₀ = _ := by rw [← p.src_eq, ← hg, (V.structureEdge g).src_eq]
  obtain rfl : y = _ := by rw [← p.tgt_eq, ← hg, (V.structureEdge g).tgt_eq]
  obtain rfl := Edge.ext hg
  let d := simplicialObjectAugmentationIso.hom ≫ V
  have hι : colimitConeApex simplicialObjectAugmentationIso.{u}.hom =
      augmentedOrdinalVertex (op (AsSmall.up.obj WithInitial.star)) := by
    rw [colimitConeApex, simplicialObjectAugmentationIso_inr]
    exact SSet.yonedaEquiv_const (augmentedOrdinalVertex _)
  have hd : colimitConeApex d = V.value (op (AsSmall.up.obj WithInitial.star)) := by
    rw [AugmentedSimplicialObjectIn.value, ← hι, colimitConeApex, ← Category.assoc,
      SSet.yonedaEquiv_comp]
  let i := (Edge.id (colimitConeApex d)).ofEq rfl hd
  have hi : IsIso (homMk i) := by
    refine isIso_homMk_of_edge_eq (Edge.id (colimitConeApex d)) i rfl ?_
    rw [HomotopyCategory.homMk_id]
    infer_instance
  suffices hv : LocalAlong v (homMk i) by
    have := hv.comp (inv (homMk i))
    rwa [IsIso.inv_hom_id] at this
  refine localAlong_of_isColimitDiagram hC hC.hasUniversalColimitsOfShape
    hC.exists_isInfinityColimit hres _ fun k ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, augmentedOrdinalVertex (augmentedOrdinal n) =
      (colimitConeDiagram simplicialObjectAugmentationIso.{u}.hom).app (op ⦋0⦌) k := by
    rw [colimitConeDiagram, simplicialObjectAugmentationIso_inl,
      simplicialObjectAugmentationInclusion_eq]
    exact ⟨(AsSmall.down.obj (((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app
      (op ⦋0⦌) k).obj 0).unop).len, ComposableArrows.ext₀ rfl⟩
  let e := (colimitConeLeg simplicialObjectAugmentationIso.{u}.hom k).ofEq hn.symm hι
  let r : augmentedOrdinal.{u} n ⟶ augmentedZero :=
    (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))).op
  rw [homMk_comp_ofEq_id, ← Category.comp_id (homMk _)]
  refine localAlong_congr (e := e.map V) ?_ ?_
  · change V.app (op ⦋1⦌) (colimitConeLeg _ k).edge = (colimitConeLeg d k).edge
    rw [colimitConeLeg_edge, colimitConeLeg_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
      Category.assoc]
  · exact (congrArg (LocalAlong v) ((homMk_comp_augmentation V r e).trans
      (Category.comp_id _).symm)).mp (h.comp _)

end HypercompleteDescent

open HypercompleteDescent

/-! ### Descent -/

section Descent

/-- Descent along the composite of a universal colimit and an effective epimorphism. -/
private theorem isHypercompleteMorphism_of_localAlong (hC : ConnectivityAmbient C) {x y : C _⦋0⦌}
    {f : Edge x y} {y₀ : C _⦋0⦌} {p : Edge y₀ y} (hp : IsEffectiveEpimorphism p)
    (h : ∀ [(sliceOver y).Quasicategory], LocalAlong (overcategoryVertex f) (homMk p)) :
    IsHypercompleteMorphism f := by
  let : (sliceOver y).Quasicategory := quasicategory_simplicialOvercategory _
  exact (isHypercompleteMorphism_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex f)).1
    (localAlong_id hC hp h).isHypercompleteMorphism

private theorem localAlong_overcategoryVertex (hC : ConnectivityAmbient C) {x' x y' y : C _⦋0⦌}
    {f' : Edge x' y'} {q' : Edge x' x} {q : Edge y' y} {f : Edge x y}
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) (h : IsSquareWithSides s f' q' q f)
    (hf' : IsHypercompleteMorphism f') [(sliceOver y).Quasicategory] :
    LocalAlong (overcategoryVertex f) (homMk q) :=
  localAlong_of_isPullbackSquare hC
    (q' := q'.ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex f).symm) hs
    ⟨h.left, h.top, h.bottom, by rw [overVertexEdgeStruct_overcategoryVertex]; exact h.right⟩ hf'

/-- **HTT Remark 6.5.2.22**, for one effective epimorphism. In a pullback square with left side
`f'`, right side `f` and bottom side an effective epimorphism, `f'` is hypercomplete if and only if
`f` is. -/
theorem ConnectivityAmbient.isHypercompleteMorphism_iff_of_isPullbackSquare
    (hC : ConnectivityAmbient C) {x' x y' y : C _⦋0⦌} {f' : Edge x' y'} {q' : Edge x' x}
    {q : Edge y' y} {f : Edge x y} {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (h : IsSquareWithSides s f' q' q f) (hq : IsEffectiveEpimorphism q) :
    IsHypercompleteMorphism f' ↔ IsHypercompleteMorphism f :=
  ⟨fun hf' ↦ isHypercompleteMorphism_of_localAlong hC hq
    (localAlong_overcategoryVertex hC hs h hf'),
    hs.isHypercompleteMorphism_left h⟩

/-- **HTT Remark 6.5.2.22.** Let `c` exhibit an object `t` as the coproduct of a family `(yᵢ)`, with
coprojections `jᵢ : yᵢ ⟶ t`, and let `qᵢ : yᵢ ⟶ y` be morphisms such that the induced morphism
`p : t ⟶ y` is an effective epimorphism. If the base change `f'ᵢ` of `f : x ⟶ y` along `qᵢ` is
hypercomplete for every `i`, then `f` is hypercomplete. The converse holds too. Coproducts indexed
by `I` are supposed to exist and to be universal; for an ∞-topos and a small set `I` see
`IsInfinityTopos.isHypercompleteMorphism_iff_of_coproduct`. -/
theorem ConnectivityAmbient.isHypercompleteMorphism_iff_of_coproduct (hC : ConnectivityAmbient C)
    {I : Type u} (hU : HasUniversalColimitsOfShape (nerve (Discrete I)) C)
    (hI : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    {c : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u}) ⟶ C} (hc : IsColimitDiagram c)
    {x y : C _⦋0⦌} {f : Edge x y} {x' y' : I → C _⦋0⦌} {j : ∀ i, Edge (y' i) (colimitConeApex c)}
    (hj : ∀ i, (j i).edge =
      (colimitConeLeg c (SSet.yonedaEquiv (discreteNerveVertex I i))).edge)
    {p : Edge (colimitConeApex c) y} (hp : IsEffectiveEpimorphism p) {q : ∀ i, Edge (y' i) y}
    (hq : ∀ i, homMk (j i) ≫ homMk p = homMk (q i))
    {f' : ∀ i, Edge (x' i) (y' i)} {q' : ∀ i, Edge (x' i) x}
    {s : I → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)} (hs : ∀ i, IsPullbackSquare (s i))
    (h : ∀ i, IsSquareWithSides (s i) (f' i) (q' i) (q i) f) :
    (∀ i, IsHypercompleteMorphism (f' i)) ↔ IsHypercompleteMorphism f := by
  refine ⟨fun hf' ↦ isHypercompleteMorphism_of_localAlong hC hp ?_,
    fun hf i ↦ (hs i).isHypercompleteMorphism_left (h i) hf⟩
  intro
  refine localAlong_of_isColimitDiagram hC hU hI hc _ fun k ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i, SSet.yonedaEquiv (discreteNerveVertex I i) = k :=
    ⟨(k.obj 0).as, (Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₀ rfl)⟩
  refine localAlong_congr (hj i) ?_
  rw [hq]
  exact localAlong_overcategoryVertex hC (hs i) (h i) (hf' i)

end Descent

end

end HigherToposTheory
