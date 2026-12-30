module

public import HigherToposTheory.Chapter1.CoherentRealizationComponents
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedDiagramClassesComplete
public import HigherToposTheory.Chapter1.PerfectModelRecognition
public import HigherToposTheory.Chapter1.PerfectMorphismClassInverseImage
public import HigherToposTheory.Chapter2.CoherentDiagramColimits
public import HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
public import HigherToposTheory.Chapter2.DiscretePresheafDiagrams
public import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel
public import HigherToposTheory.Chapter3.DiscreteEnrichmentColimits
public import HigherToposTheory.Chapter6.LocalModelStructure.LocalEquivalences
public import HigherToposTheory.Chapter6.LocalModelStructure.PushoutStability
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality

import HigherToposTheory.Chapter1.KanFibrationComponentLifting
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import Mathlib.AlgebraicTopology.ModelCategory.Transport

/-!
# Enriched-site local projective model structure and boundary/component receivers (Toward HTT 6.5.2.15)

Toward [HTT Remark 6.5.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=689)
(IAS April 9, 2017, printed p. 671 / PDF p. 689; cf. Toën–Vezzosi, *Homotopical Algebraic
Geometry I*, §3, narrowed to the scope verified below), this module formalizes the enriched local
projective model structure on simplicial presheaves over a small simplicial category `T` equipped
with a Grothendieck topology `τ` on its component category `hT = ComponentCategory.{u} T`,
together with the closed-monoidal relative-boundary and component-union receivers.

## Attribution

All mathematical constructions, receivers, and proof routes in this module follow `@Yonoha`'s
contributions on Hub `#4085`:
- Closed-monoidal relative-boundary comparison and vertex lifting criterion:
  adapted from `@Yonoha`'s verified receiver in
  [Hub `#4085#issuecomment-8026493760`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8026493760)
  (implemented via Mathlib's `Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom` and
  `HigherToposTheory.liftVertexInComponent`).
- Component-union subcomplex and all-parameter unique lifting receiver:
  adapted from `@Yonoha`'s verified receiver in
  [Hub `#4085#issuecomment-8031321881`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8031321881)
  (implemented directly via pinned Shared `LeanFormalizations.Quasicategories.componentSubcomplex`,
  using `LeanFormalizations.Quasicategories.SimplicialComponentCategory`, which adapts the
  Tau Ceti contributors' `PiZero.lean` under Apache-2.0).
- Robust pulled-back Grothendieck topology `J₀` on `T₀`, degree-zero restriction `U`,
  saturated-sieve local lifting comparison, inverse-image perfection, and left-proper combinatorial
  enriched local projective model structure:
  formalizing `@Yonoha`'s proof route in
  [Hub `#4085#issuecomment-8037823267`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4085#issuecomment-8037823267)
  (reusing Book `HigherToposTheory.componentProjection` and Mathlib's `Sieve.functorPushforward` /
  `Sieve.functorPullback`).

## Scope

This module proves:
1. **Closed-monoidal relative-boundary receiver** (`relativeBoundaryComparison`,
   `relativeBoundaryComparison_eq_pullbackObjObj_π`,
   `hasLiftingProperty_iff_surjective_relativeBoundaryComparison`,
   `hasLiftingProperty_iff_surjective_relativeBoundaryComparison_vertices`,
   `fibration_relativeBoundaryComparison`, `exists_vertex_lift_iff_mem_range_mapπ₀`,
   `hasStrictLift_iff_mem_range_mapπ₀_relativeBoundaryComparison`).
2. **Component-union & all-parameter unique lifting receiver** (`componentUnion`,
   `componentUnion_eq_componentSubcomplex`, `componentUnionPiZeroEquiv`,
   `componentUnionPiZeroEquiv_eq_componentSubcomplexComponentsEquiv`,
   `existsUnique_lift_componentUnion`,
   `existsUnique_lift_componentUnion_all_parameters`,
   `existsUnique_lift_componentUnion_stdSimplex_parameters`,
   `hasLiftingProperty_componentUnion_boundary_succ_parameters`,
   `not_hasLiftingProperty_bot_componentUnion_empty`).
3. **Robust vertex topology & degree-zero restriction** (`vertexToComponentFunctor`,
   `vertexToComponentFunctor_eq_componentProjection`, `sieveImage`,
   `sieveImage_eq_functorPushforward`, `mem_sieveImage_iff`, `sievePreimage`,
   `sievePreimage_eq_functorPullback`, `robustVertexTopology`,
   `sievePreimage_mem_robustVertexTopology_iff`,
   `vertexEnrichmentCounit`, `degreeZeroRestriction`, `preservesColimitsOfSize_degreeZeroRestriction`).
4. **Enriched local weak equivalences & strict boundary-lifting criterion for projective fibrations
   between projectively fibrant presheaves** (`enrichedLocalWeakEquivalences`,
   `enrichedLocalWeakEquivalences_iff_hasLocalSimplicialLifts`,
   `hasStrictLift_iff_of_homMk_eq`, `enrichedLocalWeakEquivalences_iff_sieveImage_mem`).
   This strict boundary-lifting characterization applies specifically to projective fibrations
   between projectively fibrant enriched presheaves (narrowed from the broader discussion in
   Toën–Vezzosi, *HAG I*, §3.3).
5. **Existence of the left-proper combinatorial enriched local projective model structure**
   (`isPerfectMorphismClass_enrichedLocalWeakEquivalences`,
   `exists_simplicialDiagramLocalProjectiveModel`, `exists_enrichedLocalProjectiveModelCategory`),
   constructed via `robustVertexTopology`, `degreeZeroRestriction`, inverse-image perfection
   (HTT Corollary A.2.6.14), and HTT Proposition A.2.6.15.

**Open scope (not proved here):**
- Identifying this enriched local projective model structure as the left Bousfield localization at
  hypercovers (cf. Toën–Vezzosi, *HAG I*, §3.4) remains open.
- The equivalence with hypercomplete sheaves `N(A°) ≃ Shv_J(N_hc(T^fib))^∧` in HTT Remark
  `6.5.2.15` remains open (requiring hypercover localization, the unrestricted enriched prestack
  comparison `Θ` preserving representables and evaluation maps, general ∞-site sheafification, and
  hypercompletion comparison).
- Row `6.5.2.15` in `docs/ledger.csv` therefore remains `planned`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty EnrichedCategory
  HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

namespace HigherToposTheory.EnrichedSiteLocalModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Closed-monoidal relative-boundary comparison receiver -/

section RelativeBoundary

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]

/-- Precomposition on curried morphisms from the monoidal unit agrees with currying the
precomposition. -/
lemma curry'_pre {A K E : C} (i : A ⟶ K) (f : K ⟶ E) :
    curry' f ≫ (pre i).app E = curry' (i ≫ f) := by
  rw [curry', curry_pre_app, curry', ← Category.assoc, rightUnitor_naturality, Category.assoc]

variable [HasPullbacks C]

/-- The pullback target `E^A ×_{B^A} B^K` of the relative-boundary comparison map for
`i : A ⟶ K` and `p : E ⟶ B`, definitionally equal to
`(Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).pt`. -/
abbrev relativeBoundaryTarget {A K E B : C} (i : A ⟶ K) (p : E ⟶ B) : C :=
  pullback ((ihom A).map p) ((pre i).app B)

/-- The canonical relative-boundary comparison morphism `E^K ⟶ E^A ×_{B^A} B^K` formed from
restriction along `i` and postcomposition with `p`, implemented directly as Mathlib's
pullback-hom projection
`(Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π`. -/
@[expose] def relativeBoundaryComparison {A K E B : C} (i : A ⟶ K) (p : E ⟶ B) :
    (ihom K).obj E ⟶ relativeBoundaryTarget i p :=
  (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π

/-- `relativeBoundaryComparison i p` agrees definitionally with Mathlib's pullback-hom projection
`(Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π`. -/
lemma relativeBoundaryComparison_eq_pullbackObjObj_π {A K E B : C} (i : A ⟶ K) (p : E ⟶ B) :
    relativeBoundaryComparison i p =
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π :=
  rfl

@[reassoc (attr := simp)]
lemma relativeBoundaryComparison_fst {A K E B : C} (i : A ⟶ K) (p : E ⟶ B) :
    relativeBoundaryComparison i p ≫ pullback.fst _ _ = (pre i).app E :=
  (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π_fst

@[reassoc (attr := simp)]
lemma relativeBoundaryComparison_snd {A K E B : C} (i : A ⟶ K) (p : E ⟶ B) :
    relativeBoundaryComparison i p ≫ pullback.snd _ _ = (ihom K).map p :=
  (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p).π_snd

/-- The point `𝟙_ C ⟶ E^A ×_{B^A} B^K` classifying a commuting square `a ≫ p = i ≫ b`. -/
@[expose] def relativeBoundarySquarePoint {A K E B : C} (i : A ⟶ K) (p : E ⟶ B)
    {a : A ⟶ E} {b : K ⟶ B} (h : a ≫ p = i ≫ b) :
    𝟙_ C ⟶ relativeBoundaryTarget i p :=
  pullback.lift (curry' a) (curry' b) (by rw [curry'_ihom_map, curry'_pre i, h])

@[reassoc (attr := simp)]
lemma relativeBoundarySquarePoint_fst {A K E B : C} (i : A ⟶ K) (p : E ⟶ B)
    {a : A ⟶ E} {b : K ⟶ B} (h : a ≫ p = i ≫ b) :
    relativeBoundarySquarePoint i p h ≫ pullback.fst _ _ = curry' a := by
  simp [relativeBoundarySquarePoint]

@[reassoc (attr := simp)]
lemma relativeBoundarySquarePoint_snd {A K E B : C} (i : A ⟶ K) (p : E ⟶ B)
    {a : A ⟶ E} {b : K ⟶ B} (h : a ≫ p = i ≫ b) :
    relativeBoundarySquarePoint i p h ≫ pullback.snd _ _ = curry' b := by
  simp [relativeBoundarySquarePoint]

/-- A commuting square `a ≫ p = i ≫ b` admits a diagonal filler if and only if its classifying
point lifts along `relativeBoundaryComparison i p`. -/
theorem exists_square_lift_iff_exists_relativeBoundaryComparison_point {A K E B : C}
    (i : A ⟶ K) (p : E ⟶ B) {a : A ⟶ E} {b : K ⟶ B} (h : a ≫ p = i ≫ b) :
    (∃ l : K ⟶ E, i ≫ l = a ∧ l ≫ p = b) ↔
      ∃ x : 𝟙_ C ⟶ (ihom K).obj E,
        x ≫ relativeBoundaryComparison i p = relativeBoundarySquarePoint i p h := by
  constructor
  · rintro ⟨l, hl, hr⟩
    refine ⟨curry' l, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, relativeBoundaryComparison_fst, relativeBoundarySquarePoint_fst,
        curry'_pre, hl]
    · rw [Category.assoc, relativeBoundaryComparison_snd, relativeBoundarySquarePoint_snd,
        curry'_ihom_map, hr]
  · rintro ⟨x, hx⟩
    refine ⟨uncurry' x, ?_, ?_⟩
    · apply curry'_injective
      rw [← curry'_pre i, curry'_uncurry']
      have h' := congrArg (fun k ↦ k ≫ pullback.fst _ _) hx
      simpa [Category.assoc] using h'
    · apply curry'_injective
      rw [← curry'_ihom_map, curry'_uncurry']
      have h' := congrArg (fun k ↦ k ≫ pullback.snd _ _) hx
      simpa [Category.assoc] using h'

/-- `i` has the left lifting property against `p` if and only if `relativeBoundaryComparison i p`
is surjective on points from the monoidal unit. -/
theorem hasLiftingProperty_iff_surjective_relativeBoundaryComparison {A K E B : C}
    (i : A ⟶ K) (p : E ⟶ B) :
    HasLiftingProperty i p ↔
      Function.Surjective (fun x : 𝟙_ C ⟶ (ihom K).obj E ↦
        x ≫ relativeBoundaryComparison i p) := by
  constructor
  · intro h z
    let a := uncurry' (z ≫ pullback.fst _ _)
    let b := uncurry' (z ≫ pullback.snd _ _)
    have ha : curry' a = z ≫ pullback.fst _ _ := by simp [a]
    have hb : curry' b = z ≫ pullback.snd _ _ := by simp [b]
    have w : a ≫ p = i ≫ b := by
      apply curry'_injective
      rw [← curry'_ihom_map, ← curry'_pre i, ha, hb, Category.assoc, Category.assoc,
        pullback.condition]
    let _ := h
    let sq : CommSq a i p b := ⟨w⟩
    refine ⟨curry' sq.lift, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, relativeBoundaryComparison_fst, curry'_pre, sq.fac_left, ha]
    · rw [Category.assoc, relativeBoundaryComparison_snd, curry'_ihom_map, sq.fac_right, hb]
  · intro h
    refine ⟨fun {a} {b} sq ↦ ?_⟩
    obtain ⟨z, hz⟩ := h (relativeBoundarySquarePoint i p sq.w)
    obtain ⟨l, hl, hr⟩ :=
      (exists_square_lift_iff_exists_relativeBoundaryComparison_point i p sq.w).2 ⟨z, hz⟩
    exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hr }

end RelativeBoundary

section SSetRelativeBoundary

universe u

/-- In `SSet.{u}`, `HasLiftingProperty i p` is equivalent to surjectivity on `0`-simplices of
`relativeBoundaryComparison i p`. -/
theorem hasLiftingProperty_iff_surjective_relativeBoundaryComparison_vertices
    {A K E B : SSet.{u}} (i : A ⟶ K) (p : E ⟶ B) :
    HasLiftingProperty i p ↔
      Function.Surjective ((relativeBoundaryComparison i p).app (op ⦋0⦌)) := by
  rw [hasLiftingProperty_iff_surjective_relativeBoundaryComparison]
  constructor
  · intro h z
    obtain ⟨x, hx⟩ := h ((SSet.unitHomEquiv _).symm z)
    change x ≫ relativeBoundaryComparison i p = (SSet.unitHomEquiv _).symm z at hx
    refine ⟨SSet.unitHomEquiv _ x, ?_⟩
    calc
      _ = SSet.unitHomEquiv _ (x ≫ relativeBoundaryComparison i p) := rfl
      _ = z := by rw [hx, Equiv.apply_symm_apply]
  · intro h z
    obtain ⟨x, hx⟩ := h (SSet.unitHomEquiv _ z)
    refine ⟨(SSet.unitHomEquiv _).symm x, ?_⟩
    apply (SSet.unitHomEquiv _).injective
    change (relativeBoundaryComparison i p).app (op ⦋0⦌)
      (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm x)) = SSet.unitHomEquiv _ z
    rw [Equiv.apply_symm_apply, hx]

/-- The `0`-simplex of `relativeBoundaryTarget i p` classifying a commuting square
`a ≫ p = i ≫ b` in `SSet.{u}`. -/
@[expose] def relativeBoundarySquareVertex {A K E B : SSet.{u}} (i : A ⟶ K) (p : E ⟶ B)
    {a : A ⟶ E} {b : K ⟶ B} (h : a ≫ p = i ≫ b) :
    (relativeBoundaryTarget i p) _⦋0⦌ :=
  SSet.unitHomEquiv _ (relativeBoundarySquarePoint i p h)

/-- A commuting square `a ≫ p = i ≫ b` in `SSet.{u}` has a strict diagonal lift if and only if
its classifying vertex lifts along `relativeBoundaryComparison i p`. -/
theorem exists_square_lift_iff_exists_relativeBoundaryComparison_vertex
    {A K E B : SSet.{u}} (i : A ⟶ K) (p : E ⟶ B) {a : A ⟶ E} {b : K ⟶ B} (h : a ≫ p = i ≫ b) :
    (∃ l : K ⟶ E, i ≫ l = a ∧ l ≫ p = b) ↔
      ∃ x : ((ihom K).obj E) _⦋0⦌,
        (relativeBoundaryComparison i p).app (op ⦋0⦌) x = relativeBoundarySquareVertex i p h := by
  rw [exists_square_lift_iff_exists_relativeBoundaryComparison_point i p h]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨SSet.unitHomEquiv _ x, congrArg (SSet.unitHomEquiv _) hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨(SSet.unitHomEquiv _).symm x, (SSet.unitHomEquiv _).injective ?_⟩
    change (relativeBoundaryComparison i p).app (op ⦋0⦌)
        (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm x)) =
      relativeBoundarySquareVertex i p h
    rw [Equiv.apply_symm_apply, hx]

/-- Specialization of `exists_square_lift_iff_exists_relativeBoundaryComparison_vertex` to
`LocalModelStructure.HasStrictLift` on the boundary inclusion `∂Δ[n] ↪ Δ[n]`. -/
theorem hasStrictLift_iff_exists_relativeBoundaryComparison_vertex
    {E B : SSet.{u}} (p : E ⟶ B) {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ E} {v : (Δ[n] : SSet.{u}) ⟶ B}
    (h : (SSet.boundary n).ι ≫ v = u ≫ p) :
    LocalModelStructure.HasStrictLift p u v ↔
      ∃ x : ((ihom (Δ[n] : SSet.{u})).obj E) _⦋0⦌,
        (relativeBoundaryComparison (SSet.boundary n).ι p).app (op ⦋0⦌) x =
          relativeBoundarySquareVertex (SSet.boundary n).ι p h.symm :=
  exists_square_lift_iff_exists_relativeBoundaryComparison_vertex (SSet.boundary n).ι p h.symm

/-- For a monomorphism `i : A ⟶ K` and a Kan fibration `p : E ⟶ B` in `SSet.{u}`, the relative
boundary comparison morphism `relativeBoundaryComparison i p` is a Kan fibration. -/
theorem fibration_relativeBoundaryComparison {A K E B : SSet.{u}} (i : A ⟶ K) (p : E ⟶ B)
    [Mono i] [Fibration p] :
    Fibration (relativeBoundaryComparison i p) :=
  SSet.fibration_pullbackObjObjπ
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p)

/-- For a Kan fibration `q : X ⟶ Y`, a vertex `y : Y _⦋0⦌` admits a strict preimage vertex along
`q` if and only if its connected component lies in the image of `mapπ₀ q`. -/
theorem exists_vertex_lift_iff_mem_range_mapπ₀ {X Y : SSet.{u}} (q : X ⟶ Y) [Fibration q]
    (y : Y _⦋0⦌) :
    (∃ x : X _⦋0⦌, q.app (op ⦋0⦌) x = y) ↔ π₀.mk y ∈ Set.range (mapπ₀ q) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨π₀.mk x, rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨x, hx, -⟩ := HigherToposTheory.liftVertexInComponent q c hc
    exact ⟨x, hx⟩

/-- For a Kan fibration `p : E ⟶ B`, a boundary square `(u, v)` admits a strict simplicial lift if
and only if the connected component of its classifying vertex lies in the image of
`mapπ₀ (relativeBoundaryComparison (SSet.boundary n).ι p)`. -/
theorem hasStrictLift_iff_mem_range_mapπ₀_relativeBoundaryComparison
    {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ E} {v : (Δ[n] : SSet.{u}) ⟶ B}
    (h : (SSet.boundary n).ι ≫ v = u ≫ p) :
    LocalModelStructure.HasStrictLift p u v ↔
      π₀.mk (relativeBoundarySquareVertex (SSet.boundary n).ι p h.symm) ∈
        Set.range (mapπ₀ (relativeBoundaryComparison (SSet.boundary n).ι p)) := by
  let _ : Fibration (relativeBoundaryComparison (SSet.boundary n).ι p) :=
    fibration_relativeBoundaryComparison (SSet.boundary n).ι p
  rw [hasStrictLift_iff_exists_relativeBoundaryComparison_vertex p h,
    exists_vertex_lift_iff_mem_range_mapπ₀]

end SSetRelativeBoundary

/-! ### Section 2: Component-union subcomplex and all-parameter unique lifting receiver -/

section ComponentUnion

universe u

variable {X A B K : SSet.{u}}

/-- The subcomplex of `X` consisting of all simplices whose vertices lie in the selected set `S`
of connected components of `X`, implemented directly via the pinned Shared
`LeanFormalizations.Quasicategories.componentSubcomplex`. -/
@[expose] def componentUnion (X : SSet.{u}) (S : Set (π₀ X)) : X.Subcomplex :=
  LeanFormalizations.Quasicategories.componentSubcomplex (X := X) (· ∈ S)

/-- `componentUnion X S` agrees definitionally with the pinned Shared `componentSubcomplex`. -/
lemma componentUnion_eq_componentSubcomplex (X : SSet.{u}) (S : Set (π₀ X)) :
    componentUnion X S = LeanFormalizations.Quasicategories.componentSubcomplex (X := X) (· ∈ S) :=
  rfl

lemma mem_componentUnion_vertex (S : Set (π₀ X)) (x : X _⦋0⦌) :
    x ∈ (componentUnion X S).obj (op ⦋0⦌) ↔ π₀.mk x ∈ S :=
  LeanFormalizations.Quasicategories.mem_componentSubcomplex_obj_zero (· ∈ S) x

lemma range_le_componentUnion_iff (g : B ⟶ X) (S : Set (π₀ X)) :
    Subcomplex.range g ≤ componentUnion X S ↔ ∀ q : π₀ B, mapπ₀ g q ∈ S := by
  constructor
  · intro h q
    induction q using π₀.rec with
    | mk b => exact (mem_componentUnion_vertex S (g.app _ b)).1 (h _ (Set.mem_range_self b))
  · intro h n y hy
    obtain ⟨b, rfl⟩ := hy
    intro v
    have he := ConcreteCategory.congr_hom (g.naturality v.op) b
    change g.app _ (B.map v.op b) = X.map v.op (g.app _ b) at he
    rw [← he]
    exact h (π₀.mk (B.map v.op b))

lemma mapπ₀_componentUnion_ι_mem (S : Set (π₀ X)) (q : π₀ (componentUnion X S).toSSet) :
    mapπ₀ (componentUnion X S).ι q ∈ S :=
  (LeanFormalizations.Quasicategories.componentSubcomplex_mem_range_mapπ₀_iff (· ∈ S) _).1 ⟨q, rfl⟩

/-- Any commuting square from a `π₀`-surjective morphism `i : A ⟶ B` into the component-union
inclusion `(componentUnion X S).ι` admits a unique diagonal lift. -/
theorem existsUnique_lift_componentUnion (S : Set (π₀ X)) (i : A ⟶ B)
    (hi : Function.Surjective (mapπ₀ i)) {a : A ⟶ (componentUnion X S).toSSet}
    {b : B ⟶ X} (w : a ≫ (componentUnion X S).ι = i ≫ b) :
    ∃! l : B ⟶ (componentUnion X S).toSSet,
      i ≫ l = a ∧ l ≫ (componentUnion X S).ι = b := by
  have h : Subcomplex.range b ≤ componentUnion X S := (range_le_componentUnion_iff b S).2 (by
    intro q
    obtain ⟨q', rfl⟩ := hi q
    rw [← mapπ₀_comp_apply, ← w, mapπ₀_comp_apply]
    exact mapπ₀_componentUnion_ι_mem S _)
  let l := Subcomplex.lift b h
  have hl : l ≫ (componentUnion X S).ι = b := Subcomplex.lift_ι b h
  refine ⟨l, ⟨?_, hl⟩, ?_⟩
  · apply (cancel_mono (componentUnion X S).ι).1
    rw [Category.assoc, hl, w]
  · intro l' hl'
    exact (cancel_mono (componentUnion X S).ι).1 (hl'.2.trans hl.symm)

theorem surjective_mapπ₀_of_nonempty_preconnected (i : A ⟶ B)
    [A.Nonempty] [B.IsPreconnected] : Function.Surjective (mapπ₀ i) := by
  intro q
  obtain ⟨a⟩ := (inferInstance : A.Nonempty)
  exact ⟨π₀.mk a, Subsingleton.elim _ _⟩

/-- Holding a vertex `k` of `K` fixed sends connected components of `B` into `π₀ (B ⊗ K)`. -/
@[expose] def holdRightComponent (B K : SSet.{u}) (k : K _⦋0⦌) : π₀ B → π₀ (B ⊗ K) :=
  π₀.lift (fun b ↦ π₀.mk (X := B ⊗ K) (b, k)) (fun _ _ e ↦
    π₀.sound (Edge.mk (e.edge, (Edge.id k).edge)
      (Prod.ext e.src_eq (Edge.id k).src_eq) (Prod.ext e.tgt_eq (Edge.id k).tgt_eq)))

theorem surjective_mapπ₀_tensorHom_id (i : A ⟶ B) (hi : Function.Surjective (mapπ₀ i))
    (K : SSet.{u}) : Function.Surjective (mapπ₀ (i ⊗ₘ 𝟙 K)) := by
  intro q
  induction q using π₀.rec with
  | mk z =>
    obtain ⟨a, ha⟩ := hi (π₀.mk z.1)
    obtain ⟨a', rfl⟩ := π₀.mk_surjective a
    refine ⟨π₀.mk (X := A ⊗ K) (a', z.2), ?_⟩
    exact congrArg (holdRightComponent B K z.2) ha

/-- Simultaneous all-parameter unique lifting against `(componentUnion X S).ι` for any
`i : A ⟶ B` with nonempty `A` and preconnected `B`. -/
theorem existsUnique_lift_componentUnion_all_parameters (S : Set (π₀ X)) (i : A ⟶ B)
    [A.Nonempty] [B.IsPreconnected] (K : SSet.{u})
    {a : (A ⊗ K) ⟶ (componentUnion X S).toSSet} {b : (B ⊗ K) ⟶ X}
    (w : a ≫ (componentUnion X S).ι = (i ⊗ₘ 𝟙 K) ≫ b) :
    ∃! l : (B ⊗ K) ⟶ (componentUnion X S).toSSet,
      (i ⊗ₘ 𝟙 K) ≫ l = a ∧ l ≫ (componentUnion X S).ι = b :=
  existsUnique_lift_componentUnion S _
    (surjective_mapπ₀_tensorHom_id i (surjective_mapπ₀_of_nonempty_preconnected i) K) w

theorem hasLiftingProperty_componentUnion_of_surjective_mapπ₀ (S : Set (π₀ X)) (i : A ⟶ B)
    (hi : Function.Surjective (mapπ₀ i)) :
    HasLiftingProperty i (componentUnion X S).ι := by
  refine ⟨fun {a} {b} sq ↦ ?_⟩
  obtain ⟨l, ⟨hl, hr⟩, _⟩ := existsUnique_lift_componentUnion S i hi sq.w
  exact CommSq.HasLift.mk' ⟨l, hl, hr⟩

theorem hasLiftingProperty_componentUnion_all_parameters (S : Set (π₀ X)) (i : A ⟶ B)
    [A.Nonempty] [B.IsPreconnected] (K : SSet.{u}) :
    HasLiftingProperty (i ⊗ₘ 𝟙 K) (componentUnion X S).ι :=
  hasLiftingProperty_componentUnion_of_surjective_mapπ₀ S _
    (surjective_mapπ₀_tensorHom_id i (surjective_mapπ₀_of_nonempty_preconnected i) K)

theorem isPreconnected_nerve_of_orderBot (P : Type u) [Preorder P] [OrderBot P] :
    (nerve P).IsPreconnected := by
  constructor
  intro a b
  induction a using π₀.rec with
  | mk a =>
    induction b using π₀.rec with
    | mk b =>
      obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective a
      obtain ⟨b', rfl⟩ := nerveEquiv.symm.surjective b
      exact (π₀.sound (nerve.edgeMk (homOfLE (bot_le : ⊥ ≤ a')))).symm.trans
        (π₀.sound (nerve.edgeMk (homOfLE (bot_le : ⊥ ≤ b'))))

theorem isPreconnected_stdSimplex (n : ℕ) : (Δ[n] : SSet.{u}).IsPreconnected := by
  let e := stdSimplex.isoNerve.{u} n
  have h := isPreconnected_nerve_of_orderBot (ULift.{u} (Fin (n + 1)))
  constructor
  intro a b
  have he : mapπ₀ e.hom a = mapπ₀ e.hom b := h.allEq _ _
  have ha := congrArg (mapπ₀ e.inv) he
  simpa only [← mapπ₀_comp_apply, Iso.hom_inv_id, mapπ₀_id_apply] using ha

theorem piZero_map_vertex_eq (n : ℕ) (x : X _⦋n⦌) (v w : op ⦋n⦌ ⟶ op ⦋0⦌) :
    π₀.mk (X.map v x) = π₀.mk (X.map w x) := by
  let _ := isPreconnected_stdSimplex.{u} n
  have h : π₀.mk (X := (Δ[n] : SSet.{u})) (stdSimplex.objEquiv.symm v.unop) =
      π₀.mk (X := (Δ[n] : SSet.{u})) (stdSimplex.objEquiv.symm w.unop) := Subsingleton.elim _ _
  exact congrArg (mapπ₀ (yonedaEquiv.symm x)) h

lemma mem_componentUnion_iff_vertex (S : Set (π₀ X)) (n : ℕ) (x : X _⦋n⦌)
    (v : op ⦋n⦌ ⟶ op ⦋0⦌) :
    x ∈ (componentUnion X S).obj (op ⦋n⦌) ↔ π₀.mk (X.map v x) ∈ S :=
  LeanFormalizations.Quasicategories.mem_componentSubcomplex_iff (· ∈ S) x v.unop

theorem injective_mapπ₀_componentUnion_ι (S : Set (π₀ X)) :
    Function.Injective (mapπ₀ (componentUnion X S).ι) :=
  LeanFormalizations.Quasicategories.componentSubcomplex_mapπ₀_injective (· ∈ S)

/-- The connected components of `componentUnion X S` identify canonically with `S ⊆ π₀ X` via
`mapπ₀ (componentUnion X S).ι`, implemented directly as
`LeanFormalizations.Quasicategories.componentSubcomplexComponentsEquiv`. -/
@[expose] def componentUnionPiZeroEquiv (S : Set (π₀ X)) :
    π₀ (componentUnion X S).toSSet ≃ S :=
  LeanFormalizations.Quasicategories.componentSubcomplexComponentsEquiv (X := X) (· ∈ S)

/-- `componentUnionPiZeroEquiv S` agrees definitionally with
`componentSubcomplexComponentsEquiv (· ∈ S)`. -/
lemma componentUnionPiZeroEquiv_eq_componentSubcomplexComponentsEquiv (S : Set (π₀ X)) :
    componentUnionPiZeroEquiv S =
      LeanFormalizations.Quasicategories.componentSubcomplexComponentsEquiv (X := X) (· ∈ S) :=
  rfl

@[simp]
lemma componentUnionPiZeroEquiv_apply_val (S : Set (π₀ X))
    (q : π₀ (componentUnion X S).toSSet) :
    (componentUnionPiZeroEquiv S q).val = mapπ₀ (componentUnion X S).ι q :=
  LeanFormalizations.Quasicategories.componentSubcomplexComponentsEquiv_val (· ∈ S) q

theorem existsUnique_lift_componentUnion_stdSimplex_parameters (S : Set (π₀ X)) (n m : ℕ)
    (i : A ⟶ (Δ[n] : SSet.{u})) [A.Nonempty]
    {a : (A ⊗ (Δ[m] : SSet.{u})) ⟶ (componentUnion X S).toSSet}
    {b : ((Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) ⟶ X}
    (w : a ≫ (componentUnion X S).ι = (i ⊗ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ b) :
    ∃! l : ((Δ[n] : SSet.{u}) ⊗ (Δ[m] : SSet.{u})) ⟶ (componentUnion X S).toSSet,
      (i ⊗ₘ 𝟙 (Δ[m] : SSet.{u})) ≫ l = a ∧ l ≫ (componentUnion X S).ι = b := by
  let _ := isPreconnected_stdSimplex.{u} n
  exact existsUnique_lift_componentUnion_all_parameters S i (Δ[m] : SSet.{u}) w

/-- Every positive-degree boundary `∂Δ[n + 1]` is nonempty. -/
instance nonempty_boundary_succ (n : ℕ) : (∂Δ[n + 1] : SSet.{u}).Nonempty := by
  refine ⟨⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩⟩
  have h := SSet.boundary_obj_eq_univ.{u} 0 (n + 1) (Nat.zero_lt_succ n)
  rw [h]
  trivial

/-- In every positive degree `n + 1`, the boundary inclusion `∂Δ[n + 1] ↪ Δ[n + 1]` tensored with
any simplicial parameter `K` has the left lifting property (with unique lifts) against every
component-union inclusion `(componentUnion X S).ι`. -/
theorem hasLiftingProperty_componentUnion_boundary_succ_parameters (S : Set (π₀ X))
    (n : ℕ) (K : SSet.{u}) :
    HasLiftingProperty ((SSet.boundary (n + 1)).ι ⊗ₘ 𝟙 K) (componentUnion X S).ι := by
  let _ := isPreconnected_stdSimplex.{u} (n + 1)
  exact hasLiftingProperty_componentUnion_all_parameters S (SSet.boundary (n + 1)).ι K

/-- Sharp `n = 0` empty-source obstruction: no morphism from a nonempty `B` to `X` factors through
`componentUnion X ∅`. -/
theorem not_exists_lift_componentUnion_empty (b : B ⟶ X) [B.Nonempty] :
    ¬ ∃ l : B ⟶ (componentUnion X ∅).toSSet, l ≫ (componentUnion X ∅).ι = b := by
  rintro ⟨l, _⟩
  obtain ⟨v⟩ := (inferInstance : B.Nonempty)
  exact (mem_componentUnion_vertex ∅ (l.app _ v).val).1 (l.app _ v).property

/-- Sharp `n = 0` empty-source obstruction: `(⊥ : X.Subcomplex).ι` fails the left lifting property
against `(componentUnion X ∅).ι` whenever `X` is nonempty. -/
theorem not_hasLiftingProperty_bot_componentUnion_empty (X : SSet.{u}) [X.Nonempty] :
    ¬ HasLiftingProperty ((⊥ : X.Subcomplex).ι) (componentUnion X ∅).ι := by
  intro h
  let _ := h
  let a : (⊥ : X.Subcomplex).toSSet ⟶ (componentUnion X ∅).toSSet := default
  let sq : CommSq a ((⊥ : X.Subcomplex).ι) (componentUnion X ∅).ι (𝟙 X) :=
    ⟨Subsingleton.elim _ _⟩
  exact not_exists_lift_componentUnion_empty (𝟙 X) ⟨sq.lift, sq.fac_right⟩

end ComponentUnion

/-! ### Section 3: Robust pulled-back vertex topology and degree-zero restriction -/

section VertexTopology

universe u

variable (T : SmallSimplicialCategory.{u})

/-- The ordinary degree-zero category `T₀` of objects and `0`-simplices of hom spaces of `T`. -/
abbrev vertexCategory : Cat.{u, u} :=
  simplicialEnrichmentVertices.obj T

/-- Underlying object of `T` corresponding to an object of `vertexCategory T`. -/
@[expose] def ofVertex {T : SmallSimplicialCategory.{u}} (x : vertexCategory T) : T := x

/-- Underlying object of `vertexCategory T` corresponding to an object of `ComponentCategory T`. -/
@[expose] def componentToVertex {T : SmallSimplicialCategory.{u}}
    (y : ComponentCategory.{u} T) : vertexCategory T := y

/-- The full, identity-on-objects component functor `q : T₀ ⥤ ComponentCategory.{u} T` sending each
`0`-simplex of a hom space to its connected component, implemented directly as the Book's
`HigherToposTheory.componentProjection T`. -/
@[expose] def vertexToComponentFunctor :
    vertexCategory T ⥤ ComponentCategory.{u} T :=
  componentProjection T

/-- `vertexToComponentFunctor T` agrees definitionally with `HigherToposTheory.componentProjection T`. -/
lemma vertexToComponentFunctor_eq_componentProjection :
    vertexToComponentFunctor T = componentProjection T :=
  rfl

@[simp]
lemma vertexToComponentFunctor_obj (x : vertexCategory T) :
    (vertexToComponentFunctor T).obj x = of (C := T) (ofVertex x) :=
  rfl

@[simp]
lemma vertexToComponentFunctor_map {x y : vertexCategory T} (f : x ⟶ y) :
    (vertexToComponentFunctor T).map f = homMk (C := T) f :=
  rfl

/-- `vertexToComponentFunctor T` is full because every connected component is represented by a
vertex. -/
instance full_vertexToComponentFunctor : (vertexToComponentFunctor T).Full where
  map_surjective {x y} α := homMk_surjective (C := T) (ofVertex x) (ofVertex y) α

/-- Direct image of a sieve on `vertexCategory T` along `vertexToComponentFunctor T`, implemented
directly as Mathlib's `Sieve.functorPushforward (vertexToComponentFunctor T) R`. -/
@[expose] def sieveImage {x : vertexCategory T} (R : Sieve x) :
    Sieve ((vertexToComponentFunctor T).obj x) :=
  Sieve.functorPushforward (vertexToComponentFunctor T) R

/-- `sieveImage T R` agrees definitionally with Mathlib's `Sieve.functorPushforward`. -/
lemma sieveImage_eq_functorPushforward {x : vertexCategory T} (R : Sieve x) :
    sieveImage T R = Sieve.functorPushforward (vertexToComponentFunctor T) R :=
  rfl

/-- Because `vertexToComponentFunctor T` is full and identity on objects, an arrow `β` lies in
`sieveImage T R` if and only if it is the image of some arrow `f` in `R`. -/
lemma mem_sieveImage_iff {x : vertexCategory T} (R : Sieve x)
    {y : ComponentCategory.{u} T} (β : y ⟶ (vertexToComponentFunctor T).obj x) :
    (sieveImage T R).arrows β ↔
      ∃ f : componentToVertex y ⟶ x,
        (vertexToComponentFunctor T).map f = β ∧ R.arrows f := by
  constructor
  · rintro ⟨z, g, h, hg, rfl⟩
    obtain ⟨h', rfl⟩ :=
      (vertexToComponentFunctor T).map_surjective (X := componentToVertex y) (Y := z) h
    exact ⟨h' ≫ g, (vertexToComponentFunctor T).map_comp h' g, R.downward_closed hg h'⟩
  · rintro ⟨f, rfl, hf⟩
    exact ⟨componentToVertex y, f, 𝟙 _, hf, (Category.id_comp _).symm⟩

/-- Preimage (saturated pullback) of a sieve `V` on `ComponentCategory.{u} T` along
`vertexToComponentFunctor T`, implemented directly as Mathlib's
`Sieve.functorPullback (vertexToComponentFunctor T) V`. -/
@[expose] def sievePreimage {x : vertexCategory T}
    (V : Sieve ((vertexToComponentFunctor T).obj x)) : Sieve x :=
  Sieve.functorPullback (vertexToComponentFunctor T) V

/-- `sievePreimage T V` agrees definitionally with Mathlib's `Sieve.functorPullback`. -/
lemma sievePreimage_eq_functorPullback {x : vertexCategory T}
    (V : Sieve ((vertexToComponentFunctor T).obj x)) :
    sievePreimage T V = Sieve.functorPullback (vertexToComponentFunctor T) V :=
  rfl

lemma sieveImage_pullback_sievePreimage {x y : vertexCategory T}
    (V : Sieve ((vertexToComponentFunctor T).obj x)) (a : y ⟶ x) :
    sieveImage T ((sievePreimage T V).pullback a) =
      V.pullback ((vertexToComponentFunctor T).map a) := by
  ext z β
  rw [mem_sieveImage_iff]
  constructor
  · rintro ⟨f, rfl, hf⟩
    change V.arrows ((vertexToComponentFunctor T).map (f ≫ a)) at hf
    rw [(vertexToComponentFunctor T).map_comp] at hf
    exact hf
  · intro hβ
    obtain ⟨f, rfl⟩ :=
      (vertexToComponentFunctor T).map_surjective (X := componentToVertex z) (Y := y) β
    refine ⟨f, rfl, ?_⟩
    show V.arrows ((vertexToComponentFunctor T).map (f ≫ a))
    rw [(vertexToComponentFunctor T).map_comp]
    exact hβ

/-- The robust pulled-back Grothendieck topology `J₀` on `T₀` induced by a Grothendieck topology
`τ` on `ComponentCategory.{u} T`: a sieve `R` on `x` covers iff for every `a : y ⟶ x` in `T₀`,
the component-image `q(a^* R)` lies in `τ (of y)`. -/
@[expose] def robustVertexTopology (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    GrothendieckTopology (vertexCategory T) where
  sieves x := {R | ∀ ⦃y : vertexCategory T⦄ (a : y ⟶ x),
    sieveImage T (R.pullback a) ∈ τ ((vertexToComponentFunctor T).obj y)}
  top_mem' x y a := by
    have htop : sieveImage T ((⊤ : Sieve x).pullback a) = ⊤ := by
      ext z β
      rw [mem_sieveImage_iff]
      simp only [Sieve.top_apply, iff_true]
      obtain ⟨f, rfl⟩ :=
        (vertexToComponentFunctor T).map_surjective (X := componentToVertex z) (Y := y) β
      exact ⟨f, rfl, trivial⟩
    rw [htop]
    exact τ.top_mem _
  pullback_stable' x y R a hR z b := by
    rw [← Sieve.pullback_comp]
    exact hR (b ≫ a)
  transitive' x R hR S hS y a := by
    refine τ.transitive (hR a) (sieveImage T (S.pullback a)) ?_
    intro z β hβ
    obtain ⟨b, rfl, hb⟩ := (mem_sieveImage_iff T (R.pullback a) β).1 hβ
    refine τ.superset_covering ?_ (hS hb (𝟙 (componentToVertex z)))
    intro w γ hγ
    obtain ⟨c, rfl, hc⟩ :=
      (mem_sieveImage_iff T ((S.pullback (b ≫ a)).pullback (𝟙 (componentToVertex z))) γ).1 hγ
    change (S.pullback (b ≫ a)).arrows (c ≫ 𝟙 (componentToVertex z)) at hc
    rw [Category.comp_id] at hc
    rw [Sieve.pullback_apply, mem_sieveImage_iff]
    refine ⟨c ≫ b, (vertexToComponentFunctor T).map_comp c b, ?_⟩
    simpa [Sieve.pullback_apply, Category.assoc] using hc

/-- Exact saturated-sieve theorem: the preimage `q⁻¹(V)` of a sieve `V` on `ComponentCategory T`
covers in `robustVertexTopology T τ` if and only if `V` covers in `τ`. -/
theorem sievePreimage_mem_robustVertexTopology_iff
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {x : vertexCategory T} (V : Sieve ((vertexToComponentFunctor T).obj x)) :
    sievePreimage T V ∈ robustVertexTopology T τ x ↔
      V ∈ τ ((vertexToComponentFunctor T).obj x) := by
  constructor
  · intro h
    have h1 := h (𝟙 x)
    rw [sieveImage_pullback_sievePreimage, (vertexToComponentFunctor T).map_id,
      Sieve.pullback_id] at h1
    exact h1
  · intro hV y a
    rw [sieveImage_pullback_sievePreimage]
    exact τ.pullback_stable ((vertexToComponentFunctor T).map a) hV

/-- If a sieve `R` on `T₀` is saturated along `vertexToComponentFunctor T` (membership of `f`
depends only on `homMk f`), then `R = sievePreimage T (sieveImage T R)` and hence `R` covers in
`robustVertexTopology T τ` iff `sieveImage T R` covers in `τ`. -/
theorem mem_robustVertexTopology_iff_sieveImage_mem_of_saturated
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {x : vertexCategory T} (R : Sieve x)
    (hsat : ∀ ⦃y : vertexCategory T⦄ (f g : y ⟶ x),
      (vertexToComponentFunctor T).map f = (vertexToComponentFunctor T).map g →
        (R.arrows f ↔ R.arrows g)) :
    R ∈ robustVertexTopology T τ x ↔
      sieveImage T R ∈ τ ((vertexToComponentFunctor T).obj x) := by
  have heq : R = sievePreimage T (sieveImage T R) := by
    ext y f
    change R.arrows f ↔ (sieveImage T R).arrows ((vertexToComponentFunctor T).map f)
    rw [mem_sieveImage_iff]
    constructor
    · intro hf
      exact ⟨f, rfl, hf⟩
    · rintro ⟨g, hfg, hg⟩
      exact (hsat f g hfg.symm).2 hg
  conv_lhs => rw [heq]
  exact sievePreimage_mem_robustVertexTopology_iff T τ (sieveImage T R)

/-- Explicit counit simplicial functor `discreteSimplicialEnrichment.obj (vertexCategory T) ⟶ T`
sending each `0`-simplex `f : (x ⟶[SSet.{u}] y) _⦋0⦌` in degree `d` to its constant degenerate
`d`-simplex. -/
@[expose] def vertexEnrichmentCounit :
    discreteSimplicialEnrichment.obj (vertexCategory T) ⟶ T where
  obj x := ofVertex x
  map x y :=
    { app d := ↾fun f ↦
        (ofVertex x ⟶[SSet.{u}] ofVertex y).map (SimplexCategory.isTerminalZero.op.to d) f
      naturality d e α := by
        apply ConcreteCategory.hom_ext
        intro f
        change (ofVertex x ⟶[SSet.{u}] ofVertex y).map (SimplexCategory.isTerminalZero.op.to e)
            ((x ⟶[SSet.{u}] y).map α f) =
          (ofVertex x ⟶[SSet.{u}] ofVertex y).map α
            ((ofVertex x ⟶[SSet.{u}] ofVertex y).map (SimplexCategory.isTerminalZero.op.to d) f)
        rw [discreteSimplicialHom_restrict (C := vertexCategory T) (x := x) (y := y) α f,
          ← Functor.map_comp_apply]
        exact congrArg (fun k ↦ (ofVertex x ⟶[SSet.{u}] ofVertex y).map k f)
          (Subsingleton.elim _ _) }
  map_id x := by
    ext d : 2
    ext s
    exact ((eId SSet.{u} (ofVertex x)).naturality_apply
      (SimplexCategory.isTerminalZero.op.to d) PUnit.unit).symm
  map_comp x y z := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    exact ((eComp SSet.{u} (ofVertex x) (ofVertex y) (ofVertex z)).naturality_apply
      (SimplexCategory.isTerminalZero.op.to d) ⟨f, g⟩).symm

@[simp]
lemma vertexEnrichmentCounit_obj (x : discreteSimplicialEnrichment.obj (vertexCategory T)) :
    (vertexEnrichmentCounit T).obj x = ofVertex x :=
  rfl

@[simp]
lemma vertexEnrichmentCounit_map_app {x y : vertexCategory T}
    (d : SimplexCategoryᵒᵖ) (f : x ⟶ y) :
    ((vertexEnrichmentCounit T).map x y).app d f =
      (ofVertex x ⟶[SSet.{u}] ofVertex y).map (SimplexCategory.isTerminalZero.op.to d) f :=
  rfl

/-- Action of a degree-zero morphism `f : y ⟶ x` in `T₀` on an enriched presheaf `F`, defined by
applying `F.presheaf.action y x` along the constant degenerate simplices of `f`. -/
@[expose] def degreeZeroActionMap (F : SimplicialPresheafDiagram T)
    {x y : vertexCategory T} (f : y ⟶ x) :
    F.presheaf.value (ofVertex x) ⟶ F.presheaf.value (ofVertex y) where
  app d := ↾fun v ↦
    (F.presheaf.action (ofVertex y) (ofVertex x)).app d
      ⟨(ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d) f, v⟩
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    intro v
    have h := (F.presheaf.action (ofVertex y) (ofVertex x)).naturality_apply α
      ⟨(ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d) f, v⟩
    change (F.presheaf.action (ofVertex y) (ofVertex x)).app e
        ⟨((ofVertex y ⟶[SSet.{u}] ofVertex x).map α)
          (((ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d)) f),
          (F.presheaf.value (ofVertex x)).map α v⟩ =
      (F.presheaf.value (ofVertex y)).map α
        ((F.presheaf.action (ofVertex y) (ofVertex x)).app d
          ⟨(ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d) f, v⟩)
      at h
    have hcomp :
        ((ofVertex y ⟶[SSet.{u}] ofVertex x).map α)
          (((ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d)) f) =
        (ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to e) f := by
      rw [← Functor.map_comp_apply]
      exact congrArg (fun k ↦ (ofVertex y ⟶[SSet.{u}] ofVertex x).map k f) (Subsingleton.elim _ _)
    rw [hcomp] at h
    exact h

set_option maxHeartbeats 900000 in
/-- The degree-zero restriction functor `U : SimplicialPresheafDiagram T ⥤ (T₀ᵒᵖ ⥤ SSet.{u})`
retaining the original simplicial-set values and restricting the enriched action along degree-zero
morphisms. -/
@[expose] def degreeZeroRestriction :
    SimplicialPresheafDiagram T ⥤ ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) where
  obj F :=
    { obj := fun x ↦ F.presheaf.value (ofVertex x.unop)
      map := fun f ↦ degreeZeroActionMap T F f.unop
      map_id := fun x ↦ by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro v
        have hid := ((eId SSet.{u} (ofVertex x.unop)).naturality_apply
          (SimplexCategory.isTerminalZero.op.to d) PUnit.unit).symm
        change (F.presheaf.action (ofVertex x.unop) (ofVertex x.unop)).app d
          ⟨(ofVertex x.unop ⟶[SSet.{u}] ofVertex x.unop).map
            (SimplexCategory.isTerminalZero.op.to d)
            ((eId SSet.{u} (ofVertex x.unop)).app (op ⦋0⦌) PUnit.unit), v⟩ = v
        rw [hid]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (F.presheaf.action_id (ofVertex x.unop)) d) v
      map_comp := fun {x y z} f g ↦ by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro v
        have hcomp := ((eComp SSet.{u} (ofVertex z.unop) (ofVertex y.unop)
          (ofVertex x.unop)).naturality_apply
            (SimplexCategory.isTerminalZero.op.to d) ⟨g.unop, f.unop⟩).symm
        change (F.presheaf.action (ofVertex z.unop) (ofVertex x.unop)).app d
          ⟨(ofVertex z.unop ⟶[SSet.{u}] ofVertex x.unop).map
            (SimplexCategory.isTerminalZero.op.to d)
            ((eComp SSet.{u} (ofVertex z.unop) (ofVertex y.unop) (ofVertex x.unop)).app
              (op ⦋0⦌) ⟨g.unop, f.unop⟩), v⟩ = _
        rw [hcomp]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (F.presheaf.action_comp (ofVertex z.unop) (ofVertex y.unop) (ofVertex x.unop)) d)
          ⟨(ofVertex z.unop ⟶[SSet.{u}] ofVertex y.unop).map
              (SimplexCategory.isTerminalZero.op.to d) g.unop,
           (ofVertex y.unop ⟶[SSet.{u}] ofVertex x.unop).map
              (SimplexCategory.isTerminalZero.op.to d) f.unop, v⟩ }
  map a :=
    { app := fun x ↦ SimplicialPresheafDiagram.component a (ofVertex x.unop)
      naturality := fun x y f ↦ by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro v
        have hnat := SimplicialPresheaf.Transformation.action_naturality a
          (ofVertex y.unop) (ofVertex x.unop)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hnat d)
          ⟨(ofVertex y.unop ⟶[SSet.{u}] ofVertex x.unop).map
            (SimplexCategory.isTerminalZero.op.to d) f.unop, v⟩ }
  map_id F := by
    apply NatTrans.ext
    funext x
    exact SimplicialPresheafDiagram.component_id F (ofVertex x.unop)
  map_comp a b := by
    apply NatTrans.ext
    funext x
    exact SimplicialPresheafDiagram.component_comp a b (ofVertex x.unop)

@[simp]
lemma degreeZeroRestriction_obj_obj (F : SimplicialPresheafDiagram T) (x : (vertexCategory T)ᵒᵖ) :
    ((degreeZeroRestriction T).obj F).obj x = F.presheaf.value (ofVertex x.unop) :=
  rfl

@[simp]
lemma degreeZeroRestriction_map_app {F G : SimplicialPresheafDiagram T} (a : F ⟶ G)
    (x : (vertexCategory T)ᵒᵖ) :
    ((degreeZeroRestriction T).map a).app x =
      SimplicialPresheafDiagram.component a (ofVertex x.unop) :=
  rfl

/-- On a degree-zero morphism `f : y ⟶ x` in `T₀`, `degreeZeroRestriction` applies the original
enriched action along the constant degenerate simplices of `f`. -/
lemma degreeZeroRestriction_obj_map_app (F : SimplicialPresheafDiagram T)
    {x y : (vertexCategory T)ᵒᵖ} (f : x ⟶ y) (d : SimplexCategoryᵒᵖ)
    (v : (F.presheaf.value (ofVertex x.unop)).obj d) :
    (((degreeZeroRestriction T).obj F).map f).app d v =
      (F.presheaf.action (ofVertex y.unop) (ofVertex x.unop)).app d
        ⟨(ofVertex y.unop ⟶[SSet.{u}] ofVertex x.unop).map
          (SimplexCategory.isTerminalZero.op.to d) f.unop, v⟩ :=
  rfl

/-- Evaluation of `degreeZeroRestriction T` at `op x` is naturally isomorphic to
`SimplicialPresheafDiagram.valueFunctor x`. -/
@[expose] def degreeZeroRestrictionEvalIso (x : vertexCategory T) :
    degreeZeroRestriction T ⋙ (CategoryTheory.evaluation _ _).obj (op x) ≅
      SimplicialPresheafDiagram.valueFunctor (ofVertex x) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)

/-- `degreeZeroRestriction T` preserves all `u`-small colimits (in particular filtered colimits
and pushouts). -/
instance preservesColimitsOfSize_degreeZeroRestriction :
    PreservesColimitsOfSize.{u, u} (degreeZeroRestriction T) where
  preservesColimitsOfShape := {
    preservesColimit := fun {K} ↦ {
      preserves := fun {c} hc ↦ by
        refine ⟨evaluationJointlyReflectsColimits _ fun x ↦ ?_⟩
        have _ : PreservesColimit K
            (SimplicialPresheafDiagram.valueFunctor (ofVertex x.unop)) :=
          inferInstance
        have _ : PreservesColimit K
            (degreeZeroRestriction T ⋙ (CategoryTheory.evaluation _ _).obj x) :=
          preservesColimit_of_natIso K (degreeZeroRestrictionEvalIso T x.unop).symm
        exact isColimitOfPreserves
          (degreeZeroRestriction T ⋙ (CategoryTheory.evaluation _ _).obj x) hc
    }
  }

end VertexTopology

/-! ### Section 4: Enriched local weak equivalences, strict boundary lifting, and local projective model structure -/

section LocalProjectiveModel

universe u

attribute [local instance] simplicialSelfEnrichedOrdinary

variable (T : SmallSimplicialCategory.{u})

/-- The class of enriched local weak equivalences (`π_*`-equivalences) on
`SimplicialPresheafDiagram T`, defined as the inverse image of the ordinary local equivalences for
`robustVertexTopology T τ` along `degreeZeroRestriction T`. -/
@[expose] def enrichedLocalWeakEquivalences
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    MorphismProperty (SimplicialPresheafDiagram T) :=
  (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).inverseImage
    (degreeZeroRestriction T)

/-- Every projective (objectwise geometric) weak equivalence of enriched presheaves is an enriched
local weak equivalence. -/
theorem projectiveWeakEquivalences_le_enrichedLocalWeakEquivalences
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    SimplicialPresheafDiagram.projectiveWeakEquivalences T ≤
      enrichedLocalWeakEquivalences T τ := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  intro F G a ha
  apply LocalModelStructure.diagramWeakEquivalences_le_localEquivalences
    (robustVertexTopology T τ)
  intro x
  rw [degreeZeroRestriction_map_app]
  exact ha x.unop

/-- For a projective fibration `p : E ⟶ D` between projectively fibrant enriched presheaves,
`enrichedLocalWeakEquivalences T τ p` is equivalent to local strict simplicial boundary lifting
over `robustVertexTopology T τ`. -/
theorem enrichedLocalWeakEquivalences_iff_hasLocalSimplicialLifts
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {E D : SimplicialPresheafDiagram T} (p : E ⟶ D)
    (hE : ∀ x : T, (E.presheaf.value x).KanComplex)
    (hD : ∀ x : T, (D.presheaf.value x).KanComplex)
    (hp : SimplicialPresheafDiagram.projectiveFibrations T p) :
    enrichedLocalWeakEquivalences T τ p ↔
      LocalModelStructure.HasLocalSimplicialLifts (robustVertexTopology T τ)
        ((degreeZeroRestriction T).map p) := by
  refine LocalModelStructure.isLocalEquivalence_iff_hasLocalSimplicialLifts
    (robustVertexTopology T τ) ((degreeZeroRestriction T).map p)
    (fun x ↦ hE x.unop) (fun x ↦ hD x.unop) (fun x ↦ ?_)
  rw [degreeZeroRestriction_map_app]
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 (hp x.unop)

/-- Along an edge `e : (ofVertex y ⟶[SSet.{u}] ofVertex x).Edge f g` in a hom simplicial set,
the enriched actions of `E` and `D` induce an edge in
`relativeBoundaryTarget (∂Δ[n].ι) (component p (ofVertex y))` connecting the classifying vertices
of the boundary squares restricted along `f` and `g`. -/
private lemma exists_edge_relativeBoundarySquareVertex
    {E D : SimplicialPresheafDiagram T} (p : E ⟶ D) {x y : vertexCategory T} {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ E.presheaf.value (ofVertex x)}
    {v : (Δ[n] : SSet.{u}) ⟶ D.presheaf.value (ofVertex x)}
    (hsq : (SSet.boundary n).ι ≫ v = u ≫ SimplicialPresheafDiagram.component p (ofVertex x))
    {f g : y ⟶ x}
    (e : (ofVertex y ⟶[SSet.{u}] ofVertex x).Edge f g) :
    have hf : (SSet.boundary n).ι ≫ (v ≫ ((degreeZeroRestriction T).obj D).map f.op) =
        (u ≫ ((degreeZeroRestriction T).obj E).map f.op) ≫
          SimplicialPresheafDiagram.component p (ofVertex y) := by
      rw [← Category.assoc, hsq, Category.assoc]
      have hnat := ((degreeZeroRestriction T).map p).naturality f.op
      rw [degreeZeroRestriction_map_app, degreeZeroRestriction_map_app] at hnat
      rw [← hnat, Category.assoc]
    have hg : (SSet.boundary n).ι ≫ (v ≫ ((degreeZeroRestriction T).obj D).map g.op) =
        (u ≫ ((degreeZeroRestriction T).obj E).map g.op) ≫
          SimplicialPresheafDiagram.component p (ofVertex y) := by
      rw [← Category.assoc, hsq, Category.assoc]
      have hnat := ((degreeZeroRestriction T).map p).naturality g.op
      rw [degreeZeroRestriction_map_app, degreeZeroRestriction_map_app] at hnat
      rw [← hnat, Category.assoc]
    Nonempty ((relativeBoundaryTarget (SSet.boundary n).ι
      (SimplicialPresheafDiagram.component p (ofVertex y))).Edge
        (relativeBoundarySquareVertex (SSet.boundary n).ι
          (SimplicialPresheafDiagram.component p (ofVertex y)) hf.symm)
        (relativeBoundarySquareVertex (SSet.boundary n).ι
          (SimplicialPresheafDiagram.component p (ofVertex y)) hg.symm)) := by
  intro hf hg
  let emor : (Δ[1] : SSet.{u}) ⟶ (ofVertex y ⟶[SSet.{u}] ofVertex x) :=
    SSet.yonedaEquiv.symm e.edge
  let αu : (Δ[1] : SSet.{u}) ⊗ (∂Δ[n] : SSet.{u}) ⟶ E.presheaf.value (ofVertex y) :=
    (emor ⊗ₘ u) ≫ E.presheaf.action (ofVertex y) (ofVertex x)
  let αv : (Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u}) ⟶ D.presheaf.value (ofVertex y) :=
    (emor ⊗ₘ v) ≫ D.presheaf.action (ofVertex y) (ofVertex x)
  let cu : (Δ[1] : SSet.{u}) ⟶ (ihom (∂Δ[n] : SSet.{u})).obj (E.presheaf.value (ofVertex y)) :=
    MonoidalClosed.curry ((β_ _ _).hom ≫ αu)
  let cv : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[n] : SSet.{u})).obj (D.presheaf.value (ofVertex y)) :=
    MonoidalClosed.curry ((β_ _ _).hom ≫ αv)
  have hcomm : cu ≫ (ihom (∂Δ[n] : SSet.{u})).map
        (SimplicialPresheafDiagram.component p (ofVertex y)) =
      cv ≫ (pre (SSet.boundary n).ι).app (D.presheaf.value (ofVertex y)) := by
    apply ((ihom.adjunction (∂Δ[n] : SSet.{u})).homEquiv _ _).symm.injective
    change MonoidalClosed.uncurry (cu ≫ _) = MonoidalClosed.uncurry (cv ≫ _)
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, t⟩
    change ((SimplicialPresheafDiagram.component p (ofVertex y)).app d
        ((E.presheaf.action (ofVertex y) (ofVertex x)).app d ⟨emor.app d t, u.app d a⟩)) =
      (D.presheaf.action (ofVertex y) (ofVertex x)).app d
        ⟨emor.app d t, v.app d ((SSet.boundary n).ι.app d a)⟩
    have hnat := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (SimplicialPresheaf.Transformation.action_naturality p (ofVertex y) (ofVertex x)) d)
      ⟨emor.app d t, u.app d a⟩
    have hsqd := ConcreteCategory.congr_hom (NatTrans.congr_app hsq d) a
    change (SimplicialPresheafDiagram.component p (ofVertex y)).app d
        ((E.presheaf.action (ofVertex y) (ofVertex x)).app d ⟨emor.app d t, u.app d a⟩) =
      (D.presheaf.action (ofVertex y) (ofVertex x)).app d
        ⟨emor.app d t, (SimplicialPresheafDiagram.component p (ofVertex x)).app d (u.app d a)⟩
      at hnat
    change v.app d ((SSet.boundary n).ι.app d a) =
      (SimplicialPresheafDiagram.component p (ofVertex x)).app d (u.app d a) at hsqd
    rw [hsqd]
    exact hnat
  let γ : (Δ[1] : SSet.{u}) ⟶
      relativeBoundaryTarget (SSet.boundary n).ι
        (SimplicialPresheafDiagram.component p (ofVertex y)) :=
    pullback.lift cu cv hcomm
  have hface_eq (j : Fin 2) (k : y ⟶ x)
      (hk : (ofVertex y ⟶[SSet.{u}] ofVertex x).δ j e.edge = k)
      (hk_sq : (SSet.boundary n).ι ≫ (v ≫ ((degreeZeroRestriction T).obj D).map k.op) =
        (u ≫ ((degreeZeroRestriction T).obj E).map k.op) ≫
          SimplicialPresheafDiagram.component p (ofVertex y)) :
      (relativeBoundaryTarget (SSet.boundary n).ι
        (SimplicialPresheafDiagram.component p (ofVertex y))).δ j (SSet.yonedaEquiv γ) =
        relativeBoundarySquareVertex (SSet.boundary n).ι
          (SimplicialPresheafDiagram.component p (ofVertex y)) hk_sq.symm := by
    have hδ : SSet.stdSimplex.δ j ≫ γ =
        (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
          CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫
        relativeBoundarySquarePoint (SSet.boundary n).ι
          (SimplicialPresheafDiagram.component p (ofVertex y)) hk_sq.symm := by
      have hemor_app : ∀ (d : SimplexCategoryᵒᵖ) (t : (Δ[0] : SSet.{u}).obj d),
          (SSet.stdSimplex.δ j ≫ emor).app d t =
            (ofVertex y ⟶[SSet.{u}] ofVertex x).map (SimplexCategory.isTerminalZero.op.to d) k := by
        intro d t
        have hcomp : SSet.stdSimplex.δ j ≫ emor = SSet.yonedaEquiv.symm k := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply, hk]
          exact (SSet.yonedaEquiv.apply_symm_apply k).symm
        rw [hcomp]
        have hconst : SSet.yonedaEquiv.symm k = SSet.const k := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv_const]
        rw [hconst]
        rfl
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, relativeBoundarySquarePoint_fst]
        apply ((ihom.adjunction (∂Δ[n] : SSet.{u})).homEquiv _ _).symm.injective
        change MonoidalClosed.uncurry (SSet.stdSimplex.δ j ≫ cu) =
          MonoidalClosed.uncurry (_ ≫ curry' (u ≫ ((degreeZeroRestriction T).obj E).map k.op))
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_natural_left, curry', MonoidalClosed.uncurry_curry]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨a, t⟩
        change (E.presheaf.action (ofVertex y) (ofVertex x)).app d
            ⟨(SSet.stdSimplex.δ j ≫ emor).app d t, u.app d a⟩ =
          (((degreeZeroRestriction T).obj E).map k.op).app d (u.app d a)
        rw [hemor_app d t, degreeZeroRestriction_obj_map_app]
        rfl
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, relativeBoundarySquarePoint_snd]
        apply ((ihom.adjunction (Δ[n] : SSet.{u})).homEquiv _ _).symm.injective
        change MonoidalClosed.uncurry (SSet.stdSimplex.δ j ≫ cv) =
          MonoidalClosed.uncurry (_ ≫ curry' (v ≫ ((degreeZeroRestriction T).obj D).map k.op))
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_natural_left, curry', MonoidalClosed.uncurry_curry]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨a, t⟩
        change (D.presheaf.action (ofVertex y) (ofVertex x)).app d
            ⟨(SSet.stdSimplex.δ j ≫ emor).app d t, v.app d a⟩ =
          (((degreeZeroRestriction T).obj D).map k.op).app d (v.app d a)
        rw [hemor_app d t, degreeZeroRestriction_obj_map_app]
        rfl
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hδ]
    rfl
  exact ⟨Edge.mk (SSet.yonedaEquiv γ) (hface_eq 1 f e.src_eq hf) (hface_eq 0 g e.tgt_eq hg)⟩

/-- Saturation of `strictLiftSieve`: for a projective fibration `p : E ⟶ D`, whether a boundary
square restricted along `f : y ⟶ x` in `T₀` admits a strict lift depends only on the connected
component `homMk f` of `f`. -/
theorem hasStrictLift_iff_of_homMk_eq {E D : SimplicialPresheafDiagram T} (p : E ⟶ D)
    (hp : SimplicialPresheafDiagram.projectiveFibrations T p)
    {x y : vertexCategory T} {n : ℕ}
    {u : (∂Δ[n] : SSet.{u}) ⟶ E.presheaf.value (ofVertex x)}
    {v : (Δ[n] : SSet.{u}) ⟶ D.presheaf.value (ofVertex x)}
    (hsq : (SSet.boundary n).ι ≫ v = u ≫ SimplicialPresheafDiagram.component p (ofVertex x))
    (f g : y ⟶ x) (hfg : (vertexToComponentFunctor T).map f = (vertexToComponentFunctor T).map g) :
    LocalModelStructure.HasStrictLift (SimplicialPresheafDiagram.component p (ofVertex y))
        (u ≫ ((degreeZeroRestriction T).obj E).map f.op)
        (v ≫ ((degreeZeroRestriction T).obj D).map f.op) ↔
      LocalModelStructure.HasStrictLift (SimplicialPresheafDiagram.component p (ofVertex y))
        (u ≫ ((degreeZeroRestriction T).obj E).map g.op)
        (v ≫ ((degreeZeroRestriction T).obj D).map g.op) := by
  let _ : Fibration (SimplicialPresheafDiagram.component p (ofVertex y)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (hp (ofVertex y))
  have hrel : Relation.EqvGen (π₀Rel (X := (ofVertex y ⟶[SSet.{u}] ofVertex x))) f g :=
    (π₀.mk_eq_mk_iff f g).1 hfg
  clear hfg
  induction hrel with
  | rel a b h =>
      obtain ⟨e⟩ := h
      have ha : (SSet.boundary n).ι ≫ (v ≫ ((degreeZeroRestriction T).obj D).map a.op) =
          (u ≫ ((degreeZeroRestriction T).obj E).map a.op) ≫
            SimplicialPresheafDiagram.component p (ofVertex y) := by
        rw [← Category.assoc, hsq, Category.assoc]
        have hnat := ((degreeZeroRestriction T).map p).naturality a.op
        rw [degreeZeroRestriction_map_app, degreeZeroRestriction_map_app] at hnat
        rw [← hnat, Category.assoc]
      have hb : (SSet.boundary n).ι ≫ (v ≫ ((degreeZeroRestriction T).obj D).map b.op) =
          (u ≫ ((degreeZeroRestriction T).obj E).map b.op) ≫
            SimplicialPresheafDiagram.component p (ofVertex y) := by
        rw [← Category.assoc, hsq, Category.assoc]
        have hnat := ((degreeZeroRestriction T).map p).naturality b.op
        rw [degreeZeroRestriction_map_app, degreeZeroRestriction_map_app] at hnat
        rw [← hnat, Category.assoc]
      rw [hasStrictLift_iff_mem_range_mapπ₀_relativeBoundaryComparison _ ha,
        hasStrictLift_iff_mem_range_mapπ₀_relativeBoundaryComparison _ hb]
      obtain ⟨e'⟩ := exists_edge_relativeBoundarySquareVertex T p hsq e
      rw [π₀.sound e']
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Component-topology strict boundary-lifting criterion** (cf. Toën–Vezzosi, *HAG I*, §3.3,
narrowed here to projective fibrations between projectively fibrant enriched presheaves): for a
projective fibration `p : E ⟶ D` between projectively fibrant enriched presheaves on `(T, τ)`,
`p` is an enriched local weak equivalence if and only if for every `x : T`, `n : ℕ`, and boundary
square `(u, v)` at `x`, the component-image sieve of strict lifts belongs to `τ (of x)`. -/
theorem enrichedLocalWeakEquivalences_iff_sieveImage_mem
    (τ : GrothendieckTopology (ComponentCategory.{u} T))
    {E D : SimplicialPresheafDiagram T} (p : E ⟶ D)
    (hE : ∀ x : T, (E.presheaf.value x).KanComplex)
    (hD : ∀ x : T, (D.presheaf.value x).KanComplex)
    (hp : SimplicialPresheafDiagram.projectiveFibrations T p) :
    enrichedLocalWeakEquivalences T τ p ↔
      ∀ (x : vertexCategory T) (n : ℕ)
        (u : (∂Δ[n] : SSet.{u}) ⟶ E.presheaf.value (ofVertex x))
        (v : (Δ[n] : SSet.{u}) ⟶ D.presheaf.value (ofVertex x)),
        (SSet.boundary n).ι ≫ v = u ≫ SimplicialPresheafDiagram.component p (ofVertex x) →
          sieveImage T (LocalModelStructure.strictLiftSieve
            ((degreeZeroRestriction T).map p) u v) ∈ τ ((vertexToComponentFunctor T).obj x) := by
  rw [enrichedLocalWeakEquivalences_iff_hasLocalSimplicialLifts T τ p hE hD hp]
  refine forall_congr' fun x ↦ forall_congr' fun n ↦ forall_congr' fun u ↦ forall_congr' fun v ↦
    imp_congr_right fun hsq ↦ ?_
  have hsq' : (SSet.boundary n).ι ≫ v = u ≫ SimplicialPresheafDiagram.component p (ofVertex x) := by
    simpa [degreeZeroRestriction_map_app] using hsq
  exact mem_robustVertexTopology_iff_sieveImage_mem_of_saturated T τ _ fun y f g hfg ↦ by
    simpa [LocalModelStructure.strictLiftSieve, degreeZeroRestriction_map_app] using
      hasStrictLift_iff_of_homMk_eq T p hp hsq' f g hfg

/-- The degree-zero restriction functor on `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)`
obtained via `simplicialPresheafDiagramEquiv T`. -/
@[expose] def diagramDegreeZeroRestriction :
    SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ) ⥤
      ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) :=
  (simplicialPresheafDiagramEquiv T).inverse ⋙ degreeZeroRestriction T

/-- Enriched local weak equivalences on `SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)`. -/
@[expose] def diagramLocalWeakEquivalences
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    MorphismProperty (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
  (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).inverseImage
    (diagramDegreeZeroRestriction T)

instance preservesColimitsOfSize_diagramDegreeZeroRestriction :
    PreservesColimitsOfSize.{u, u} (diagramDegreeZeroRestriction T) where
  preservesColimitsOfShape := {
    preservesColimit := fun {_} ↦ {
      preserves := fun {_} hc ↦
        ⟨isColimitOfPreserves (degreeZeroRestriction T)
          (isColimitOfPreserves (simplicialPresheafDiagramEquiv T).inverse hc)⟩
    }
  }

/-- **Perfection of enriched local weak equivalences on `SimplicialDiagramCategory`** (via HTT
Corollary A.2.6.14, `IsPerfectMorphismClass.inverseImage`, and perfection of ordinary local
equivalences). -/
theorem isPerfectMorphismClass_diagramLocalWeakEquivalences
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    IsPerfectMorphismClass.{u} (diagramLocalWeakEquivalences T τ) := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  obtain ⟨_, hlocD, _, _, _, _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Tᵒᵖ)
  let _ : IsLocallyPresentable.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
    hlocD
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨_, _, _, _, _, _, _, _, hlocO, _, _⟩ :=
    exists_injectiveDiagramModelCategory (vertexCategory T)ᵒᵖ SSet.{u}
      SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
      hI SSet.modelCategoryQuillen.fibrations_eq.symm
  let _ : IsLocallyPresentable.{u} ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) := hlocO
  exact (LocalModelStructure.isPerfectMorphismClass_localEquivalences
    (robustVertexTopology T τ)).inverseImage (diagramDegreeZeroRestriction T)

/-- **Existence of the left-proper combinatorial enriched local projective model structure on
`SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)`** (constructed via inverse-image
perfection HTT A.2.6.14 and HTT Proposition A.2.6.15; identifying this model structure with the
hypercover localization of Toën–Vezzosi, *HAG I*, §3.4, and the equivalence with hypercomplete
sheaves remain open). -/
theorem exists_simplicialDiagramLocalProjectiveModel
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    letI := kanQuillenModelCategory.{u}
    letI := simplicialSelfEnrichedOrdinary.{u}
    ∃ M : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)), letI := M
      IsLeftProper (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) ∧
      IsCombinatorialModelCategory.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) ∧
      cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        @EnrichedFunctorCategory.projectiveCofibrations SSet.{u} _ _
          (EnrichedCat.of SSet.{u} Tᵒᵖ) _ SSet.{u} _ simplicialSelfEnrichedOrdinary.{u} _ ∧
      weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        diagramLocalWeakEquivalences T τ ∧
      fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) =
        (@EnrichedFunctorCategory.projectiveCofibrations SSet.{u} _ _
          (EnrichedCat.of SSet.{u} Tᵒᵖ) _ SSet.{u} _ simplicialSelfEnrichedOrdinary.{u} _ ⊓
            diagramLocalWeakEquivalences T τ).rlp := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  obtain ⟨Mproj, hlocD, hcProj, hwProj, _, hcGen, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Tᵒᵖ)
  let _ : IsLocallyPresentable.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
    hlocD
  let I : MorphismProperty (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
    EnrichedFunctorCategory.evaluationGenerators
      (fun x ↦ simplicialEnrichedTensors.freeEvaluation x) SSet.modelCategoryQuillen.I
  have hIrlp_SSet : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  have hV : ∀ K : SSet.{u}, IsCofibrant K := fun K ↦ by
    rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
    exact (initialIsInitial (C := SSet.{u})).mono_from (initial.to K)
  have hProjLeInj :
      EnrichedFunctorCategory.projectiveCofibrations
        (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} Tᵒᵖ) (A := SSet.{u}) ≤
      EnrichedFunctorCategory.injectiveCofibrations :=
    EnrichedFunctorCategory.projectiveCofibrations_le_injectiveCofibrations
      simplicialEnrichedTensors simplicialEnrichedCotensors hV
      simplicialEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I hIrlp_SSet
  have hWeakEq : weakSaturation.{u} I = EnrichedFunctorCategory.projectiveCofibrations :=
    hcGen.symm.trans hcProj
  have hMonoU : ∀ ⦃X Y : SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)⦄ (i : X ⟶ Y),
      weakSaturation.{u} I i → Mono ((diagramDegreeZeroRestriction T).map i) := by
    intro X Y i hi
    rw [hWeakEq] at hi
    have hinj := hProjLeInj i hi
    have _ : ∀ x : (vertexCategory T)ᵒᵖ,
        Mono (((diagramDegreeZeroRestriction T).map i).app x) := by
      intro x
      change Mono (SimplicialPresheafDiagram.component
        ((simplicialDiagramToPresheaf T).map i) (ofVertex x.unop))
      rw [simplicialDiagramToPresheaf_map_component]
      have hcof : cofibrations SSet.{u}
          (EnrichedFunctorCategory.component i (op (ofVertex x.unop))) :=
        hinj (op (ofVertex x.unop))
      rwa [SSet.modelCategoryQuillen.cofibrations_eq] at hcof
    exact NatTrans.mono_of_mono_app _
  have hIpush : I ≤ preservesWeakEquivalencesAfterPushout (diagramLocalWeakEquivalences T τ) := by
    intro X Y k hk X' Y' X'' Y'' a b i g g' i' sq₁ sq₂ hg
    have hi : weakSaturation.{u} I i :=
      (weakSaturation.{u} I).of_isPushout sq₁.flip (le_weakSaturation I k hk)
    exact LocalModelStructure.localEquivalencesPushoutStable (robustVertexTopology T τ)
      (sq₂.map (diagramDegreeZeroRestriction T)) (hMonoU i hi) hg
  have hIR : I.rlp ≤ diagramLocalWeakEquivalences T τ := by
    let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := Mproj
    intro X Y p hp
    have hp' : trivialFibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) p := by
      rw [← cofibrations_rlp, hcGen, rlp_weakSaturation]
      exact hp
    have hw : EnrichedFunctorCategory.diagramWeakEquivalences p := hwProj ▸ hp'.2
    apply LocalModelStructure.diagramWeakEquivalences_le_localEquivalences
      (robustVertexTopology T τ)
    intro x
    change simplicialGeometricWeakEquivalences
      (SimplicialPresheafDiagram.component ((simplicialDiagramToPresheaf T).map p) (ofVertex x.unop))
    rw [simplicialDiagramToPresheaf_map_component]
    exact hw (op (ofVertex x.unop))
  obtain ⟨M, hLP, hc, hw, hf, J, _, hJ⟩ :=
    exists_leftProper_combinatorialModelCategory_of_perfect
      (diagramLocalWeakEquivalences T τ) I
      (isPerfectMorphismClass_diagramLocalWeakEquivalences T τ) hIpush hIR
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  refine ⟨M, hLP, ⟨hlocD, ⟨I, inferInstance, hc⟩, ⟨J, inferInstance, hJ⟩⟩,
    hc.trans hWeakEq, hw, ?_⟩
  rw [hf, hWeakEq]

/-- Transport of `IsLocallyPresentable.{u}` along an equivalence of categories. -/
private theorem isLocallyPresentable_of_equivalence {C D : Type*} [Category.{u} C] [Category.{u} D]
    (e : C ≌ D) [IsLocallyPresentable.{u} D] :
    IsLocallyPresentable.{u} C := by
  obtain ⟨κ, hκ, hD⟩ := IsLocallyPresentable.exists_cardinal.{u} D
  let _ : Fact κ.IsRegular := hκ
  let _ : IsCardinalLocallyPresentable D κ := hD
  have _ : HasColimitsOfSize.{u, u} C := Adjunction.has_colimits_of_equivalence e.functor
  obtain ⟨P, hPsmall, hPgen⟩ := HasCardinalFilteredGenerator.exists_small_generator D κ
  let _ : ObjectProperty.Small.{u} P := hPsmall
  let Q : ObjectProperty C := ObjectProperty.ofObj (fun x : Subtype P ↦ e.inverse.obj x.val)
  have _ : ObjectProperty.Small.{u} Q :=
    small_of_surjective (f := fun x : Subtype P ↦ (⟨e.inverse.obj x.val, ⟨x⟩⟩ : Subtype Q))
      (fun ⟨_, ⟨x⟩⟩ ↦ ⟨x, rfl⟩)
  have hQgen : Q.IsCardinalFilteredGenerator κ := by
    refine ⟨?_, fun X ↦ ?_⟩
    · rintro Y ⟨⟨Z, hZ⟩⟩
      let _ : IsCardinalPresentable Z κ := hPgen.le_isCardinalPresentable Z hZ
      exact isCardinalPresentable_of_equivalence Z κ e.symm
    · obtain ⟨J, _, _, ⟨p⟩⟩ := hPgen.exists_colimitsOfShape (e.functor.obj X)
      refine ⟨J, inferInstance, inferInstance, ⟨{
        diag := p.diag ⋙ e.inverse
        ι := {
          app := fun j ↦ e.inverse.map (p.ι.app j) ≫ e.unitInv.app X
          naturality := fun i j f ↦ by
            simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map, Category.comp_id, ← Category.assoc, ← e.inverse.map_comp,
              p.w] }
        isColimit := IsColimit.ofIsoColimit (isColimitOfPreserves e.inverse p.isColimit)
          (Cocone.ext (e.unitIso.symm.app X) (fun _ ↦ rfl))
        prop_diag_obj := fun j ↦
          (ObjectProperty.ofObj_iff _ _).2 ⟨⟨p.diag.obj j, p.prop_diag_obj j⟩, rfl⟩ }⟩⟩
  let _ : HasCardinalFilteredGenerator C κ := hQgen.hasCardinalFilteredGenerator
  exact ⟨κ, hκ, ⟨⟩⟩

/-- **Perfection of enriched local weak equivalences on `SimplicialPresheafDiagram T`**. -/
theorem isPerfectMorphismClass_enrichedLocalWeakEquivalences
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    IsPerfectMorphismClass.{u} (enrichedLocalWeakEquivalences T τ) := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  obtain ⟨_, hlocD, _, _, _, _, _⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Tᵒᵖ)
  let _ : IsLocallyPresentable.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
    hlocD
  let _ : IsLocallyPresentable.{u} (SimplicialPresheafDiagram T) :=
    isLocallyPresentable_of_equivalence (simplicialPresheafDiagramEquiv T)
  let _ : IsLocallyPresentable.{u} SSet.{u} := KanModelStructure.combinatorial.1
  let _ : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := KanModelStructure.combinatorial.2.1
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  obtain ⟨_, _, _, _, _, _, _, _, hlocO, _, _⟩ :=
    exists_injectiveDiagramModelCategory (vertexCategory T)ᵒᵖ SSet.{u}
      SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
      hI SSet.modelCategoryQuillen.fibrations_eq.symm
  let _ : IsLocallyPresentable.{u} ((vertexCategory T)ᵒᵖ ⥤ SSet.{u}) := hlocO
  exact (LocalModelStructure.isPerfectMorphismClass_localEquivalences
    (robustVertexTopology T τ)).inverseImage (degreeZeroRestriction T)

private theorem hasLiftingProperty_map_of_equivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) [HasLiftingProperty i p] :
    HasLiftingProperty (E.functor.map i) (E.functor.map p) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let f' := E.functor.preimage f
  let g' := E.functor.preimage g
  have hf' : E.functor.map f' = f := E.functor.map_preimage f
  have hg' : E.functor.map g' = g := E.functor.map_preimage g
  have hsq : CommSq f' i p g' := ⟨E.functor.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hf', hg']
    exact sq.w)⟩
  refine CommSq.HasLift.mk' ⟨E.functor.map hsq.lift, ?_, ?_⟩
  · rw [← Functor.map_comp, hsq.fac_left, hf']
  · rw [← Functor.map_comp, hsq.fac_right, hg']

/-- **Existence of the left-proper combinatorial enriched local projective model structure on
`SimplicialPresheafDiagram T`** (transported from `SimplicialDiagramCategory` via
`simplicialPresheafDiagramEquiv T`; identifying this model structure with the hypercover
localization of Toën–Vezzosi, *HAG I*, §3.4, and the equivalence with hypercomplete sheaves remain
open). -/
theorem exists_enrichedLocalProjectiveModelCategory
    (τ : GrothendieckTopology (ComponentCategory.{u} T)) :
    ∃ M : ModelCategory (SimplicialPresheafDiagram T), letI := M
      IsLeftProper (SimplicialPresheafDiagram T) ∧
      IsCombinatorialModelCategory.{u} (SimplicialPresheafDiagram T) ∧
      cofibrations (SimplicialPresheafDiagram T) =
        SimplicialPresheafDiagram.projectiveCofibrations T ∧
      weakEquivalences (SimplicialPresheafDiagram T) =
        enrichedLocalWeakEquivalences T τ ∧
      fibrations (SimplicialPresheafDiagram T) =
        (SimplicialPresheafDiagram.projectiveCofibrations T ⊓
          enrichedLocalWeakEquivalences T τ).rlp := by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  obtain ⟨M, hLP, hComb, hcM, hwM, hfM⟩ := exists_simplicialDiagramLocalProjectiveModel T τ
  let _ : ModelCategory (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) := M
  let E := simplicialPresheafDiagramEquiv T
  let _ : IsLocallyPresentable.{u} (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) :=
    hComb.isLocallyPresentable
  let _ : IsLocallyPresentable.{u} (SimplicialPresheafDiagram T) :=
    isLocallyPresentable_of_equivalence E
  let _ : CategoryWithCofibrations (SimplicialPresheafDiagram T) :=
    ⟨SimplicialPresheafDiagram.projectiveCofibrations T⟩
  let _ : CategoryWithWeakEquivalences (SimplicialPresheafDiagram T) :=
    ⟨enrichedLocalWeakEquivalences T τ⟩
  let _ : CategoryWithFibrations (SimplicialPresheafDiagram T) :=
    ⟨(SimplicialPresheafDiagram.projectiveCofibrations T ⊓
      enrichedLocalWeakEquivalences T τ).rlp⟩
  have hWeq : enrichedLocalWeakEquivalences T τ =
      (weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).inverseImage
        E.functor := by
    rw [hwM]
    have hperf := LocalModelStructure.isPerfectMorphismClass_localEquivalences
      (robustVertexTopology T τ)
    let _ : (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).HasTwoOutOfThreeProperty :=
      hperf.twoOutOfThree
    let _ : (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).RespectsIso :=
      MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf ↦ by
        have hge : g.hom = e.inv.left ≫ f.hom ≫ e.hom.right := by
          rw [← Category.assoc, e.inv.w, Category.assoc]
          have hr : e.inv.right ≫ e.hom.right = 𝟙 _ := congrArg CommaMorphism.right e.inv_hom_id
          rw [hr, Category.comp_id]
        rw [hge]
        exact hperf.twoOutOfThree.comp_mem _ _ (hperf.containsIsomorphisms _ inferInstance)
          (hperf.twoOutOfThree.comp_mem _ _ hf (hperf.containsIsomorphisms _ inferInstance))
    ext F G a
    change LocalModelStructure.IsLocalEquivalence (robustVertexTopology T τ)
        ((degreeZeroRestriction T).map a) ↔
      LocalModelStructure.IsLocalEquivalence (robustVertexTopology T τ)
        ((degreeZeroRestriction T).map (E.inverse.map (E.functor.map a)))
    exact (LocalModelStructure.localEquivalences (robustVertexTopology T τ)).arrow_mk_iso_iff
      (Arrow.isoOfNatIso (Functor.isoWhiskerRight E.unitIso (degreeZeroRestriction T))
        (Arrow.mk a))
  have hCeq : SimplicialPresheafDiagram.projectiveCofibrations T =
      (cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).inverseImage
        E.functor := by
    obtain ⟨MprojC, hcProjC, _, _⟩ := SimplicialPresheafDiagram.exists_projectiveModelCategory T
    obtain ⟨MprojD, _, hcProjD, hwProjD, hfProjD, _, _⟩ :=
      exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Tᵒᵖ)
    rw [hcM]
    -- Both sides equal `(projectiveFibrations ⊓ projectiveWeakEquivalences).llp` transported by `E`.
    rw [SimplicialPresheafDiagram.projectiveCofibrations,
      SimplicialPresheafDiagram.projectiveTrivialFibrations_eq_inf]
    have hWeqProj : SimplicialPresheafDiagram.projectiveWeakEquivalences T =
        (EnrichedFunctorCategory.diagramWeakEquivalences
          (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} Tᵒᵖ) (A := SSet.{u})).inverseImage
            E.functor := by
      ext F G a
      change (∀ x : T, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component a x)) ↔
        ∀ x : Tᵒᵖ, simplicialGeometricWeakEquivalences
          (EnrichedFunctorCategory.component (E.functor.map a) x)
      exact ⟨fun h x ↦ (simplicialPresheafDiagramEquiv_functor_map_component T a x.unop).symm ▸ h x.unop,
        fun h x ↦ (simplicialPresheafDiagramEquiv_functor_map_component T a x) ▸ h (op x)⟩
    have hFeqProj : SimplicialPresheafDiagram.projectiveFibrations T =
        (EnrichedFunctorCategory.projectiveFibrations
          (V := SSet.{u}) (C := EnrichedCat.of SSet.{u} Tᵒᵖ) (A := SSet.{u})).inverseImage
            E.functor := by
      ext F G a
      change (∀ x : T, SSet.modelCategoryQuillen.J.rlp (SimplicialPresheafDiagram.component a x)) ↔
        ∀ x : Tᵒᵖ, fibrations SSet.{u} (EnrichedFunctorCategory.component (E.functor.map a) x)
      rw [SSet.modelCategoryQuillen.fibrations_eq]
      exact ⟨fun h x ↦ (simplicialPresheafDiagramEquiv_functor_map_component T a x.unop).symm ▸ h x.unop,
        fun h x ↦ (simplicialPresheafDiagramEquiv_functor_map_component T a x) ▸ h (op x)⟩
    rw [hWeqProj, hFeqProj, EnrichedFunctorCategory.projectiveCofibrations]
    ext F G a
    constructor
    · intro h X Y p hp
      have hp' : (EnrichedFunctorCategory.projectiveFibrations.inverseImage E.functor ⊓
          EnrichedFunctorCategory.diagramWeakEquivalences.inverseImage E.functor)
            (E.inverse.map p) :=
        ⟨(EnrichedFunctorCategory.projectiveFibrations.arrow_mk_iso_iff
            (Arrow.isoOfNatIso E.counitIso (Arrow.mk p))).2 hp.1,
          (EnrichedFunctorCategory.diagramWeakEquivalences.arrow_mk_iso_iff
            (Arrow.isoOfNatIso E.counitIso (Arrow.mk p))).2 hp.2⟩
      let _ := h (E.inverse.map p) hp'
      exact (HasLiftingProperty.iff_of_arrow_iso_right (E.functor.map a)
        (Arrow.isoOfNatIso E.counitIso (Arrow.mk p))).1
          (hasLiftingProperty_map_of_equivalence E a (E.inverse.map p))
    · intro h X Y p hp
      let _ := h (E.functor.map p) hp
      have hlift : HasLiftingProperty (E.inverse.map (E.functor.map a))
          (E.inverse.map (E.functor.map p)) :=
        hasLiftingProperty_map_of_equivalence E.symm (E.functor.map a) (E.functor.map p)
      exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoOfNatIso E.unitIso (Arrow.mk a)) _).2
        ((HasLiftingProperty.iff_of_arrow_iso_right _
          (Arrow.isoOfNatIso E.unitIso (Arrow.mk p))).2 hlift)
  have hFeq : (SimplicialPresheafDiagram.projectiveCofibrations T ⊓
        enrichedLocalWeakEquivalences T τ).rlp =
      (fibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).inverseImage
        E.functor := by
    rw [hfM, ← hcM, ← hwM, hCeq, hWeq]
    ext F G p
    constructor
    · intro h X Y a ha
      have ha' : ((cofibrations _).inverseImage E.functor ⊓
          (weakEquivalences _).inverseImage E.functor) (E.inverse.map a) :=
        ⟨((cofibrations _).arrow_mk_iso_iff (Arrow.isoOfNatIso E.counitIso (Arrow.mk a))).2 ha.1,
          ((weakEquivalences _).arrow_mk_iso_iff (Arrow.isoOfNatIso E.counitIso (Arrow.mk a))).2 ha.2⟩
      let _ := h (E.inverse.map a) ha'
      exact (HasLiftingProperty.iff_of_arrow_iso_left
        (Arrow.isoOfNatIso E.counitIso (Arrow.mk a)) (E.functor.map p)).1
          (hasLiftingProperty_map_of_equivalence E (E.inverse.map a) p)
    · intro h X Y a ha
      let _ := h (E.functor.map a) ha
      have hlift : HasLiftingProperty (E.inverse.map (E.functor.map a))
          (E.inverse.map (E.functor.map p)) :=
        hasLiftingProperty_map_of_equivalence E.symm (E.functor.map a) (E.functor.map p)
      exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoOfNatIso E.unitIso (Arrow.mk a)) _).2
        ((HasLiftingProperty.iff_of_arrow_iso_right _
          (Arrow.isoOfNatIso E.unitIso (Arrow.mk p))).2 hlift)
  let M' := ModelCategory.transport E hCeq hFeq hWeq
  let _ : ModelCategory (SimplicialPresheafDiagram T) := M'
  refine ⟨M', ?_, ?_, rfl, rfl, rfl⟩
  · constructor
    intro _ _ i hi
    constructor
    intro _ _ _ j' j sq hj
    have hi' : (cofibrations _).inverseImage E.functor i := by
      change SimplicialPresheafDiagram.projectiveCofibrations T i at hi
      rwa [hCeq] at hi
    have hj' : (weakEquivalences _).inverseImage E.functor j := by
      change enrichedLocalWeakEquivalences T τ j at hj
      rwa [hWeq] at hj
    change enrichedLocalWeakEquivalences T τ j'
    rw [hWeq]
    exact (hLP.isStableUnderCobaseChangeAlong _ hi').of_isPushout (sq.map E.functor) hj'
  · have transportGen : ∀ (G : MorphismProperty (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))),
        IsSmall.{u} G → ∃ (G' : MorphismProperty (SimplicialPresheafDiagram T)) (_ : IsSmall.{u} G'),
          weakSaturation.{u} G' = (weakSaturation.{u} G).inverseImage E.functor := by
      intro G hG
      let _ : IsSmall.{u} G := hG
      let G' : MorphismProperty (SimplicialPresheafDiagram T) :=
        MorphismProperty.ofHoms (fun s : Shrink.{u} G.toSet ↦
          E.inverse.map (G.homFamily ((equivShrink G.toSet).symm s)))
      refine ⟨G', inferInstance, ?_⟩
      rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable G',
        weakSaturation_eq_llp_rlp_of_isLocallyPresentable G]
      have hrlp : G'.rlp = G.rlp.inverseImage E.functor := by
        ext X Y p
        constructor
        · intro hp A B g hg
          have hg' : G' (E.inverse.map g) := by
            let s : G.toSet := ⟨Arrow.mk g, hg⟩
            have hss : (equivShrink G.toSet).symm (equivShrink G.toSet s) = s :=
              Equiv.symm_apply_apply _ s
            have hmem : G' (E.inverse.map
                (G.homFamily ((equivShrink G.toSet).symm (equivShrink G.toSet s)))) :=
              MorphismProperty.ofHoms.mk _
            rw [hss] at hmem
            exact hmem
          let _ := hp (E.inverse.map g) hg'
          exact (HasLiftingProperty.iff_of_arrow_iso_left
            (Arrow.isoOfNatIso E.counitIso (Arrow.mk g)) (E.functor.map p)).1
              (hasLiftingProperty_map_of_equivalence E (E.inverse.map g) p)
        · rintro hp _ _ _ ⟨s⟩
          let g := G.homFamily ((equivShrink G.toSet).symm s)
          have hg : G g := ((equivShrink G.toSet).symm s).property
          let _ := hp g hg
          have hlift := hasLiftingProperty_map_of_equivalence E.symm g (E.functor.map p)
          exact (HasLiftingProperty.iff_of_arrow_iso_right (E.inverse.map g)
            (Arrow.isoOfNatIso E.unitIso (Arrow.mk p))).2 hlift
      rw [hrlp]
      ext X Y a
      constructor
      · intro ha A B p hp
        have hp' : G.rlp.inverseImage E.functor (E.inverse.map p) :=
          (G.rlp.arrow_mk_iso_iff (Arrow.isoOfNatIso E.counitIso (Arrow.mk p))).2 hp
        let _ := ha (E.inverse.map p) hp'
        exact (HasLiftingProperty.iff_of_arrow_iso_right (E.functor.map a)
          (Arrow.isoOfNatIso E.counitIso (Arrow.mk p))).1
            (hasLiftingProperty_map_of_equivalence E a (E.inverse.map p))
      · intro ha A B p hp
        let _ := ha (E.functor.map p) hp
        have hlift := hasLiftingProperty_map_of_equivalence E.symm (E.functor.map a) (E.functor.map p)
        exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoOfNatIso E.unitIso (Arrow.mk a)) _).2
          ((HasLiftingProperty.iff_of_arrow_iso_right _
            (Arrow.isoOfNatIso E.unitIso (Arrow.mk p))).2 hlift)
    obtain ⟨I, hI, hcI⟩ := hComb.exists_generatingCofibrations
    obtain ⟨J, hJ, hcJ⟩ := hComb.exists_generatingTrivialCofibrations
    obtain ⟨I', hI', hcI'⟩ := transportGen I hI
    obtain ⟨J', hJ', hcJ'⟩ := transportGen J hJ
    refine ⟨inferInstance, ⟨I', hI', ?_⟩, ⟨J', hJ', ?_⟩⟩
    · rw [hcI', ← hcI]; exact hCeq
    · rw [hcJ', ← hcJ]
      change cofibrations (SimplicialPresheafDiagram T) ⊓
          weakEquivalences (SimplicialPresheafDiagram T) =
        (cofibrations (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ)) ⊓
          weakEquivalences (SimplicialDiagramCategory (EnrichedCat.of SSet.{u} Tᵒᵖ))).inverseImage
            E.functor
      rw [show cofibrations (SimplicialPresheafDiagram T) = _ from hCeq,
        show weakEquivalences (SimplicialPresheafDiagram T) = _ from hWeq]
      rfl

end LocalProjectiveModel

end

end HigherToposTheory.EnrichedSiteLocalModel
