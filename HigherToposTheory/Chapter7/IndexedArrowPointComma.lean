module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter6.EtalePropositionComplete
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter6.SliceTautologicalArrow
public import HigherToposTheory.Chapter6.SquareShapeComparison

import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Total compact comma and source colimit over a slice

For a class of arrows `L` in a quasicategory `Y` and an object `F : Y _⦋0⦌`, the strict pullback
`indexedArrowPointComma L F` of source evaluation `(arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0`
along `sliceProj F : sliceOver F ⟶ Y` models the total comma simplicial set of pairs
`(A ⟶ U, A ⟶ F)` with `(A ⟶ U) ∈ L`.

Main results:

* `indexedArrowPointComma`: the literal strict pullback
  `pullback ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) (sliceProj F)`.
* `isCartesianFibration_indexedArrowPointCommaBase`: when `L` is pullback-stable and `Y` admits
  pullbacks (equivalently `arrowEndpoint Y 1` is a Cartesian fibration), the base projection
  `indexedArrowPointCommaBase L F` is a Cartesian fibration.
* `isCartesianEdge_indexedArrowPointCommaBase_iff_isPullbackSquare`: an edge of
  `indexedArrowPointComma L F` is Cartesian for the base projection if and only if its evaluation
  in `Fun(Δ¹, Y)` is a pullback square.
* `indexedArrowPointCommaSection` and `indexedArrowPointCommaContraction`: when `L` contains
  all identity arrows, the slice projection `indexedArrowPointCommaSlice L F` admits a strict
  section `s` sending `(A ⟶ F)` to `(id_A, A ⟶ F)` and a strict interval-min contraction
  `s ∘ j ⇒ id` over `sliceOver F`.
* `isCofinal_indexedArrowPointCommaSlice`: pulling back the strict contraction along each
  undercategory projection `Y_{/F}_{b/} ⟶ Y_{/F}` gives a simplicial homotopy equivalence with
  the weakly contractible undercategory, so `indexedArrowPointCommaSlice L F` is cofinal by
  Quillen's Theorem A.
* `indexedArrowPointCommaSourceCone`, `isColimitDiagram_indexedArrowPointCommaSourceCone`, and
  `exists_colimitDiagram_indexedArrowPointComma_source`: restricting the canonical tautological
  colimit cone of `sliceProj F` along this cofinal projection produces a colimit cone for the
  total source diagram with literal apex `F`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.SliceClassification (sliceOver sliceOne sliceProj)
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: The total comma simplicial set and its Cartesian fibration -/

/-- The literal total comma simplicial set of pairs `(A ⟶ U, A ⟶ F)` with `(A ⟶ U) ∈ L`,
defined as the strict pullback of source evaluation on `arrowClassFullSubcategory L` along
`sliceProj F : sliceOver F ⟶ Y`. -/
abbrev indexedArrowPointComma
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) : SSet.{u} :=
  pullback ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) (sliceProj F)

/-- Projection from `indexedArrowPointComma L F` to the full arrow subcategory `arrowClassFullSubcategory L`. -/
abbrev indexedArrowPointCommaArrow
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    indexedArrowPointComma L F ⟶ arrowClassFullSubcategory L :=
  pullback.fst ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) (sliceProj F)

/-- Projection from `indexedArrowPointComma L F` to the slice `sliceOver F`. -/
abbrev indexedArrowPointCommaSlice
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    indexedArrowPointComma L F ⟶ sliceOver F :=
  pullback.snd ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) (sliceProj F)

/-- The base projection `indexedArrowPointComma L F ⟶ Y` sending `(A ⟶ U, A ⟶ F)` to `U`. -/
abbrev indexedArrowPointCommaBase
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    indexedArrowPointComma L F ⟶ Y :=
  indexedArrowPointCommaArrow L F ≫ arrowClassTarget L

/-- Evaluation `indexedArrowPointComma L F ⟶ Fun(Δ¹, Y)` sending `(A ⟶ U, A ⟶ F)` to `A ⟶ U`. -/
abbrev indexedArrowPointCommaEval
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    indexedArrowPointComma L F ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
  indexedArrowPointCommaArrow L F ≫ (arrowClassFullSubcategory L).ι

/-- The source projection `indexedArrowPointComma L F ⟶ Y` sending `(A ⟶ U, A ⟶ F)` to `A`. -/
abbrev indexedArrowPointCommaSource
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    indexedArrowPointComma L F ⟶ Y :=
  indexedArrowPointCommaSlice L F ≫ sliceProj F

theorem indexedArrowPointCommaEval_arrowEndpoint_zero
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    indexedArrowPointCommaEval L F ≫ arrowEndpoint Y 0 = indexedArrowPointCommaSource L F := by
  rw [indexedArrowPointCommaEval, Category.assoc]
  exact pullback.condition

theorem indexedArrowPointCommaEval_arrowEndpoint_one
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    indexedArrowPointCommaEval L F ≫ arrowEndpoint Y 1 = indexedArrowPointCommaBase L F := by
  rw [indexedArrowPointCommaEval, Category.assoc, ← arrowClassTarget]

/-- The projection `indexedArrowPointCommaArrow L F` is a right fibration, as a base change of
the representable right fibration `sliceProj F`. -/
theorem isRightFibration_indexedArrowPointCommaArrow
    {Y : SSet.{u}} [Y.Quasicategory] (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    IsRightFibration (indexedArrowPointCommaArrow L F) := by
  have hslice := isRightFibration_simplicialOvercategoryProjection (SSet.const F : (Δ[0] : SSet.{u}) ⟶ Y)
  have hpb := (IsPullback.of_hasPullback ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0)
    (sliceProj F)).flip
  rw [isRightFibration_iff_isCartesianFibration_and_isCartesianEdge] at hslice ⊢
  refine ⟨isCartesianFibration_of_isPullback hpb hslice.1, fun e ↦ ?_⟩
  exact isCartesianEdge_of_isPullback hpb e (hslice.2 (e ≫ indexedArrowPointCommaSlice L F))

/-- The projection `indexedArrowPointCommaArrow L F` is a Cartesian fibration. -/
theorem isCartesianFibration_indexedArrowPointCommaArrow
    {Y : SSet.{u}} [Y.Quasicategory] (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    IsCartesianFibration (indexedArrowPointCommaArrow L F) :=
  (isRightFibration_indexedArrowPointCommaArrow L F).isCartesianFibration

/-- When `L` is pullback-stable and `Y` admits pullbacks, the base projection
`indexedArrowPointCommaBase L F : indexedArrowPointComma L F ⟶ Y` is a Cartesian fibration. -/
theorem isCartesianFibration_indexedArrowPointCommaBase
    {Y : SSet.{u}} [Y.Quasicategory]
    {L : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hL : IsPullbackStableArrowClass L)
    (hY : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ Y, ∃ c, IsInfinityLimit p c)
    (F : Y _⦋0⦌) :
    IsCartesianFibration (indexedArrowPointCommaBase L F) :=
  isCartesianFibration_comp
    (isCartesianFibration_indexedArrowPointCommaArrow L F)
    (isCartesianFibration_arrowClassTarget hL hY)

/-- Variant of `isCartesianFibration_indexedArrowPointCommaBase` taking
`IsCartesianFibration (arrowEndpoint Y 1)` directly (for example from an ∞-topos). -/
theorem isCartesianFibration_indexedArrowPointCommaBase_of_arrowTarget
    {Y : SSet.{u}} [Y.Quasicategory]
    {L : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hL : IsPullbackStableArrowClass L)
    (hTarget : IsCartesianFibration (arrowEndpoint Y 1))
    (F : Y _⦋0⦌) :
    IsCartesianFibration (indexedArrowPointCommaBase L F) :=
  isCartesianFibration_indexedArrowPointCommaBase hL
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hTarget) F

/-- For a right fibration `p : X ⟶ Y` followed by a Cartesian fibration `q : Y ⟶ Z` over a
quasicategory `Z`, an edge `e` of `X` is `(p ≫ q)`-Cartesian if and only if `e ≫ p` is
`q`-Cartesian. -/
private theorem isCartesianEdge_comp_of_isRightFibration_iff
    {X Y Z : SSet.{u}} [Z.Quasicategory] {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsRightFibration p) (hq : IsCartesianFibration q)
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge (p ≫ q) e ↔ IsCartesianEdge q (e ≫ p) := by
  have hpCart := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp
  refine ⟨fun he ↦ ?_, fun hqe ↦ isCartesianEdge_comp p q e (hpCart.2 e) hqe⟩
  let : InnerFibration q := hq.innerFibration
  let : InnerFibration (p ≫ q) := (isCartesianFibration_comp hpCart.1 hq).innerFibration
  obtain ⟨c, hcTarget, hcBase, hcCart⟩ :=
    hq.2 (e ≫ p ≫ q) (stdSimplex.δ (0 : Fin 2) ≫ e ≫ p) (by simp only [Category.assoc])
  obtain ⟨c', hc'Target, hc'Base, hc'Cart⟩ :=
    hpCart.1.2 c (stdSimplex.δ (0 : Fin 2) ≫ e) (by rw [Category.assoc, hcTarget])
  have hc'Comp : IsCartesianEdge (p ≫ q) c' :=
    isCartesianEdge_comp p q c' hc'Cart (by rwa [hc'Base])
  have hc'CompBase : c' ≫ p ≫ q = e ≫ p ≫ q := by
    rw [← Category.assoc, hc'Base, hcBase]
  obtain ⟨t, ht₀, ht₁, htq⟩ := exists_triangle_of_isCartesianEdge (p ≫ q) hc'Comp hc'Target hc'CompBase
  have htCart : IsCartesianEdge (p ≫ q) (stdSimplex.δ 0 ≫ t) := by rwa [ht₀]
  have hFirst :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (p ≫ q) t htCart).2 (by rwa [ht₁])
  let f := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ t))
  have hinv : Nonempty f.InvStruct := by
    refine LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map (p ≫ q) f ?_ ?_
    · rw [← isCartesianEdge_iff_shared]
      simpa only [f, Edge.mk'_edge, Equiv.symm_apply_apply] using hFirst
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ p ≫ q))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        htq, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), stdSimplex_δ_two_comp_σ_zero,
        Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
  obtain ⟨I⟩ := hinv
  have hFirst' : IsCartesianEdge q (stdSimplex.δ 2 ≫ (t ≫ p)) := by
    rw [isCartesianEdge_iff_shared]
    refine LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct q _ ⟨(I.map p).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hLast' : IsCartesianEdge q (stdSimplex.δ 0 ≫ (t ≫ p)) := by
    rw [← Category.assoc, ht₀, hc'Base]
    exact hcCart
  simpa only [← Category.assoc, ht₁] using
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last q (t ≫ p) hLast').1 hFirst'

/-- An edge of `indexedArrowPointComma L F` is Cartesian for `indexedArrowPointCommaBase L F`
if and only if its image under `indexedArrowPointCommaArrow L F` is Cartesian for
`arrowClassTarget L`. -/
theorem isCartesianEdge_indexedArrowPointCommaBase_iff_arrowClassTarget
    {Y : SSet.{u}} [Y.Quasicategory]
    {L : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hL : IsPullbackStableArrowClass L)
    (hY : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ Y, ∃ c, IsInfinityLimit p c)
    (F : Y _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ indexedArrowPointComma L F) :
    IsCartesianEdge (indexedArrowPointCommaBase L F) e ↔
      IsCartesianEdge (arrowClassTarget L) (e ≫ indexedArrowPointCommaArrow L F) :=
  isCartesianEdge_comp_of_isRightFibration_iff
    (isRightFibration_indexedArrowPointCommaArrow L F)
    (isCartesianFibration_arrowClassTarget hL hY) e

/-- An edge of `indexedArrowPointComma L F` is Cartesian for `indexedArrowPointCommaBase L F`
if and only if its evaluation in `Fun(Δ¹, Y)` is a pullback square in the limit-diagram form. -/
theorem isCartesianEdge_indexedArrowPointCommaBase_iff_isLimitDiagram
    {Y : SSet.{u}} [Y.Quasicategory]
    {L : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hL : IsPullbackStableArrowClass L)
    (hY : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ Y, ∃ c, IsInfinityLimit p c)
    (F : Y _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ indexedArrowPointComma L F) :
    IsCartesianEdge (indexedArrowPointCommaBase L F) e ↔
      IsLimitDiagram (arrowCoherentSquare (e ≫ indexedArrowPointCommaEval L F)) := by
  rw [isCartesianEdge_indexedArrowPointCommaBase_iff_arrowClassTarget hL hY F e,
    isCartesianEdge_arrowClassTarget_iff hL hY, Category.assoc]

/-- An edge of `indexedArrowPointComma L F` is Cartesian for `indexedArrowPointCommaBase L F`
if and only if its evaluation `e ≫ indexedArrowPointCommaEval L F` uncurries to a pullback
square in `Y`. -/
theorem isCartesianEdge_indexedArrowPointCommaBase_iff_isPullbackSquare
    {Y : SSet.{u}} [Y.Quasicategory]
    {L : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hL : IsPullbackStableArrowClass L)
    (hY : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ Y, ∃ c, IsInfinityLimit p c)
    (F : Y _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ indexedArrowPointComma L F) :
    IsCartesianEdge (indexedArrowPointCommaBase L F) e ↔
      IsPullbackSquare (uncurry (e ≫ indexedArrowPointCommaEval L F)) := by
  rw [isCartesianEdge_indexedArrowPointCommaBase_iff_isLimitDiagram hL hY F e,
    ← isCartesianEdge_arrowTarget_iff_isLimitDiagram,
    isCartesianEdge_arrowTarget_iff_isPullbackSquare]

/-- Evaluation `indexedArrowPointCommaEval L F` sends every Cartesian edge of
`indexedArrowPointCommaBase L F` to a pullback square in `Y`. -/
theorem isPullbackSquare_indexedArrowPointCommaEval_of_isCartesianEdge
    {Y : SSet.{u}} [Y.Quasicategory]
    {L : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hL : IsPullbackStableArrowClass L)
    (hY : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ Y, ∃ c, IsInfinityLimit p c)
    (F : Y _⦋0⦌) {e : (Δ[1] : SSet.{u}) ⟶ indexedArrowPointComma L F}
    (he : IsCartesianEdge (indexedArrowPointCommaBase L F) e) :
    IsPullbackSquare (uncurry (e ≫ indexedArrowPointCommaEval L F)) :=
  (isCartesianEdge_indexedArrowPointCommaBase_iff_isPullbackSquare hL hY F e).1 he

/-! ### Part 2: Strict identity section, interval-min contraction, and cofinality -/

private theorem arrowVertexEquiv_constantArrowFunctor_app {Y : SSet.{u}} (U : Y _⦋0⦌) :
    arrowVertexEquiv Y ((constantArrowFunctor Y).app (op ⦋0⦌) U) =
      (SSet.const U : (Δ[1] : SSet.{u}) ⟶ Y) := by
  dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, MonoidalClosed.uncurry']
  have hcomp : (SSet.unitHomEquiv _).symm ((constantArrowFunctor Y).app (op ⦋0⦌) U) =
      (SSet.unitHomEquiv Y).symm U ≫ constantArrowFunctor Y := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change (constantArrowFunctor Y).app (op ⦋0⦌) U =
      (constantArrowFunctor Y).app (op ⦋0⦌) ((SSet.unitHomEquiv Y) ((SSet.unitHomEquiv Y).symm U))
    rw [Equiv.apply_symm_apply]
  have hconst : (SSet.unitHomEquiv Y).symm U = SSet.const U := by
    ext d ⟨⟩
    rfl
  rw [hcomp, constantArrowFunctor, ← curry_natural_left, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, hconst, SSet.comp_const, SSet.comp_const]

private theorem range_constantArrowFunctor_le_arrowClassFullSubcategory
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    Subcomplex.range (constantArrowFunctor Y) ≤ arrowClassFullSubcategory L := by
  apply range_le_fullSubcategory_of_vertices
  intro U
  show arrowVertexEquiv Y ((constantArrowFunctor Y).app (op ⦋0⦌) U) ∈ L
  rw [arrowVertexEquiv_constantArrowFunctor_app]
  exact hId U

/-- The constant-arrow functor lifted into `arrowClassFullSubcategory L` whenever `L` contains
all identity arrows. -/
def arrowClassConstantArrow
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    Y ⟶ arrowClassFullSubcategory L :=
  Subcomplex.lift (constantArrowFunctor Y)
    (range_constantArrowFunctor_le_arrowClassFullSubcategory L hId)

@[simp, reassoc]
theorem arrowClassConstantArrow_ι
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    arrowClassConstantArrow L hId ≫ (arrowClassFullSubcategory L).ι = constantArrowFunctor Y :=
  Subcomplex.lift_ι _ _

@[simp, reassoc]
theorem arrowClassConstantArrow_source
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    arrowClassConstantArrow L hId ≫ (arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0 = 𝟙 Y := by
  rw [← Category.assoc, arrowClassConstantArrow_ι, constantArrowFunctor_arrowEndpoint]

/-- The strict section `sliceOver F ⟶ indexedArrowPointComma L F` sending `(A ⟶ F)` to
`(id_A, A ⟶ F)`. -/
def indexedArrowPointCommaSection
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    sliceOver F ⟶ indexedArrowPointComma L F :=
  pullback.lift (sliceProj F ≫ arrowClassConstantArrow L hId) (𝟙 (sliceOver F)) (by
    rw [Category.assoc, arrowClassConstantArrow_source, Category.comp_id, Category.id_comp])

@[simp, reassoc]
theorem indexedArrowPointCommaSection_arrow
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    indexedArrowPointCommaSection L hId F ≫ indexedArrowPointCommaArrow L F =
      sliceProj F ≫ arrowClassConstantArrow L hId :=
  pullback.lift_fst _ _ _

@[simp, reassoc]
theorem indexedArrowPointCommaSection_slice
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    indexedArrowPointCommaSection L hId F ≫ indexedArrowPointCommaSlice L F = 𝟙 (sliceOver F) :=
  pullback.lift_snd _ _ _

@[simp, reassoc]
theorem indexedArrowPointCommaSection_eval
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    indexedArrowPointCommaSection L hId F ≫ indexedArrowPointCommaEval L F =
      sliceProj F ≫ constantArrowFunctor Y := by
  rw [indexedArrowPointCommaEval, ← Category.assoc, indexedArrowPointCommaSection_arrow,
    Category.assoc, arrowClassConstantArrow_ι]

/-- The `min` map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` sending `(i, j) ↦ i ⊓ j`. -/
private def stdSimplexOneMin : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app n := TypeCat.ofHom fun p ↦
    stdSimplex.objMk
      { toFun := fun k ↦ min ((stdSimplex.asOrderHom p.1) k) ((stdSimplex.asOrderHom p.2) k)
        monotone' := fun k l hkl ↦
          min_le_min ((stdSimplex.asOrderHom p.1).monotone hkl)
            ((stdSimplex.asOrderHom p.2).monotone hkl) }
  naturality _ _ _ := by
    ext ⟨p1, p2⟩
    apply stdSimplex.ext
    intro k
    rfl

private theorem stdSimplexOneMin_zero_right :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      stdSimplexOneMin = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext n s; apply stdSimplex.ext; intro i
  change min ((stdSimplex.asOrderHom s) i) (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

private theorem stdSimplexOneMin_one_right :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      stdSimplexOneMin = 𝟙 (Δ[1] : SSet.{u}) := by
  ext n s; apply stdSimplex.ext; intro i
  change min ((stdSimplex.asOrderHom s) i) (1 : Fin 2) = (stdSimplex.asOrderHom s) i
  exact min_eq_left (Fin.le_last _)

private theorem stdSimplexOneMin_zero_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      stdSimplexOneMin = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext n s; apply stdSimplex.ext; intro i
  change min (0 : Fin 2) ((stdSimplex.asOrderHom s) i) = 0
  exact min_eq_left (Fin.zero_le _)

/-- The strict interval-min contraction on `Fun(Δ¹, Y)` from `arrowEndpoint Y 0 ≫ constantArrowFunctor Y`
to `𝟙 (Fun(Δ¹, Y))`, fixing the source `arrowEndpoint Y 0`. -/
private def arrowMinContraction (Y : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj Y) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj Y :=
  let A := (ihom (Δ[1] : SSet.{u})).obj Y
  curry (lift
    (lift (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1]))
      (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ stdSimplexOneMin)
    (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1]) ≫ (ihom.ev (Δ[1] : SSet.{u})).app Y)

private theorem arrowEndpoint_zero_eq_uncurry_id (Y : SSet.{u}) :
    arrowEndpoint Y 0 =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 ((ihom Δ[1]).obj Y)) ≫
        (ihom.ev (Δ[1] : SSet.{u})).app Y := by
  have h := curry_arrowEndpoint (0 : Fin 2) (uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Y)))
  rw [curry_uncurry, Category.id_comp, uncurry_id_eq_ev] at h
  exact h

private theorem ι₀_arrowMinContraction (Y : SSet.{u}) :
    SSet.ι₀ ≫ arrowMinContraction Y = arrowEndpoint Y 0 ≫ constantArrowFunctor Y := by
  let A := (ihom (Δ[1] : SSet.{u})).obj Y
  apply uncurry_injective
  rw [arrowMinContraction, uncurry_natural_left, uncurry_curry]
  have hcoord :
      ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
        lift (lift (fst Δ[1] (A ⊗ Δ[1])) (snd Δ[1] (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ stdSimplexOneMin)
          (snd Δ[1] (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      snd Δ[1] A ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have hmin :
          ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
            lift (fst Δ[1] (A ⊗ Δ[1])) (snd Δ[1] (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          fst Δ[1] A ≫
            lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₀]
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc]
          ext n p; apply stdSimplex.ext; intro k; rfl
      rw [hmin, Category.assoc, stdSimplexOneMin_zero_right]
      simp [SSet.comp_const]
    · simp [SSet.ι₀]
  rw [← Category.assoc, hcoord, Category.assoc, ← arrowEndpoint_zero_eq_uncurry_id,
    constantArrowFunctor, ← curry_natural_left, uncurry_curry, whiskerLeft_snd]

private theorem ι₁_arrowMinContraction (Y : SSet.{u}) :
    SSet.ι₁ ≫ arrowMinContraction Y = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj Y) := by
  let A := (ihom (Δ[1] : SSet.{u})).obj Y
  apply uncurry_injective
  rw [arrowMinContraction, uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
  have hcoord :
      ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
        lift (lift (fst Δ[1] (A ⊗ Δ[1])) (snd Δ[1] (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ stdSimplexOneMin)
          (snd Δ[1] (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      𝟙 (Δ[1] ⊗ A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have hmin :
          ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
            lift (fst Δ[1] (A ⊗ Δ[1])) (snd Δ[1] (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          fst Δ[1] A ≫
            lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.ι₁]
        · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc]
          ext n p; apply stdSimplex.ext; intro k; rfl
      rw [hmin, Category.assoc, stdSimplexOneMin_one_right, Category.comp_id, Category.id_comp]
    · simp [SSet.ι₁]
  rw [← Category.assoc, hcoord, Category.id_comp]

private theorem arrowMinContraction_arrowEndpoint_zero (Y : SSet.{u}) :
    arrowMinContraction Y ≫ arrowEndpoint Y 0 =
      fst ((ihom (Δ[1] : SSet.{u})).obj Y) Δ[1] ≫ arrowEndpoint Y 0 := by
  let A := (ihom (Δ[1] : SSet.{u})).obj Y
  rw [arrowMinContraction, curry_arrowEndpoint]
  have hcoord :
      LeanFormalizations.Quasicategories.leftCylinderEndpoint (0 : Fin 2) (A ⊗ Δ[1]) ≫
        lift (lift (fst Δ[1] (A ⊗ Δ[1])) (snd Δ[1] (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ stdSimplexOneMin)
          (snd Δ[1] (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      fst A Δ[1] ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have hmin :
          LeanFormalizations.Quasicategories.leftCylinderEndpoint (0 : Fin 2) (A ⊗ Δ[1]) ≫
            lift (fst Δ[1] (A ⊗ Δ[1])) (snd Δ[1] (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          snd A Δ[1] ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst]
          ext n p; apply stdSimplex.ext; intro k; rfl
        · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
      rw [hmin, Category.assoc, stdSimplexOneMin_zero_left]
      simp [SSet.comp_const]
    · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  rw [← Category.assoc, hcoord, Category.assoc, ← arrowEndpoint_zero_eq_uncurry_id]

private theorem range_arrowClassMinContraction_le
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    Subcomplex.range (((arrowClassFullSubcategory L).ι ▷ (Δ[1] : SSet.{u})) ≫ arrowMinContraction Y) ≤
      arrowClassFullSubcategory L := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨a, b⟩
  let f := ((arrowClassFullSubcategory L).ι ▷ (Δ[1] : SSet.{u})) ≫ arrowMinContraction Y
  have hb : b = stdSimplex.obj₀Equiv.symm 0 ∨ b = stdSimplex.obj₀Equiv.symm 1 := by
    generalize he : stdSimplex.obj₀Equiv b = j
    fin_cases j
    · left; exact stdSimplex.obj₀Equiv.injective (he.trans (Equiv.apply_symm_apply _ _).symm)
    · right; exact stdSimplex.obj₀Equiv.injective (he.trans (Equiv.apply_symm_apply _ _).symm)
  rcases hb with rfl | rfl
  · have hpair : (a, stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        (SSet.ι₀ (X := (arrowClassFullSubcategory L : SSet.{u}))).app (op ⦋0⦌) a := by
      ext <;> rfl
    have hval : f.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        (SSet.ι₀ ≫ f).app (op ⦋0⦌) a := by
      rw [hpair]; rfl
    show arrowVertexEquiv Y (f.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ∈ L
    rw [hval]
    have hcomp : SSet.ι₀ ≫ f =
        ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) ≫ constantArrowFunctor Y := by
      rw [show f = ((arrowClassFullSubcategory L).ι ▷ Δ[1]) ≫ arrowMinContraction Y from rfl,
        SSet.ι₀_comp_assoc, ι₀_arrowMinContraction, Category.assoc]
    rw [hcomp]
    change arrowVertexEquiv Y ((constantArrowFunctor Y).app (op ⦋0⦌) _) ∈ L
    rw [arrowVertexEquiv_constantArrowFunctor_app]
    exact hId _
  · have hpair : (a, stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        (SSet.ι₁ (X := (arrowClassFullSubcategory L : SSet.{u}))).app (op ⦋0⦌) a := by
      ext <;> rfl
    have hval : f.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        (SSet.ι₁ ≫ f).app (op ⦋0⦌) a := by
      rw [hpair]; rfl
    show arrowVertexEquiv Y (f.app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ∈ L
    rw [hval]
    have hcomp : SSet.ι₁ ≫ f = (arrowClassFullSubcategory L).ι := by
      rw [show f = ((arrowClassFullSubcategory L).ι ▷ Δ[1]) ≫ arrowMinContraction Y from rfl,
        SSet.ι₁_comp_assoc, ι₁_arrowMinContraction, Category.comp_id]
    rw [hcomp]
    exact (mem_fullSubcategory_obj_zero _ _).1 a.2

/-- The strict interval-min contraction lifted to `arrowClassFullSubcategory L`. -/
private def arrowClassMinContraction
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    (arrowClassFullSubcategory L : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ arrowClassFullSubcategory L :=
  Subcomplex.lift (((arrowClassFullSubcategory L).ι ▷ (Δ[1] : SSet.{u})) ≫ arrowMinContraction Y)
    (range_arrowClassMinContraction_le L hId)

private theorem arrowClassMinContraction_ι
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    arrowClassMinContraction L hId ≫ (arrowClassFullSubcategory L).ι =
      ((arrowClassFullSubcategory L).ι ▷ (Δ[1] : SSet.{u})) ≫ arrowMinContraction Y :=
  Subcomplex.lift_ι _ _

private theorem ι₀_arrowClassMinContraction
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    SSet.ι₀ ≫ arrowClassMinContraction L hId =
      ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) ≫ arrowClassConstantArrow L hId := by
  apply (cancel_mono (arrowClassFullSubcategory L).ι).1
  rw [Category.assoc, arrowClassMinContraction_ι, SSet.ι₀_comp_assoc, ι₀_arrowMinContraction,
    Category.assoc, Category.assoc, arrowClassConstantArrow_ι]

private theorem ι₁_arrowClassMinContraction
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    SSet.ι₁ ≫ arrowClassMinContraction L hId = 𝟙 (arrowClassFullSubcategory L : SSet.{u}) := by
  apply (cancel_mono (arrowClassFullSubcategory L).ι).1
  rw [Category.assoc, arrowClassMinContraction_ι, SSet.ι₁_comp_assoc, ι₁_arrowMinContraction,
    Category.comp_id, Category.id_comp]

private theorem arrowClassMinContraction_source
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L) :
    arrowClassMinContraction L hId ≫ ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) =
      fst (arrowClassFullSubcategory L : SSet.{u}) Δ[1] ≫
        ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) := by
  rw [← Category.assoc, arrowClassMinContraction_ι, Category.assoc,
    arrowMinContraction_arrowEndpoint_zero, whiskerRight_fst_assoc]

/-- The strict interval-min contraction `s ∘ j ⇒ id` on `indexedArrowPointComma L F` over
`sliceOver F`, keeping the slice map `A ⟶ F` fixed. -/
def indexedArrowPointCommaContraction
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    indexedArrowPointComma L F ⊗ (Δ[1] : SSet.{u}) ⟶ indexedArrowPointComma L F :=
  pullback.lift
    ((indexedArrowPointCommaArrow L F ▷ (Δ[1] : SSet.{u})) ≫ arrowClassMinContraction L hId)
    (fst (indexedArrowPointComma L F) Δ[1] ≫ indexedArrowPointCommaSlice L F)
    (by
      rw [Category.assoc, arrowClassMinContraction_source, whiskerRight_fst_assoc,
        Category.assoc, pullback.condition])

@[simp, reassoc]
theorem indexedArrowPointCommaContraction_slice
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    indexedArrowPointCommaContraction L hId F ≫ indexedArrowPointCommaSlice L F =
      fst (indexedArrowPointComma L F) Δ[1] ≫ indexedArrowPointCommaSlice L F :=
  pullback.lift_snd _ _ _

@[simp, reassoc]
theorem ι₀_indexedArrowPointCommaContraction
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    SSet.ι₀ ≫ indexedArrowPointCommaContraction L hId F =
      indexedArrowPointCommaSlice L F ≫ indexedArrowPointCommaSection L hId F := by
  apply pullback.hom_ext
  · rw [Category.assoc, indexedArrowPointCommaContraction, pullback.lift_fst,
      SSet.ι₀_comp_assoc, ι₀_arrowClassMinContraction, ← Category.assoc, pullback.condition,
      Category.assoc, Category.assoc, indexedArrowPointCommaSection_arrow]
  · rw [Category.assoc, indexedArrowPointCommaContraction_slice, SSet.ι₀_fst_assoc,
      Category.assoc, indexedArrowPointCommaSection_slice, Category.comp_id]

@[simp, reassoc]
theorem ι₁_indexedArrowPointCommaContraction
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    SSet.ι₁ ≫ indexedArrowPointCommaContraction L hId F = 𝟙 (indexedArrowPointComma L F) := by
  apply pullback.hom_ext
  · rw [Category.assoc, indexedArrowPointCommaContraction, pullback.lift_fst,
      SSet.ι₁_comp_assoc, ι₁_arrowClassMinContraction, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, indexedArrowPointCommaContraction_slice, SSet.ι₁_fst_assoc,
      Category.id_comp]

/-- Any map `j : E ⟶ B` into a quasicategory that admits a strict section `s : B ⟶ E` and a
strict deformation retraction `s ∘ j ⇒ id` over `B` is cofinal, by pulling back the contraction
along each undercategory projection `B_{b/} ⟶ B` and applying Quillen's Theorem A. -/
private theorem isCofinal_of_strictDeformationRetractOver
    {E B : SSet.{u}} [B.Quasicategory]
    (j : E ⟶ B) (s : B ⟶ E) (H : E ⊗ (Δ[1] : SSet.{u}) ⟶ E)
    (hsj : s ≫ j = 𝟙 B)
    (hH₀ : SSet.ι₀ ≫ H = j ≫ s)
    (hH₁ : SSet.ι₁ ≫ H = 𝟙 E)
    (hHB : H ≫ j = fst E Δ[1] ≫ j) :
    IsCofinal j := by
  refine (isCofinal_iff_isWeaklyContractible_pullback j).2 fun b ↦ ?_
  let U := simplicialUndercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  let p : U ⟶ B := simplicialUndercategoryProjection (SSet.const b)
  let P := pullback j p
  let jb : P ⟶ U := pullback.snd j p
  let sb : U ⟶ P := pullback.lift (p ≫ s) (𝟙 U) (by
    rw [Category.assoc, hsj, Category.comp_id, Category.id_comp])
  have hsbjb : sb ≫ jb = 𝟙 U := pullback.lift_snd _ _ _
  let Hb : P ⊗ (Δ[1] : SSet.{u}) ⟶ P :=
    pullback.lift
      ((pullback.fst j p ▷ (Δ[1] : SSet.{u})) ≫ H)
      (fst P Δ[1] ≫ jb)
      (by rw [Category.assoc, hHB, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have hHb₀ : SSet.ι₀ ≫ Hb = jb ≫ sb := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, hH₀, ← Category.assoc,
        pullback.condition, Category.assoc, Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, SSet.ι₀_fst_assoc, Category.assoc, hsbjb,
        Category.comp_id]
  have hHb₁ : SSet.ι₁ ≫ Hb = 𝟙 P := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, hH₁, Category.comp_id,
        Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, SSet.ι₁_fst_assoc, Category.id_comp]
  have hInv : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse jb :=
    ⟨sb,
      ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder Hb hHb₀ hHb₁⟩,
      ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (fst U Δ[1])
        (by rw [SSet.ι₀_fst, hsbjb]) (SSet.ι₁_fst _)⟩⟩
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hInv)).2
    (isWeaklyContractible_simplicialUndercategory_vertex b)

/-- When `L` contains all identity arrows, the slice projection
`indexedArrowPointCommaSlice L F : indexedArrowPointComma L F ⟶ sliceOver F` is cofinal. -/
theorem isCofinal_indexedArrowPointCommaSlice
    {Y : SSet.{u}} [Y.Quasicategory]
    (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    IsCofinal (indexedArrowPointCommaSlice L F) := by
  have : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory (SSet.const F)
  exact isCofinal_of_strictDeformationRetractOver
    (indexedArrowPointCommaSlice L F)
    (indexedArrowPointCommaSection L hId F)
    (indexedArrowPointCommaContraction L hId F)
    (indexedArrowPointCommaSection_slice L hId F)
    (ι₀_indexedArrowPointCommaContraction L hId F)
    (ι₁_indexedArrowPointCommaContraction L hId F)
    (indexedArrowPointCommaContraction_slice L hId F)

/-! ### Part 3: Canonical tautological colimit cone with apex `F` -/

/-- The canonical tautological right cone on `sliceProj F : sliceOver F ⟶ Y` with apex `F`. -/
def sliceTautologicalCone {Y : SSet.{u}} (F : Y _⦋0⦌) :
    simplicialRightCone (sliceOver F) ⟶ Y :=
  (simplicialOvercategoryHomEquiv (SSet.const F) (sliceOver F) (𝟙 (sliceOver F))).val

@[simp, reassoc]
theorem sliceTautologicalCone_diagram {Y : SSet.{u}} (F : Y _⦋0⦌) :
    simplicialRightConeDiagram.app (sliceOver F) ≫ sliceTautologicalCone F = sliceProj F := by
  have h := simplicialOvercategoryProjection_homEquiv
    (SSet.const F : (Δ[0] : SSet.{u}) ⟶ Y) (𝟙 (sliceOver F))
  rw [Category.id_comp] at h
  exact h.symm

@[simp, reassoc]
theorem sliceTautologicalCone_point {Y : SSet.{u}} (F : Y _⦋0⦌) :
    simplicialRightConePoint.app (sliceOver F) ≫ sliceTautologicalCone F = SSet.const F :=
  (simplicialOvercategoryHomEquiv (SSet.const F) (sliceOver F) (𝟙 (sliceOver F))).property

@[simp]
theorem sliceTautologicalCone_vertex {Y : SSet.{u}} (F : Y _⦋0⦌) :
    (sliceTautologicalCone F).app (op ⦋0⦌) (simplicialRightConeVertex (sliceOver F)) = F := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app (sliceOver F) ≫ sliceTautologicalCone F) = F
  rw [sliceTautologicalCone_point, SSet.yonedaEquiv_const]

/-- The canonical tautological cone `sliceTautologicalCone F` on `sliceProj F` is a colimit
diagram, because `sliceOver F` has the final identity vertex `sliceOne F`. -/
theorem isColimitDiagram_sliceTautologicalCone
    {Y : SSet.{u}} [Y.Quasicategory] (F : Y _⦋0⦌) :
    IsColimitDiagram (sliceTautologicalCone F) := by
  have : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory (SSet.const F)
  have hFinal := isFinal_overcategoryVertex_id F
  have hCof : IsCofinal (SSet.const (sliceOne F) : (Δ[0] : SSet.{u}) ⟶ sliceOver F) :=
    isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hFinal.rightAnodyneExtensions_point)
  apply (isColimitDiagram_restrict_iff hCof (sliceTautologicalCone F)).2
  have hrest :
      simplicialJoinBifunctor.map
          ((SSet.const (sliceOne F) : (Δ[0] : SSet.{u}) ⟶ sliceOver F) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        sliceTautologicalCone F =
      (SSet.const F : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Y) := by
    rw [sliceTautologicalCone, ← simplicialOvercategoryHomEquiv_naturality, Category.comp_id,
      ← SSet.yonedaEquiv_symm_zero (sliceOne F), ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    have hid : SSet.yonedaEquiv.symm (Edge.id F).edge = SSet.const F := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) F,
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rw [hid, SSet.comp_const]
  rw [hrest]
  exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) F

/-- The canonical right cone on `indexedArrowPointCommaSource L F` obtained by restricting
`sliceTautologicalCone F` along `indexedArrowPointCommaSlice L F`. -/
def indexedArrowPointCommaSourceCone
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    simplicialRightCone (indexedArrowPointComma L F) ⟶ Y :=
  simplicialRightConeFunctor.map (indexedArrowPointCommaSlice L F) ≫ sliceTautologicalCone F

@[simp, reassoc]
theorem indexedArrowPointCommaSourceCone_diagram
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    simplicialRightConeDiagram.app (indexedArrowPointComma L F) ≫
        indexedArrowPointCommaSourceCone L F =
      indexedArrowPointCommaSlice L F ≫ sliceProj F := by
  rw [indexedArrowPointCommaSourceCone, ← Category.assoc,
    ← simplicialRightConeDiagram.naturality (indexedArrowPointCommaSlice L F),
    Category.assoc, sliceTautologicalCone_diagram]
  rfl

@[simp, reassoc]
theorem indexedArrowPointCommaSourceCone_point
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    simplicialRightConePoint.app (indexedArrowPointComma L F) ≫
        indexedArrowPointCommaSourceCone L F =
      SSet.const F := by
  rw [indexedArrowPointCommaSourceCone, ← Category.assoc,
    ← simplicialRightConePoint.naturality (indexedArrowPointCommaSlice L F)]
  change 𝟙 (Δ[0] : SSet.{u}) ≫ simplicialRightConePoint.app (sliceOver F) ≫
    sliceTautologicalCone F = SSet.const F
  rw [Category.id_comp, sliceTautologicalCone_point]

@[simp]
theorem indexedArrowPointCommaSourceCone_vertex
    {Y : SSet.{u}} (L : Set ((Δ[1] : SSet.{u}) ⟶ Y)) (F : Y _⦋0⦌) :
    (indexedArrowPointCommaSourceCone L F).app (op ⦋0⦌)
      (simplicialRightConeVertex (indexedArrowPointComma L F)) = F := by
  change SSet.yonedaEquiv
    (simplicialRightConePoint.app (indexedArrowPointComma L F) ≫
      indexedArrowPointCommaSourceCone L F) = F
  rw [indexedArrowPointCommaSourceCone_point, SSet.yonedaEquiv_const]

/-- **Bounded density checkpoint:** when `L` contains all identity arrows, the canonical source
cone `indexedArrowPointCommaSourceCone L F` (with literal apex `F`) is a colimit diagram. -/
theorem isColimitDiagram_indexedArrowPointCommaSourceCone
    {Y : SSet.{u}} [Y.Quasicategory]
    (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    IsColimitDiagram (indexedArrowPointCommaSourceCone L F) :=
  (isColimitDiagram_restrict_iff
    (isCofinal_indexedArrowPointCommaSlice L hId F)
    (sliceTautologicalCone F)).1
    (isColimitDiagram_sliceTautologicalCone F)

/-- Existential form of the total-source colimit theorem, witnessed by
`indexedArrowPointCommaSourceCone L F`. -/
theorem exists_colimitDiagram_indexedArrowPointComma_source
    {Y : SSet.{u}} [Y.Quasicategory]
    (L : Set ((Δ[1] : SSet.{u}) ⟶ Y))
    (hId : ∀ U : Y _⦋0⦌, SSet.const (X := Δ[1]) U ∈ L)
    (F : Y _⦋0⦌) :
    ∃ c : simplicialRightCone (indexedArrowPointComma L F) ⟶ Y,
      simplicialRightConeDiagram.app _ ≫ c =
        pullback.snd ((arrowClassFullSubcategory L).ι ≫ arrowEndpoint Y 0) (sliceProj F) ≫
          sliceProj F ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex _) = F ∧ IsColimitDiagram c :=
  ⟨indexedArrowPointCommaSourceCone L F,
    indexedArrowPointCommaSourceCone_diagram L F,
    indexedArrowPointCommaSourceCone_vertex L F,
    isColimitDiagram_indexedArrowPointCommaSourceCone L hId F⟩

end

end HigherToposTheory
