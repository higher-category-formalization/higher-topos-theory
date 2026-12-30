module

public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter6.DiagonalConnectivity
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
public import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
public import HigherToposTheory.Chapter7.PullbackSquareFibres

import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.InfinityToposTruncations
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter6.HypercompletionWhitehead
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LocallyHomotopyDimension
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.KanFiberEquivalence
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.ConnectivityInvariance
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter7.PullbackSquareFibres

/-!
# Connectivity induction in spaces

We record general facts about `n`-connective morphisms in the ∞-category `spaces` of Kan
complexes. They use that `spaces` is an ∞-topos (`isInfinityTopos_spaces`, from
`HigherToposTheory.Chapter6.InfinityToposTruncations`).

1. **Pullback invariance** (`IsPullbackSquare.areHomotopic_left_of_iso_cospan`,
   `IsPullbackSquare.isNConnective_iff_of_iso_cospan`, `IsPullbackSquare.iso_apex_of_equiv_cospan`):
   pullback squares over equivalent cospans have equivalent left sides and apexes.
2. **Fiber detection of connectivity** (`isNConnective_spaces_of_forall_fiber`): a morphism `g : X ⟶ Y`
   of spaces is `m`-connective if every homotopy fiber `fib_y(g) ⟶ *` over a point `y` of `Y` is
   `m`-connective.
3. **Fiber-product connectivity induction** (`isNConnective_spaces_succ_of_forall_fiberProduct`): a
   morphism `f : A ⟶ B` of spaces is `(m + 1)`-connective if it is `0`-connective (surjective on
   `π₀`) and for every pair of points `x, x'` of `A`, the induced morphism of fiber products
   `* ×_A * ⟶ * ×_B *` is `m`-connective.

These supply the space-level induction in the proof of
[HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal HasSimplicialHomotopyInverse arrowEndpoint
  arrowEndpoints cylinderMappingFiber cylinderMappingFiber_kanComplex fixedSourceArrows
  fixedSourceArrowsTarget fixedSourceArrowsInclusion fixedSourceTargetFiberIso
  isPullback_fixedSourceArrowsTarget kanComplex_standardPoint
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms rlp_monomorphisms_sourceEndpoint
  rlp_monomorphisms_fixedSourceArrows_terminal simplicialJoinAssociator_naturality
  simplicialJoinStdIso_zero_zero_inl simplicialJoinStdIso_zero_zero_inr
  exists_edge_of_homotopyCategory_hom nerveJoinIso_inl nerveJoinIso_inr nerveJoinIso_naturality)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 2: Pullback invariance and fiber detection of `IsNConnective` in `spaces` -/

/-- Two Cartesian edges over the same edge in `Fun(Δ¹, C)` with the same target have homotopic
sources. -/
private theorem areHomotopic_source_of_isCartesianEdge {C : SSet.{u}} [C.Quasicategory]
    {E E' : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hE : IsCartesianEdge (arrowEndpoint C 1) E) (hE' : IsCartesianEdge (arrowEndpoint C 1) E')
    (htgt : stdSimplex.δ 0 ≫ E = stdSimplex.δ 0 ≫ E')
    (hbase : E ≫ arrowEndpoint C 1 = E' ≫ arrowEndpoint C 1) :
    AreHomotopic (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)))
      (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E'))) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨τ, hτ₀, hτ₁, hτt⟩ :=
    exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hE' htgt.symm hbase.symm
  have key := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
    (by rw [hτ₀]; exact hE')
  let D := stdSimplex.δ (2 : Fin 3) ≫ τ
  have hDc : IsCartesianEdge (arrowEndpoint C 1) D := key.2 (by rw [hτ₁]; exact hE)
  have hDt : IsEquivalenceEdge (D ≫ arrowEndpoint C 1) := by
    dsimp only [D]
    rw [Category.assoc, hτt, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
    exact isEquivalenceEdge_comp_const (stdSimplex.σ 0) (stdSimplex.δ 1 ≫ E ≫ arrowEndpoint C 1)
  have hD : IsEquivalenceEdge D := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
      (SSet.Edge.mk' (SSet.yonedaEquiv D))).2 ⟨?_, ?_⟩
    · rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
    · exact isIso_homMk_of_edge_eq _ _
        (by rw [SSet.Edge.mk'_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp])
        hDt
  have hsrc : ((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv D) =
      SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hτ₁]
  have htgt' : ((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv D) =
      SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E') := by
    have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 1 ≫ stdSimplex.δ (0 : Fin 3) :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (by decide)
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← Category.assoc, h, Category.assoc, hτ₀]
  let eD : Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E))
      (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E')) :=
    SSet.Edge.mk (SSet.yonedaEquiv D) hsrc htgt'
  have heD : IsIso (homMk eD) := isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv D)) eD rfl hD
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hinv (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
      SSet.functionSpaceVertexEquiv _ C (arrowVertexEquiv C v) = v :=
    Equiv.apply_symm_apply _ v
  rw [hinv, hinv]
  exact ⟨@asIso _ _ _ _ (homMk eD) heD⟩

/-- **Pullback pasting invariance.** If `s₁` and `s₂` are pullback squares sharing the middle
edge `bc`, and `s₃` is a pullback square over the composite bottom edge `ac ≫ cc = ac'`, then the
left side of `s₁` is homotopic to the left side of `s₃`. -/
theorem IsPullbackSquare.areHomotopic_left_pasting {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ s₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₂ : IsPullbackSquare s₂) (hs₃ : IsPullbackSquare s₃) {x a b c b' c' x' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'}
    {xa' : Edge x' a} {xb' : Edge x' b'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (h₃ : IsSquareWithSides s₃ xa' xb' ac' bc')
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    AreHomotopic (SSet.yonedaEquiv.symm xa.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm xa'.edge) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, -, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, -, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain ⟨z₀, z₁, F₃, hF₃, h₃₀, -, h₃₂, h₃₃⟩ :=
    exists_edge_of_square h₃.left h₃.top h₃.bottom h₃.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  obtain rfl : z₁ = w₁ := arrowVertex_ext (h₃₃.symm.trans h₂₃)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₁
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    rw [hF₂, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₂
  have hC₃ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₃.edge) := by
    rw [hF₃, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₃
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hC₂)).1 (by rw [hτ₂]; exact hC₁)
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm F₃.edge := by
    have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
    rw [← Category.assoc, h, Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm,
      F₃.δ_zero_yonedaEquiv_symm]
  have hbase : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F₃.edge ≫ arrowEndpoint C 1 := by
    rw [Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, h₃₂, hedge]
  have hkey := areHomotopic_source_of_isCartesianEdge hE hC₃ htgt hbase
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm v₀ := by
    rw [← Category.assoc, ← stdSimplex_δ_one_δ_two, Category.assoc, hτ₂,
      F₁.δ_one_yonedaEquiv_symm]
  rw [hsrc, F₃.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hkey
  have harr {p q : C _⦋0⦌} {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {e : Edge p q}
      (h : e.edge = (arrowVertexEdge v).edge) :
      arrowVertexEquiv C v = SSet.yonedaEquiv.symm e.edge := by
    rw [arrowVertexEdge_edge_eq] at h
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv.symm h.symm)
  rwa [harr h₁₀, harr h₃₀] at hkey

/-- Pullback squares over equivalent cospans have homotopic left sides. -/
theorem IsPullbackSquare.areHomotopic_left_of_iso_cospan {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ s₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₃ : IsPullbackSquare s₃) {x a b c b' c' x' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'}
    {xa' : Edge x' a} {xb' : Edge x' b'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (h₃ : IsSquareWithSides s₃ xa' xb' ac' bc')
    (hbb : IsIso (homMk bb)) (hcc : IsIso (homMk cc))
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    AreHomotopic (SSet.yonedaEquiv.symm xa.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm xa'.edge) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, -, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, -, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain ⟨z₀, z₁, F₃, hF₃, h₃₀, -, h₃₂, h₃₃⟩ :=
    exists_edge_of_square h₃.left h₃.top h₃.bottom h₃.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  obtain rfl : z₁ = w₁ := arrowVertex_ext (h₃₃.symm.trans h₂₃)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₁
  have hC₃ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₃.edge) := by
    rw [hF₃, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₃
  have hiso {p q p' q' : C _⦋0⦌} {e : Edge p q} {e' : Edge p' q'} (h : e.edge = e'.edge)
      (he : IsIso (homMk e)) : IsEquivalenceEdge (SSet.yonedaEquiv.symm e'.edge) :=
    isIso_homMk_of_edge_eq e _ (h.trans (Equiv.apply_symm_apply _ _).symm) he
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    have hE : IsEquivalenceEdge (SSet.yonedaEquiv.symm F₂.edge) :=
      isEquivalenceEdge_of_arrowEndpoints _ (by rw [hedge]; exact hiso h₂₁ hbb)
        (by rw [hedge]; exact hiso h₂₂ hcc)
    have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
      (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm F₂.edge)))).1 hE).1
    rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hC₂)).1 (by rw [hτ₂]; exact hC₁)
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm F₃.edge := by
    have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
    rw [← Category.assoc, h, Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm,
      F₃.δ_zero_yonedaEquiv_symm]
  have hbase : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F₃.edge ≫ arrowEndpoint C 1 := by
    rw [Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, h₃₂, hedge]
  have hkey := areHomotopic_source_of_isCartesianEdge hE hC₃ htgt hbase
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm v₀ := by
    rw [← Category.assoc, ← stdSimplex_δ_one_δ_two, Category.assoc, hτ₂,
      F₁.δ_one_yonedaEquiv_symm]
  rw [hsrc, F₃.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hkey
  have harr {p q : C _⦋0⦌} {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {e : Edge p q}
      (h : e.edge = (arrowVertexEdge v).edge) :
      arrowVertexEquiv C v = SSet.yonedaEquiv.symm e.edge := by
    rw [arrowVertexEdge_edge_eq] at h
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv.symm h.symm)
  rwa [harr h₁₀, harr h₃₀] at hkey

/-- Pullback squares over equivalent cospans have `n`-connective left sides at the same time. -/
theorem IsPullbackSquare.isNConnective_iff_of_iso_cospan {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ s₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₃ : IsPullbackSquare s₃) {x a b c b' c' x' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'}
    {xa' : Edge x' a} {xb' : Edge x' b'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (h₃ : IsSquareWithSides s₃ xa' xb' ac' bc')
    (hbb : IsIso (homMk bb)) (hcc : IsIso (homMk cc))
    (hac : homMk ac ≫ homMk cc = homMk ac') (n : WithBot (WithTop ℕ)) :
    IsNConnective n xa ↔ IsNConnective n xa' :=
  isNConnective_iff_of_areHomotopic
    (hs₁.areHomotopic_left_of_iso_cospan hs₃ h₁ h₂ h₃ hbb hcc hac) n

/-- Two pullbacks of the same morphism along homotopic edges have `n`-connective left sides at the
same time. -/
private theorem isNConnective_pullback_same_right_iff {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₃ : IsPullbackSquare s₃) {x a b c x' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {xa' : Edge x' a} {xb' : Edge x' b} {ac' : Edge a c}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₃ : IsSquareWithSides s₃ xa' xb' ac' bc)
    (hac : homMk ac = homMk ac') (n : WithBot (WithTop ℕ)) :
    IsNConnective n xa ↔ IsNConnective n xa' := by
  let s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm bc.edge
  have h₂ : IsSquareWithSides s₂ bc (Edge.id b) (Edge.id c) bc := by
    have hconst (z : C _⦋0⦌) : SSet.yonedaEquiv.symm (Edge.id z).edge =
        (SSet.const z : (Δ[1] : SSet.{u}) ⟶ C) := by
      rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        SSet.comp_const]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, lift_fst, Category.id_comp]
    · rw [← Category.assoc, lift_fst, hconst]
      have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm bc.edge = SSet.const b := by
        rw [show (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) by
            rw [stdSimplex.δ_one_eq_const, SSet.comp_const],
          Category.assoc, bc.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      exact h0.symm
    · rw [← Category.assoc, lift_fst, hconst]
      have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm bc.edge = SSet.const c := by
        rw [show (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) by
            rw [stdSimplex.δ_zero_eq_const, SSet.comp_const],
          Category.assoc, bc.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      exact h1.symm
    · rw [← Category.assoc, lift_fst, Category.id_comp]
  exact hs₁.isNConnective_iff_of_iso_cospan hs₃ h₁ h₂ h₃
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
    (by rw [HomotopyCategory.homMk_id, Category.comp_id]; exact hac) n

/-- **Fiber detection of `n`-connectivity in `spaces`.** A morphism `g : X ⟶ Y` of spaces is
`m`-connective if for every point `y` of `Y`, the homotopy fiber of `g` over `y` is
`m`-connective. -/
theorem isNConnective_spaces_of_forall_fiber (m : ℕ) :
    ∀ {X Y : spaces.{u} _⦋0⦌} (g : Edge X Y),
      (∀ y : (spaces.vertexEquiv Y).obj _⦋0⦌,
        ∃ (F : spaces.{u} _⦋0⦌) (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u})
          (fa : Edge F (spaces.ofKan onePointSpace)) (fb : Edge F X)
          (ac : Edge (spaces.ofKan onePointSpace) Y),
          IsPullbackSquare s ∧ IsSquareWithSides s fa fb ac g ∧
            mapπ₀ (spacesHom ac).hom (π₀.mk PUnit.unit) = π₀.mk y ∧
            IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) fa) →
      IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) g := by
  induction m with
  | zero =>
    intro X Y g h
    change IsNConnective (0 : WithBot (WithTop ℕ)) g
    rw [isNConnective_zero_iff, isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
    intro c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    obtain ⟨F, s, fa, fb, ac, -, hsides, hy, hfa⟩ := h y
    have hsurj := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ fa).1
      ((isNConnective_zero_iff fa).1 hfa)
    obtain ⟨z, hz⟩ := hsurj (π₀.mk PUnit.unit)
    refine ⟨mapπ₀ (spacesHom fb).hom z, ?_⟩
    have hsq : homMk fa ≫ homMk ac = homMk fb ≫ homMk g :=
      homMk_comp_eq_of_square hsides.left hsides.top hsides.bottom hsides.right
    have hπ : spacesπ₀.map (homMk ac) (spacesπ₀.map (homMk fa) z) =
        spacesπ₀.map (homMk g) (spacesπ₀.map (homMk fb) z) := by
      have := congrArg (fun φ : HomotopyCategory.mk F ⟶ HomotopyCategory.mk Y ↦
        spacesπ₀.map φ z) hsq
      rw [Functor.map_comp, Functor.map_comp] at this
      exact this
    rw [spacesπ₀_map_homMk, spacesπ₀_map_homMk, spacesπ₀_map_homMk, spacesπ₀_map_homMk] at hπ
    rw [← hπ, hz, hy]
  | succ m ih =>
    intro X Y g h
    have hC := isInfinityTopos_spaces.{u}.connectivityAmbient
    have h0 : IsEffectiveEpimorphism g := by
      rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
      intro c
      obtain ⟨y, rfl⟩ := π₀.mk_surjective c
      obtain ⟨F, s, fa, fb, ac, -, hsides, hy, hfa⟩ := h y
      have hsurj := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ fa).1
        ((isNConnective_coe_iff fa _).1 hfa).1
      obtain ⟨z, hz⟩ := hsurj (π₀.mk PUnit.unit)
      refine ⟨mapπ₀ (spacesHom fb).hom z, ?_⟩
      have hsq : homMk fa ≫ homMk ac = homMk fb ≫ homMk g :=
        homMk_comp_eq_of_square hsides.left hsides.top hsides.bottom hsides.right
      have hπ : spacesπ₀.map (homMk ac) (spacesπ₀.map (homMk fa) z) =
          spacesπ₀.map (homMk g) (spacesπ₀.map (homMk fb) z) := by
        have := congrArg (fun φ : HomotopyCategory.mk F ⟶ HomotopyCategory.mk Y ↦
          spacesπ₀.map φ z) hsq
        rw [Functor.map_comp, Functor.map_comp] at this
        exact this
      rw [spacesπ₀_map_homMk, spacesπ₀_map_homMk, spacesπ₀_map_homMk, spacesπ₀_map_homMk] at hπ
      rw [← hπ, hz, hy]
    let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have : twoPoints.{u + 1}.Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
    obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory Y twoPoints.{u + 1}
      (SSet.const (overcategoryVertex g))
    obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
    refine (hC.isNConnective_succ_iff hκ hlim m).2 ⟨h0, ?_⟩
    -- Show the diagonal `δ_g : X ⟶ X ×_Y X` is `m`-connective by testing its fibers.
    let δ := hκ.apexEdge.map (simplicialOvercategoryProjection _)
    refine ih δ fun p₀ ↦ ?_
    obtain ⟨p, hp⟩ := exists_edge_onePointSpace _ p₀
    let a₁ := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints.{u + 1} ≫ q)
    let struc : Edge ((simplicialOvercategoryProjection (SSet.const Y)).app (op ⦋0⦌) a₁) Y :=
      overVertexEdgeStruct Y a₁
    obtain ⟨y, hy⟩ : ∃ y : Edge (spaces.ofKan onePointSpace) Y,
        homMk y = homMk p ≫ homMk struc :=
      exists_edge_of_homotopyCategory_hom (homMk p ≫ homMk struc)
    obtain ⟨P⟩ := nonempty_slicePullback hC.isCartesianFibration y
    -- `g_y` is `(m + 1)`-connective because it is the fiber of `g` over `y`.
    let gy := overVertexEdgeStruct (spaces.ofKan onePointSpace)
      (P.functor.app (op ⦋0⦌) (overcategoryVertex g))
    have hgy : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) gy := by
      let y₀ : (spaces.vertexEquiv Y).obj _⦋0⦌ := (spacesHom y).hom.app (op ⦋0⦌) PUnit.unit
      obtain ⟨F, s, fa, fb, ac, hs, hsides, hy₀, hfa⟩ := h y₀
      have hPsq : IsSquareWithSides (P.objectSquare (overcategoryVertex g)) gy
          ((P.edge (overcategoryVertex g)).ofEq rfl
            (simplicialOvercategoryProjection_overcategoryVertex g)) y g := by
        refine ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor _,
          (P.objectSquare_zero _).symm, (P.objectSquare_one _).symm, ?_⟩
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct _, overVertexEdgeStruct_overcategoryVertex]
      have hyac : homMk ac = homMk y :=
        homMk_eq_of_π₀_mk_eq ac y (hy₀.trans rfl)
      exact (isNConnective_pullback_same_right_iff hs (P.isPullbackSquare_objectSquare _)
        hsides hPsq hyac _).1 hfa
    -- The diagonal of `g_y` is `m`-connective.
    let : (simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hlimP : IsLimitDiagram (q ≫ P.functor) := P.isLimitDiagram_comp_functor hlim
    have hκP : IsConstantConeMorphism (P.functor.app (op ⦋0⦌) (overcategoryVertex g))
        (q ≫ P.functor) (κ ≫ P.functor) := hκ.comp P.functor
    have hδy : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (hκP.apexEdge.map (simplicialOvercategoryProjection _)) := by
      have hEdgeEq : ∀ {v₁ v₂} (hv : v₁ = v₂)
          (h₁ : IsConstantConeMorphism v₁ (q ≫ P.functor) (κ ≫ P.functor)),
          (hv ▸ h₁ : IsConstantConeMorphism v₂ (q ≫ P.functor) (κ ≫ P.functor)).apexEdge.edge =
            h₁.apexEdge.edge := by
        rintro _ _ rfl _
        rfl
      have hκP' : IsConstantConeMorphism (overcategoryVertex gy) (q ≫ P.functor) (κ ≫ P.functor) :=
        (overcategoryVertex_overVertexEdgeStruct _ _).symm ▸ hκP
      have h' := (hC.isNConnective_succ_iff (s := gy) hκP' hlimP m).1 hgy
      exact (isNConnective_iff_of_edge_eq
        (f := hκP'.apexEdge.map (simplicialOvercategoryProjection _))
        (f' := hκP.apexEdge.map (simplicialOvercategoryProjection _))
        (congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌))
          (hEdgeEq (overcategoryVertex_overVertexEdgeStruct _ _).symm hκP)) _).1 h'.2
    -- Lift `p : * ⟶ X ×_Y X` to `p' : * ⟶ P.functor(X ×_Y X)`.
    obtain ⟨p'hom, hp'₁, hp'₂⟩ := (P.isPullbackSquare_objectSquare a₁).exists_hom
      (P.yonedaEquiv_symm_overVertexEdgeStruct_functor a₁) (P.objectSquare_zero a₁).symm
      (P.objectSquare_one a₁).symm (P.yonedaEquiv_symm_overVertexEdgeStruct a₁)
      (𝟙 _) (homMk p) (by rw [Category.id_comp, hy])
    obtain ⟨p', hp'⟩ : ∃ p' : Edge (spaces.ofKan onePointSpace)
        ((simplicialOvercategoryProjection (SSet.const (spaces.ofKan onePointSpace))).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) a₁)),
        homMk p' = p'hom :=
      exists_edge_of_homotopyCategory_hom p'hom
    obtain ⟨Q⟩ := nonempty_slicePullback hC.isCartesianFibration p'
    -- Pulling back `δ_y` along `p'` preserves `m`-connectivity and gives the fiber of `δ` over `p`.
    let δy := (hκ.apexEdge.map P.functor).map (simplicialOvercategoryProjection _)
    have hδy' : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) δy :=
      (isNConnective_iff_of_edge_eq (f := hκP.apexEdge.map (simplicialOvercategoryProjection _))
        (f' := δy)
        (congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌))
          (hκ.apexEdge_comp_edge P.functor)) _).1 hδy
    have hfib : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (overVertexEdgeStruct (spaces.ofKan onePointSpace)
          (Q.functor.app (op ⦋0⦌) (overcategoryVertex δy))) :=
      hC.isNConnective_functor Q (overcategoryVertex δy)
        ((isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex δy) _).2 hδy')
    -- Paste the pullback square of `Q` with the morphism pullback square of `P`!
    obtain ⟨R⟩ := nonempty_slicePullback hC.isCartesianFibration p
    have hPmor : IsPullbackSquare (P.morphismSquare (SSet.yonedaEquiv.symm hκ.apexEdge.edge)) :=
      P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm hκ.apexEdge.edge)
    have hRfib : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
        (overVertexEdgeStruct (spaces.ofKan onePointSpace)
          (R.functor.app (op ⦋0⦌) (overcategoryVertex δ))) := by
      have hp'edge : homMk p' ≫ homMk (P.edge a₁) = homMk p := by
        rw [hp']
        exact hp'₂
      let sQ := Q.objectSquare (overcategoryVertex δy)
      let sP := (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
        P.morphismSquare (SSet.yonedaEquiv.symm hκ.apexEdge.edge)
      let sR := R.objectSquare (overcategoryVertex δ)
      have hsP : IsPullbackSquare sP := (isPullbackSquare_swap _).2 hPmor
      have hQsq : IsSquareWithSides sQ
          (overVertexEdgeStruct (spaces.ofKan onePointSpace)
            (Q.functor.app (op ⦋0⦌) (overcategoryVertex δy)))
          ((Q.edge (overcategoryVertex δy)).ofEq rfl
            (simplicialOvercategoryProjection_overcategoryVertex δy))
          p' δy := by
        refine ⟨Q.yonedaEquiv_symm_overVertexEdgeStruct_functor _,
          (Q.objectSquare_zero _).symm, (Q.objectSquare_one _).symm, ?_⟩
        rw [← Q.yonedaEquiv_symm_overVertexEdgeStruct _, overVertexEdgeStruct_overcategoryVertex]
      have hPsq : IsSquareWithSides sP δy (P.edge (overcategoryVertex g)) (P.edge a₁) δ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_map_functor]
        · rw [← Category.assoc, lift_braiding_hom, P.morphismSquare_fst]
          rw [SlicePullback.edge_app_zero hκ.apexEdge, P.yonedaEquiv_symm_edge]
        · rw [← Category.assoc, lift_braiding_hom, P.morphismSquare_fst]
          rw [SlicePullback.edge_app_one hκ.apexEdge, P.yonedaEquiv_symm_edge]
        · rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_map_projection]
      have hRsq : IsSquareWithSides sR
          (overVertexEdgeStruct (spaces.ofKan onePointSpace)
            (R.functor.app (op ⦋0⦌) (overcategoryVertex δ)))
          ((R.edge (overcategoryVertex δ)).ofEq rfl
            (simplicialOvercategoryProjection_overcategoryVertex δ))
          p δ := by
        refine ⟨R.yonedaEquiv_symm_overVertexEdgeStruct_functor _,
          (R.objectSquare_zero _).symm, (R.objectSquare_one _).symm, ?_⟩
        rw [← R.yonedaEquiv_symm_overVertexEdgeStruct _, overVertexEdgeStruct_overcategoryVertex]
      exact (isNConnective_iff_of_areHomotopic
        ((Q.isPullbackSquare_objectSquare _).areHomotopic_left_pasting hsP
          (R.isPullbackSquare_objectSquare _) hQsq hPsq hRsq hp'edge) _).1 hfib
    refine ⟨_, R.objectSquare (overcategoryVertex δ),
      overVertexEdgeStruct _ (R.functor.app (op ⦋0⦌) (overcategoryVertex δ)),
      (R.edge (overcategoryVertex δ)).ofEq rfl
        (simplicialOvercategoryProjection_overcategoryVertex δ),
      p, R.isPullbackSquare_objectSquare _, ?_, ?_, hRfib⟩
    · refine ⟨R.yonedaEquiv_symm_overVertexEdgeStruct_functor _,
        (R.objectSquare_zero _).symm, (R.objectSquare_one _).symm, ?_⟩
      rw [← R.yonedaEquiv_symm_overVertexEdgeStruct _, overVertexEdgeStruct_overcategoryVertex]
    · exact congrArg π₀.mk hp

/-! ### Section 3: Fiber-product connectivity induction in `spaces` -/

section FiberProductInduction

/-- The induced map on fixed-endpoint cylinder mapping fibers for a morphism of simplicial sets. -/
private def cylinderMappingFiberMap {E B : SSet.{u}} (p : E ⟶ B) (e e' : E _⦋0⦌) :
    cylinderMappingFiber e e' ⟶ cylinderMappingFiber (p.app (op ⦋0⦌) e) (p.app (op ⦋0⦌) e') :=
  (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _).symm
    ⟨(LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e' (𝟙 _)).val ≫ p, by
      constructor
      · rw [← Category.assoc,
          (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e' (𝟙 _)).property.1,
          SSet.const_comp]
      · rw [← Category.assoc,
          (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e' (𝟙 _)).property.2,
          SSet.const_comp]⟩

private theorem cylinderMappingFiberHomEquiv_map {T E B : SSet.{u}} (p : E ⟶ B) (e e' : E _⦋0⦌)
    (a : T ⟶ cylinderMappingFiber e e') :
    (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _
      (a ≫ cylinderMappingFiberMap p e e')).val =
      (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e' a).val ≫ p := by
  rw [LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality,
    cylinderMappingFiberMap, Equiv.apply_symm_apply, ← Category.assoc,
    ← LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality, Category.comp_id]

/-- Every simplex of `∂Δ[1]` is constant at `0` or constant at `1`. -/
private theorem boundaryOne_const_or {n : SimplexCategory} (s : (∂Δ[1] : SSet.{u}).obj (op n)) :
    (∀ i, (stdSimplex.objEquiv s.val).toOrderHom i = 0) ∨
      (∀ i, (stdSimplex.objEquiv s.val).toOrderHom i = 1) := by
  have hs : ∃ j : Fin 2, j ∉ Set.range (stdSimplex.objEquiv s.val).toOrderHom := by
    have h := (SSet.mem_boundary_iff_notMem_range (n := 1) (d := n.len) s.val).1 s.property
    obtain ⟨j, hj⟩ := h
    exact ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hs
  fin_cases j
  · right
    intro i
    have hi : (stdSimplex.objEquiv s.val).toOrderHom i ≠ 0 := fun h ↦ hj ⟨i, h⟩
    generalize hval : (stdSimplex.objEquiv s.val).toOrderHom i = k at hi ⊢
    fin_cases k
    · exact (hi rfl).elim
    · rfl
  · left
    intro i
    have hi : (stdSimplex.objEquiv s.val).toOrderHom i ≠ 1 := fun h ↦ hj ⟨i, h⟩
    generalize hval : (stdSimplex.objEquiv s.val).toOrderHom i = k at hi ⊢
    fin_cases k
    · rfl
    · exact (hi rfl).elim

/-- A pair of maps `f₀, f₁ : T ⟶ X` defines a map `∂Δ[1] ⊗ T ⟶ X` sending the `0`-vertex copy of
`T` via `f₀` and the `1`-vertex copy via `f₁`. -/
private def boundaryOneMap {T X : SSet.{u}} (f₀ f₁ : T ⟶ X) :
    (∂Δ[1] : SSet.{u}) ⊗ T ⟶ X where
  app n := TypeCat.ofHom fun p ↦
    if (stdSimplex.objEquiv p.1.val).toOrderHom (0 : Fin (n.unop.len + 1)) = 0 then
      f₀.app n p.2
    else
      f₁.app n p.2
  naturality m n φ := by
    ext ⟨s, t⟩
    rcases boundaryOne_const_or s with h0 | h1
    · have h0' : (stdSimplex.objEquiv (((∂Δ[1] : SSet.{u}).map φ s).val)).toOrderHom
          (0 : Fin (n.unop.len + 1)) = 0 := h0 _
      have hnat := ConcreteCategory.congr_hom (f₀.naturality φ) t
      change (if (stdSimplex.objEquiv (((∂Δ[1] : SSet.{u}).map φ s).val)).toOrderHom
          (0 : Fin (n.unop.len + 1)) = 0 then f₀.app n (T.map φ t) else f₁.app n (T.map φ t)) =
        X.map φ (if (stdSimplex.objEquiv s.val).toOrderHom (0 : Fin (m.unop.len + 1)) = 0 then
          f₀.app m t else f₁.app m t)
      rw [ite_eq_left h0', ite_eq_left (h0 _)]
      exact hnat
    · have h1' : (stdSimplex.objEquiv (((∂Δ[1] : SSet.{u}).map φ s).val)).toOrderHom
          (0 : Fin (n.unop.len + 1)) = 1 := h1 _
      have hnat := ConcreteCategory.congr_hom (f₁.naturality φ) t
      change (if (stdSimplex.objEquiv (((∂Δ[1] : SSet.{u}).map φ s).val)).toOrderHom
          (0 : Fin (n.unop.len + 1)) = 0 then f₀.app n (T.map φ t) else f₁.app n (T.map φ t)) =
        X.map φ (if (stdSimplex.objEquiv s.val).toOrderHom (0 : Fin (m.unop.len + 1)) = 0 then
          f₀.app m t else f₁.app m t)
      rw [ite_eq_right (by rw [h1']; decide), ite_eq_right (by rw [h1]; decide)]
      exact hnat

private theorem boundaryOneMap_natural_left {T T' X : SSet.{u}} (j : T ⟶ T') (f₀ f₁ : T' ⟶ X) :
    ((∂Δ[1] : SSet.{u}) ◁ j) ≫ boundaryOneMap f₀ f₁ = boundaryOneMap (j ≫ f₀) (j ≫ f₁) := by
  ext n ⟨s, t⟩
  rcases boundaryOne_const_or s with h0 | h1
  · change (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _) =
      (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _)
    rw [ite_eq_left (h0 _), ite_eq_left (h0 _)]
    rfl
  · change (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _) =
      (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _)
    rw [ite_eq_right (by rw [h1]; decide), ite_eq_right (by rw [h1]; decide)]
    rfl

private theorem boundaryOneMap_natural_right {T X Y : SSet.{u}} (f₀ f₁ : T ⟶ X) (p : X ⟶ Y) :
    boundaryOneMap f₀ f₁ ≫ p = boundaryOneMap (f₀ ≫ p) (f₁ ≫ p) := by
  ext n ⟨s, t⟩
  rcases boundaryOne_const_or s with h0 | h1
  · change p.app n (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _) =
      (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _)
    rw [ite_eq_left (h0 _), ite_eq_left (h0 _)]
    rfl
  · change p.app n (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _) =
      (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _)
    rw [ite_eq_right (by rw [h1]; decide), ite_eq_right (by rw [h1]; decide)]
    rfl

private theorem boundaryOneMap_eq_of_endpoints {T X : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⊗ T ⟶ X) :
    ((SSet.boundary 1).ι ▷ T) ≫ g =
      boundaryOneMap (LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 T ≫ g)
        (LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 T ≫ g) := by
  ext n ⟨s, t⟩
  rcases boundaryOne_const_or s with h0 | h1
  · have hs : s.val = (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : T ⟶ Δ[1]).app n t := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      exact congrArg Fin.val (h0 i)
    change g.app n (s.val, t) = (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _)
    rw [ite_eq_left (h0 _)]
    exact congrArg (g.app n) (Prod.ext hs rfl)
  · have hs : s.val = (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : T ⟶ Δ[1]).app n t := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      exact congrArg Fin.val (h1 i)
    change g.app n (s.val, t) = (if (stdSimplex.objEquiv s.val).toOrderHom _ = 0 then _ else _)
    rw [ite_eq_right (by rw [h1]; decide)]
    exact congrArg (g.app n) (Prod.ext hs rfl)

private theorem leftCylinderEndpoint_eq_of_boundaryOneMap {T X : SSet.{u}}
    {f₀ f₁ : T ⟶ X} {L : (Δ[1] : SSet.{u}) ⊗ T ⟶ X}
    (hL : ((SSet.boundary 1).ι ▷ T) ≫ L = boundaryOneMap f₀ f₁) :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 T ≫ L = f₀ ∧
      LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 T ≫ L = f₁ := by
  constructor
  · ext ⟨⟨d⟩⟩ t
    let s₀ : (∂Δ[1] : SSet.{u}) _⦋d⦌ :=
      ⟨(SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : T ⟶ Δ[1]).app (op ⦋d⦌) t,
        (SSet.mem_boundary_iff_notMem_range (n := 1) (d := d) _).2
          ⟨(1 : Fin 2), fun ⟨i, hi⟩ ↦ by
            have : (0 : Fin 2) = (1 : Fin 2) := hi
            exact Fin.zero_ne_one this⟩⟩
    have h := congrFun (congrArg (fun k : ((∂Δ[1] : SSet.{u}) ⊗ T) _⦋d⦌ ⟶ X _⦋d⦌ ↦ (k : _ → _))
      (NatTrans.congr_app hL (op ⦋d⦌))) (s₀, t)
    change L.app (op ⦋d⦌) (s₀.val, t) =
      (if (stdSimplex.objEquiv s₀.val).toOrderHom (0 : Fin (d + 1)) = 0 then
        f₀.app (op ⦋d⦌) t else f₁.app (op ⦋d⦌) t) at h
    have hs0 : (stdSimplex.objEquiv s₀.val).toOrderHom (0 : Fin (d + 1)) = 0 := rfl
    rw [ite_eq_left hs0] at h
    exact h
  · ext ⟨⟨d⟩⟩ t
    let s₁ : (∂Δ[1] : SSet.{u}) _⦋d⦌ :=
      ⟨(SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : T ⟶ Δ[1]).app (op ⦋d⦌) t,
        (SSet.mem_boundary_iff_notMem_range (n := 1) (d := d) _).2
          ⟨(0 : Fin 2), fun ⟨i, hi⟩ ↦ by
            have : (1 : Fin 2) = (0 : Fin 2) := hi
            exact Fin.zero_ne_one this.symm⟩⟩
    have h := congrFun (congrArg (fun k : ((∂Δ[1] : SSet.{u}) ⊗ T) _⦋d⦌ ⟶ X _⦋d⦌ ↦ (k : _ → _))
      (NatTrans.congr_app hL (op ⦋d⦌))) (s₁, t)
    change L.app (op ⦋d⦌) (s₁.val, t) =
      (if (stdSimplex.objEquiv s₁.val).toOrderHom (0 : Fin (d + 1)) = 0 then
        f₀.app (op ⦋d⦌) t else f₁.app (op ⦋d⦌) t) at h
    have hs1 : (stdSimplex.objEquiv s₁.val).toOrderHom (0 : Fin (d + 1)) ≠ 0 := by
      change (1 : Fin 2) ≠ 0; decide
    rw [ite_eq_right hs1] at h
    exact h

/-- Endpoint evaluation `(ev₀, ev₁) : Fun(Δ¹, X) ⟶ X × X` is a Kan fibration for every Kan
complex `X`. -/
private theorem fibration_arrowEndpoints (X : SSet.{u}) [X.KanComplex] :
    Fibration (arrowEndpoints X) := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro A A' j hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let u' : (Δ[1] : SSet.{u}) ⊗ A ⟶ X := uncurry u
  let v₀ : A' ⟶ X := v ≫ fst X X
  let v₁ : A' ⟶ X := v ≫ snd X X
  let w : (∂Δ[1] : SSet.{u}) ⊗ A' ⟶ X := boundaryOneMap v₀ v₁
  have hcomm : ((SSet.boundary 1).ι ▷ A) ≫ u' = ((∂Δ[1] : SSet.{u}) ◁ j) ≫ w := by
    rw [boundaryOneMap_natural_left, boundaryOneMap_eq_of_endpoints]
    have h0 : j ≫ v₀ = LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 A ≫ u' := by
      rw [← LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
      dsimp only [v₀]
      rw [← Category.assoc, ← sq.w, Category.assoc, arrowEndpoints, lift_fst]
    have h1 : j ≫ v₁ = LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 A ≫ u' := by
      rw [← LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
      dsimp only [v₁]
      rw [← Category.assoc, ← sq.w, Category.assoc, arrowEndpoints, lift_snd]
    rw [h0, h1]
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (SSet.boundary 1).ι j
  let d : pp.pt ⟶ X := pp.isPushout.desc u' w hcomm
  have hj_anod : anodyneExtensions j := by
    rw [anodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ hj
  have hpp : anodyneExtensions pp.ι := SSet.anodyneExtensions_pushoutObjObjι pp hj_anod
  have hsq : CommSq d pp.ι (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨⟨l⟩⟩ := (hpp (terminal.from X)
    ((HomotopicalAlgebra.fibration_iff _).1 (inferInstance : Fibration (terminal.from X)))).sq_hasLift hsq
  have hl_left : ((Δ[1] : SSet.{u}) ◁ j) ≫ l.l = u' := by
    have h := congrArg (pp.inl ≫ ·) l.fac_left
    change (((curriedTensor SSet.{u}).obj Δ[1]).map j) ≫ l.l = u'
    simpa only [← Category.assoc, pp.inl_ι, d, pp.isPushout.inl_desc] using h
  have hl_bdry : ((SSet.boundary 1).ι ▷ A') ≫ l.l = w := by
    have h := congrArg (pp.inr ≫ ·) l.fac_left
    change (((curriedTensor SSet.{u}).map (SSet.boundary 1).ι).app A') ≫ l.l = w
    simpa only [← Category.assoc, pp.inr_ι, d, pp.isPushout.inr_desc] using h
  have ⟨hl0, hl1⟩ := leftCylinderEndpoint_eq_of_boundaryOneMap hl_bdry
  refine ⟨⟨{ l := curry l.l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hl_left]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, arrowEndpoints, lift_fst, LeanFormalizations.Quasicategories.curry_arrowEndpoint, hl0]
    · rw [Category.assoc, arrowEndpoints, lift_snd, LeanFormalizations.Quasicategories.curry_arrowEndpoint, hl1]

/-- For a Kan fibration `p : E ⟶ B`, the induced map on fixed-endpoint path spaces is a Kan
fibration. -/
private theorem fibration_cylinderMappingFiberMap {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (e e' : E _⦋0⦌) : Fibration (cylinderMappingFiberMap p e e') := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro A A' j hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let u' := LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e' u
  let v' := LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv
    (p.app (op ⦋0⦌) e) (p.app (op ⦋0⦌) e') v
  let w : (∂Δ[1] : SSet.{u}) ⊗ A' ⟶ E := boundaryOneMap (SSet.const e) (SSet.const e')
  have hcomm : ((SSet.boundary 1).ι ▷ A) ≫ u'.val = ((∂Δ[1] : SSet.{u}) ◁ j) ≫ w := by
    rw [boundaryOneMap_natural_left, SSet.comp_const, SSet.comp_const,
      boundaryOneMap_eq_of_endpoints, u'.property.1, u'.property.2]
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (SSet.boundary 1).ι j
  let d : pp.pt ⟶ E := pp.isPushout.desc u'.val w hcomm
  have hsq : CommSq d pp.ι p v'.val := ⟨by
    apply pp.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc, pp.inl_ι]
      have h := congrArg (fun a ↦
        (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _ a).val) sq.w
      rw [cylinderMappingFiberHomEquiv_map,
        LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality] at h
      exact h
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc,
        pp.inr_ι, boundaryOneMap_natural_right, SSet.const_comp, SSet.const_comp]
      change _ = ((SSet.boundary 1).ι ▷ A') ≫ v'.val
      rw [boundaryOneMap_eq_of_endpoints, v'.property.1, v'.property.2]⟩
  have hj_anod : anodyneExtensions j := by
    rw [anodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ hj
  have hpp : anodyneExtensions pp.ι := SSet.anodyneExtensions_pushoutObjObjι pp hj_anod
  obtain ⟨⟨l⟩⟩ := (hpp p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)).sq_hasLift hsq
  have hl_left : ((Δ[1] : SSet.{u}) ◁ j) ≫ l.l = u'.val := by
    have h := congrArg (pp.inl ≫ ·) l.fac_left
    change (((curriedTensor SSet.{u}).obj Δ[1]).map j) ≫ l.l = u'.val
    simpa only [← Category.assoc, pp.inl_ι, d, pp.isPushout.inl_desc] using h
  have hl_bdry : ((SSet.boundary 1).ι ▷ A') ≫ l.l = w := by
    have h := congrArg (pp.inr ≫ ·) l.fac_left
    change (((curriedTensor SSet.{u}).map (SSet.boundary 1).ι).app A') ≫ l.l = w
    simpa only [← Category.assoc, pp.inr_ι, d, pp.isPushout.inr_desc] using h
  have ⟨hl0, hl1⟩ := leftCylinderEndpoint_eq_of_boundaryOneMap hl_bdry
  let liftMap : A' ⟶ cylinderMappingFiber e e' :=
    (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e').symm ⟨l.l, hl0, hl1⟩
  refine ⟨⟨{ l := liftMap, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e').injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality,
      Equiv.apply_symm_apply]
    exact hl_left
  · apply (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    rw [cylinderMappingFiberHomEquiv_map, Equiv.apply_symm_apply]
    exact l.fac_right

/-- The constant path at `b`, viewed in `cylinderMappingFiber (p e) (p e')` when `p e = b = p e'`. -/
private def constPathVertexEq {E B : SSet.{u}} (p : E ⟶ B) {b : B _⦋0⦌} {e e' : E _⦋0⦌}
    (he : p.app (op ⦋0⦌) e = b) (he' : p.app (op ⦋0⦌) e' = b) :
    (cylinderMappingFiber (p.app (op ⦋0⦌) e) (p.app (op ⦋0⦌) e')) _⦋0⦌ :=
  SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _).symm
    ⟨SSet.const b, by rw [SSet.comp_const, he], by rw [SSet.comp_const, he']⟩)

/-- The path space `cylinderMappingFiber x x'` in the strict fiber `F_b = pullback p (const b)`
is isomorphic to the strict fiber of `cylinderMappingFiberMap p e e'` over the constant path at
`b`. -/
private def cylinderMappingFiberPullbackIso {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌)
    (x x' : (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌)
    {e e' : E _⦋0⦌}
    (hx : (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) x = e)
    (hx' : (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).app (op ⦋0⦌) x' = e')
    (he : p.app (op ⦋0⦌) e = b) (he' : p.app (op ⦋0⦌) e' = b) :
    cylinderMappingFiber x x' ≅
      pullback (cylinderMappingFiberMap p e e')
        (SSet.const (constPathVertexEq p he he') : (Δ[0] : SSet.{u}) ⟶ _) := by
  subst hx hx'
  let Fb := pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  let π : Fb ⟶ E := pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  let cB := constPathVertexEq p he he'
  have hconst_cB (T : SSet.{u}) :
      (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _
        (SSet.const cB : T ⟶ _)).val = SSet.const b := by
    have h0 : (SSet.const cB : T ⟶ _) = stdSimplex.isTerminalObj₀.from T ≫
        SSet.yonedaEquiv.symm cB := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [h0, LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality,
      show SSet.yonedaEquiv.symm cB =
        (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _).symm
          ⟨SSet.const b, by rw [SSet.comp_const, he], by rw [SSet.comp_const, he']⟩ from
        Equiv.symm_apply_apply _ _,
      Equiv.apply_symm_apply, SSet.comp_const]
  let toPb : cylinderMappingFiber x x' ⟶
      pullback (cylinderMappingFiberMap p (π.app (op ⦋0⦌) x) (π.app (op ⦋0⦌) x'))
        (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ _) :=
    pullback.lift (cylinderMappingFiberMap π x x') (stdSimplex.isTerminalObj₀.from _) (by
      apply (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _).injective
      apply Subtype.ext
      rw [cylinderMappingFiberHomEquiv_map, ← Category.id_comp (cylinderMappingFiberMap π x x'),
        cylinderMappingFiberHomEquiv_map, Category.assoc, pullback.condition, SSet.comp_const,
        SSet.comp_const, SSet.comp_const, hconst_cB])
  let pb := pullback (cylinderMappingFiberMap p (π.app (op ⦋0⦌) x) (π.app (op ⦋0⦌) x'))
    (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ _)
  let pbMap : (Δ[1] : SSet.{u}) ⊗ pb ⟶ Fb :=
    pullback.lift
      (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _
        (pullback.fst (cylinderMappingFiberMap p (π.app (op ⦋0⦌) x) (π.app (op ⦋0⦌) x'))
          (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ _))).val
      (stdSimplex.isTerminalObj₀.from _)
      (by
        have h := congrArg (fun a ↦
          (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _ a).val)
          (pullback.condition (f := cylinderMappingFiberMap p (π.app (op ⦋0⦌) x) (π.app (op ⦋0⦌) x'))
            (g := (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ _)))
        rw [cylinderMappingFiberHomEquiv_map, SSet.comp_const, hconst_cB] at h
        rw [h, SSet.comp_const])
  let fromPb : pb ⟶ cylinderMappingFiber x x' :=
    (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv x x').symm
      ⟨pbMap,
        by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst,
              (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _ _).property.1,
              SSet.const_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
        by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst,
              (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _ _).property.2,
              SSet.const_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨toPb, fromPb, ?_, ?_⟩
  · apply (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv x x').injective
    apply Subtype.ext
    rw [LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality,
      Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst,
        ← LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality,
        pullback.lift_fst, ← Category.id_comp (cylinderMappingFiberMap π x x'),
        cylinderMappingFiberHomEquiv_map]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv _ _).injective
      apply Subtype.ext
      rw [cylinderMappingFiberHomEquiv_map, Equiv.apply_symm_apply, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! #### Detecting morphisms out of a final object in `Fun(Δ¹, C)` on sources -/

/-- The constant-arrow functor `C ⟶ Fun(Δ¹, C)`. -/
private def constArrow (C : SSet.{u}) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (snd (Δ[1] : SSet.{u}) C)

private theorem constArrow_arrowEndpoint (C : SSet.{u}) (i : Fin 2) :
    constArrow C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [constArrow, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
    LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_snd]

private theorem intervalMin_zero_right :
    SSet.ι₀ ≫ HigherToposTheory.intervalMin.{u} =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  ext n s
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
  exact congrArg Fin.val (min_eq_right (Fin.zero_le ((stdSimplex.objEquiv s).toOrderHom i)))

private theorem intervalMin_one_right :
    SSet.ι₁ ≫ HigherToposTheory.intervalMin.{u} = 𝟙 (Δ[1] : SSet.{u}) := by
  ext n s
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
  exact congrArg Fin.val (min_eq_left (Fin.le_last ((stdSimplex.objEquiv s).toOrderHom i)))

/-- The counit cylinder `(ev₀ ≫ constArrow) ⟶ 𝟙 (Fun(Δ¹, C))` induced by `intervalMin`. -/
private def arrowCounitCylinder (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ HigherToposTheory.intervalMin)
    (snd _ _ ≫ fst _ _) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C)

private theorem arrowCounitCylinder_ι₀ (C : SSet.{u}) :
    SSet.ι₀ ≫ arrowCounitCylinder C = arrowEndpoint C 0 ≫ constArrow C := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  apply uncurry_injective
  dsimp only [arrowCounitCylinder, constArrow]
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
  have hmin : (Δ[1] ◁ SSet.ι₀) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      HigherToposTheory.intervalMin) (snd _ _ ≫ fst _ _) =
      snd (Δ[1] : SSet.{u}) A ≫ LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 A := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have h : (Δ[1] ◁ SSet.ι₀) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
          fst (Δ[1] : SSet.{u}) A ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.ι₀, SSet.comp_const]
      rw [h, Category.assoc, intervalMin_zero_right, SSet.comp_const, Category.assoc,
        LeanFormalizations.Quasicategories.leftCylinderEndpoint, lift_fst, SSet.comp_const]
    · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  rw [← Category.assoc, hmin, Category.assoc]
  rfl

private theorem arrowCounitCylinder_ι₁ (C : SSet.{u}) :
    SSet.ι₁ ≫ arrowCounitCylinder C = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj C) := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  apply uncurry_injective
  dsimp only [arrowCounitCylinder]
  rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
  have hmin : (Δ[1] ◁ SSet.ι₁) ≫ lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      HigherToposTheory.intervalMin) (snd _ _ ≫ fst _ _) = 𝟙 (Δ[1] ⊗ A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have h : (Δ[1] ◁ SSet.ι₁) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
          fst (Δ[1] : SSet.{u}) A ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.ι₁, SSet.comp_const]
      rw [h, Category.assoc, intervalMin_one_right, Category.comp_id]
      exact (Category.id_comp _).symm
    · simp
  rw [← Category.assoc, hmin, Category.id_comp]

private theorem constArrow_arrowCounitCylinder (C : SSet.{u}) :
    (constArrow C ▷ (Δ[1] : SSet.{u})) ≫ arrowCounitCylinder C = fst C Δ[1] ≫ constArrow C := by
  apply uncurry_injective
  dsimp only [arrowCounitCylinder, constArrow]
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  have h : (Δ[1] ◁ (curry (snd (Δ[1] : SSet.{u}) C) ▷ Δ[1])) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ HigherToposTheory.intervalMin)
        (snd _ _ ≫ fst _ _) =
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ HigherToposTheory.intervalMin)
        (snd _ _ ≫ fst _ _) ≫ (Δ[1] ◁ curry (snd (Δ[1] : SSet.{u}) C)) := by
    ext n ⟨t, c, s⟩
    · rfl
    · rfl
  rw [h, Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_snd, whiskerLeft_snd]

/-- In `Fun(Δ¹, C)`, two morphisms from `constArrow x` to `u` are equal in the homotopy category
as soon as their source components (`arrowEndpoint C 0`) are equal in `Ho(C)`. -/
private theorem arrowHom_constArrow_eq_of_source_eq {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {u : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {a₁ a₂ : Edge ((constArrow C).app (op ⦋0⦌) x) u}
    (h0 : homMk (a₁.map (arrowEndpoint C 0)) = homMk (a₂.map (arrowEndpoint C 0))) :
    homMk a₁ = homMk a₂ := by
  let A := (ihom (Δ[1] : SSet.{u})).obj C
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ _
  let K := arrowCounitCylinder C
  let H := LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder K
    (arrowCounitCylinder_ι₀ C) (arrowCounitCylinder_ι₁ C)
  let ε (v : A _⦋0⦌) : Edge ((arrowEndpoint C 0 ≫ constArrow C).app (op ⦋0⦌) v) v :=
    Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy v
  have hsrc : ((arrowEndpoint C 0 ≫ constArrow C).app (op ⦋0⦌)
      ((constArrow C).app (op ⦋0⦌) x)) = (constArrow C).app (op ⦋0⦌) x := by
    change (constArrow C).app (op ⦋0⦌) ((constArrow C ≫ arrowEndpoint C 0).app (op ⦋0⦌) x) = _
    rw [constArrow_arrowEndpoint C 0]; rfl
  have hεx : (ε ((constArrow C).app (op ⦋0⦌) x)).edge =
      (Edge.id ((constArrow C).app (op ⦋0⦌) x)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [simplicialHomotopy_component_yoneda]
    change IntervalCorrespondence.intervalEdge ((constArrow C).app (op ⦋0⦌) x) ≫ K = _
    have h1 : IntervalCorrespondence.intervalEdge ((constArrow C).app (op ⦋0⦌) x) ≫ K =
        IntervalCorrespondence.intervalEdge x ≫ (constArrow C ▷ Δ[1]) ≫ K := by
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [h1, constArrow_arrowCounitCylinder C, ← Category.assoc]
    have h2 : IntervalCorrespondence.intervalEdge x ≫ fst C Δ[1] = SSet.const x := by
      simp [IntervalCorrespondence.intervalEdge]
    rw [h2, SSet.const_comp, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hεx_id : homMk (ε ((constArrow C).app (op ⦋0⦌) x)) =
      eqToHom (congrArg HomotopyCategory.mk hsrc) := by
    have hof : ε ((constArrow C).app (op ⦋0⦌) x) =
        (Edge.id ((constArrow C).app (op ⦋0⦌) x)).ofEq hsrc.symm rfl := Edge.ext hεx
    rw [hof]
    have hof_id : ∀ {v₁ v₂ : A _⦋0⦌} (h : v₁ = v₂),
        homMk ((Edge.id v₂).ofEq h.symm rfl) = eqToHom (congrArg HomotopyCategory.mk h) := by
      rintro _ _ rfl
      exact HomotopyCategory.homMk_id _
    exact hof_id hsrc
  have hnat (a : Edge ((constArrow C).app (op ⦋0⦌) x) u) :
      homMk a =
        eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
        (mapHomotopyCategory (constArrow C)).map (homMk (a.map (arrowEndpoint C 0))) ≫
          homMk (ε u) := by
    let sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A := (SSet.yonedaEquiv.symm a.edge ▷ Δ[1]) ≫ K
    have hL : SSet.yonedaEquiv.symm ((a.map (arrowEndpoint C 0)).map (constArrow C)).edge =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ sq := by
      have h1 : SSet.ι₀ ≫ (SSet.yonedaEquiv.symm a.edge ▷ Δ[1]) =
          SSet.yonedaEquiv.symm a.edge ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      dsimp only [sq]
      change _ = SSet.ι₀ ≫ _
      rw [← Category.assoc, h1, Category.assoc, arrowCounitCylinder_ι₀ C, ← Category.assoc,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      rfl
    have hT : SSet.yonedaEquiv.symm (ε ((constArrow C).app (op ⦋0⦌) x)).edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ sq := by
      have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫
          (SSet.yonedaEquiv.symm a.edge ▷ Δ[1]) =
          IntervalCorrespondence.intervalEdge ((constArrow C).app (op ⦋0⦌) x) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc]
          have h0' : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
              stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
            rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [h0', Category.assoc, a.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
            SSet.comp_const]
          rfl
        · simp [IntervalCorrespondence.intervalEdge]
      dsimp only [sq]
      rw [← Category.assoc, h1, simplicialHomotopy_component_yoneda H]
      rfl
    have hB : SSet.yonedaEquiv.symm (ε u).edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ sq := by
      have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
          (SSet.yonedaEquiv.symm a.edge ▷ Δ[1]) = IntervalCorrespondence.intervalEdge u := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc]
          have h1' : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
              stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
            rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [h1', Category.assoc, a.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
            SSet.comp_const]
          rfl
        · simp [IntervalCorrespondence.intervalEdge]
      dsimp only [sq]
      rw [← Category.assoc, h1, simplicialHomotopy_component_yoneda H]
      rfl
    have hR : SSet.yonedaEquiv.symm a.edge =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ sq := by
      have h1 : SSet.ι₁ ≫ (SSet.yonedaEquiv.symm a.edge ▷ Δ[1]) =
          SSet.yonedaEquiv.symm a.edge ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
      dsimp only [sq]
      change _ = SSet.ι₁ ≫ _
      rw [← Category.assoc, h1, Category.assoc, arrowCounitCylinder_ι₁ C, Category.comp_id]
    have hsq := homMk_comp_eq_of_square (s := sq)
      (xa := (a.map (arrowEndpoint C 0)).map (constArrow C))
      (xb := ε ((constArrow C).app (op ⦋0⦌) x)) (ac := ε u) (bc := a) hL hT hB hR
    have hsq' : eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk a =
        (mapHomotopyCategory (constArrow C)).map (homMk (a.map (arrowEndpoint C 0))) ≫
          homMk (ε u) := by
      rw [← hεx_id, SSet.mapHomotopyCategory_map_homMk]
      exact hsq.symm
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ homMk a) (eqToHom_trans (congrArg HomotopyCategory.mk hsrc.symm)
        (congrArg HomotopyCategory.mk hsrc)).symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫ ·) hsq')))
  rw [hnat a₁, hnat a₂, h0]

/-- In `Fun(Δ¹, spaces)`, two morphisms from a final object to an arrow `u` are equal in the
homotopy category as soon as their source components agree in `Ho(spaces)`. -/
private theorem arrowHom_eq_of_source_eq
    {t u : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌}
    (ht : IsFinal _ t) {a₁ a₂ : Edge t u}
    (h0 : homMk (a₁.map (arrowEndpoint spaces.{u} 0)) =
      homMk (a₂.map (arrowEndpoint spaces.{u} 0))) :
    homMk a₁ = homMk a₂ := by
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let t₀ := (constArrow spaces.{u}).app (op ⦋0⦌) (spaces.ofKan onePointSpace)
  have ht₀_eq : t₀ = SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}
      (SSet.const (spaces.ofKan onePointSpace)) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have hcomp : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1})
        spaces.{u} (SSet.const (spaces.ofKan onePointSpace))) =
        (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
          SSet.stdSimplex.isTerminalObj₀).inv ≫
          curry' (SSet.const (spaces.ofKan onePointSpace) : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) := by
      simp [SSet.functionSpaceVertexEquiv]
    rw [hcomp, uncurry_natural_left, curry', uncurry_curry]
    dsimp only [t₀]
    rw [← SSet.yonedaEquiv_symm_comp, constArrow, uncurry_natural_left, uncurry_curry]
    simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have ht₀ : IsFinal ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) t₀ := by
    rw [ht₀_eq]
    refine isFinal_functionSpace_of_forall (SSet.const (spaces.ofKan onePointSpace)) fun _ ↦ ?_
    exact isFinal_onePointSpace
  obtain ⟨e, he₁, he₀⟩ := ht.exists_hom t₀
  let e' : Edge t₀ t := Edge.mk e he₁ he₀
  have : IsIso (homMk e') := isIso_homMk_of_isFinal ht₀ ht e'
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Edge t₀ u, homMk b₁ = homMk e' ≫ homMk a₁ :=
    exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk t₀) (y := HomotopyCategory.mk u) _
  obtain ⟨b₂, hb₂⟩ : ∃ b₂ : Edge t₀ u, homMk b₂ = homMk e' ≫ homMk a₂ :=
    exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk t₀) (y := HomotopyCategory.mk u) _
  have hb0 : homMk (b₁.map (arrowEndpoint spaces.{u} 0)) =
      homMk (b₂.map (arrowEndpoint spaces.{u} 0)) := by
    rw [← SSet.mapHomotopyCategory_map_homMk, ← SSet.mapHomotopyCategory_map_homMk, hb₁, hb₂,
      Functor.map_comp, Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk, h0]
  have hb : homMk b₁ = homMk b₂ := arrowHom_constArrow_eq_of_source_eq hb0
  rw [hb₁, hb₂] at hb
  exact (cancel_epi (homMk e')).1 hb

/-- A cube `(Δ¹ ⊗ Δ¹) ⊗ Δ¹ ⟶ C` whose `0`-face and `1`-face are pullback squares transposes to
a pullback square in `Fun(Δ¹, C)`. -/
private theorem isPullbackSquare_curry_cube {C : SSet.{u}} [C.Quasicategory]
    (K : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (h0 : IsPullbackSquare (SSet.ι₀ ≫ K)) (h1 : IsPullbackSquare (SSet.ι₁ ≫ K)) :
    IsPullbackSquare (curry ((β_ (Δ[1] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom ≫ K)) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine isLimitDiagram_functor_of_pointwise _ fun v ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  have hev : curry ((β_ (Δ[1] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom ≫ K) ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm i) C =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ K := by
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
  rw [Category.assoc, hev]
  fin_cases i
  · exact h0
  · exact h1

/-- Map `(Δ¹ ⊗ Δ¹) ⊗ Δ¹ ⟶ ULift (N(SquarePoset × ULift (Fin 2)))` sending a triple of
monotone maps to the corresponding composable chain of triples. -/
private def cubeToNerve :
    ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (SquarePoset.{u} × ULift.{u} (Fin 2))) where
  app n := TypeCat.ofHom fun p ↦
    ULift.up
      { obj k := (⟨((stdSimplex.objEquiv p.1.1).toOrderHom k,
          (stdSimplex.objEquiv p.1.2).toOrderHom k)⟩,
          ⟨(stdSimplex.objEquiv p.2).toOrderHom k⟩)
        map {i j} h :=
          (homOfLE (ULift.up_le.2
            ⟨(stdSimplex.objEquiv p.1.1).toOrderHom.monotone (leOfHom h),
             (stdSimplex.objEquiv p.1.2).toOrderHom.monotone (leOfHom h)⟩),
           homOfLE (ULift.up_le.2
            ((stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h))))
        map_id _ := rfl
        map_comp _ _ := rfl }
  naturality _ _ _ := by
    ext ⟨⟨s₁, s₂⟩, t⟩
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
      (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private def strictKanCubeDiagram {P₀ A₀ B₀ S₀ P₁ A₁ B₁ S₁ : KanCat.{u}}
    (fst₀ : P₀ ⟶ A₀) (snd₀ : P₀ ⟶ B₀) (f₀ : A₀ ⟶ S₀) (g₀ : B₀ ⟶ S₀)
    (w₀ : fst₀.hom ≫ f₀.hom = snd₀.hom ≫ g₀.hom)
    (fst₁ : P₁ ⟶ A₁) (snd₁ : P₁ ⟶ B₁) (f₁ : A₁ ⟶ S₁) (g₁ : B₁ ⟶ S₁)
    (w₁ : fst₁.hom ≫ f₁.hom = snd₁.hom ≫ g₁.hom)
    (pP : P₀ ⟶ P₁) (pA : A₀ ⟶ A₁) (pB : B₀ ⟶ B₁) (pS : S₀ ⟶ S₁)
    (hPf : fst₀ ≫ pA = pP ≫ fst₁) (hPs : snd₀ ≫ pB = pP ≫ snd₁)
    (hAf : f₀ ≫ pS = pA ≫ f₁) (hBg : g₀ ≫ pS = pB ≫ g₁) :
    (SquarePoset.{u} × ULift.{u} (Fin 2)) ⥤ SSet.{u} :=
  let vertMap : (x : SquarePoset.{u}) →
      (strictSquareDiagram fst₀.hom snd₀.hom f₀.hom g₀.hom w₀).obj x ⟶
      (strictSquareDiagram fst₁.hom snd₁.hom f₁.hom g₁.hom w₁).obj x := fun x ↦
    match x with
    | ⟨(0, 0)⟩ => pP.hom
    | ⟨(0, 1)⟩ => pB.hom
    | ⟨(1, 0)⟩ => pA.hom
    | ⟨(1, 1)⟩ => pS.hom
  { obj x := match x.2.down with
      | 0 => (strictSquareDiagram fst₀.hom snd₀.hom f₀.hom g₀.hom w₀).obj x.1
      | 1 => (strictSquareDiagram fst₁.hom snd₁.hom f₁.hom g₁.hom w₁).obj x.1
    map {x y} φ := match hx : x.2.down, hy : y.2.down with
      | 0, 0 => (strictSquareDiagram fst₀.hom snd₀.hom f₀.hom g₀.hom w₀).map φ.1
      | 1, 1 => (strictSquareDiagram fst₁.hom snd₁.hom f₁.hom g₁.hom w₁).map φ.1
      | 1, 0 => absurd (by
          have hle : x.2.down ≤ y.2.down := ULift.up_le.{u, 0}.1 (leOfHom φ.2)
          rw [hx, hy] at hle; exact hle) (by decide)
      | 0, 1 => (strictSquareDiagram fst₀.hom snd₀.hom f₀.hom g₀.hom w₀).map φ.1 ≫ vertMap y.1
    map_id x := by
      obtain ⟨x₁, ⟨x₂⟩⟩ := x
      fin_cases x₂
      · exact (strictSquareDiagram fst₀.hom snd₀.hom f₀.hom g₀.hom w₀).map_id x₁
      · exact (strictSquareDiagram fst₁.hom snd₁.hom f₁.hom g₁.hom w₁).map_id x₁
    map_comp {x y z} φ ψ := by
      obtain ⟨⟨x₁, x₂⟩, ⟨xt⟩⟩ := x
      obtain ⟨⟨y₁, y₂⟩, ⟨yt⟩⟩ := y
      obtain ⟨⟨z₁, z₂⟩, ⟨zt⟩⟩ := z
      fin_cases xt <;> fin_cases yt <;> fin_cases zt
      · exact (strictSquareDiagram _ _ _ _ _).map_comp φ.1 ψ.1
      · change (strictSquareDiagram _ _ _ _ _).map (φ.1 ≫ ψ.1) ≫ vertMap _ = _
        rw [(strictSquareDiagram _ _ _ _ _).map_comp φ.1 ψ.1, Category.assoc]
      · exact absurd (ULift.up_le.{u, 0}.1 (leOfHom ψ.2)) (by decide)
      · change (strictSquareDiagram _ _ _ _ _).map (φ.1 ≫ ψ.1) ≫ vertMap _ =
          ((strictSquareDiagram _ _ _ _ _).map φ.1 ≫ vertMap _) ≫ _
        have hsq : ∀ (a b : SquarePoset.{u}) (k : a ⟶ b),
            vertMap a ≫ (strictSquareDiagram fst₁.hom snd₁.hom f₁.hom g₁.hom w₁).map k =
            (strictSquareDiagram fst₀.hom snd₀.hom f₀.hom g₀.hom w₀).map k ≫ vertMap b := by
          rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ k
          have hk : a₁ ≤ b₁ ∧ a₂ ≤ b₂ := ULift.up_le.{u, 0}.1 (leOfHom k)
          fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
          all_goals
            first
            | exact absurd hk.1 (by decide)
            | exact absurd hk.2 (by decide)
            | (change vertMap _ ≫ 𝟙 _ = 𝟙 _ ≫ vertMap _; rw [Category.comp_id, Category.id_comp])
            | (change pP.hom ≫ fst₁.hom = fst₀.hom ≫ pA.hom; exact (congrArg (·.hom) hPf).symm)
            | (change pP.hom ≫ snd₁.hom = snd₀.hom ≫ pB.hom; exact (congrArg (·.hom) hPs).symm)
            | (change pA.hom ≫ f₁.hom = f₀.hom ≫ pS.hom; exact (congrArg (·.hom) hAf).symm)
            | (change pB.hom ≫ g₁.hom = g₀.hom ≫ pS.hom; exact (congrArg (·.hom) hBg).symm)
            | (change pP.hom ≫ (fst₁.hom ≫ f₁.hom) = (fst₀.hom ≫ f₀.hom) ≫ pS.hom;
               have h1 : fst₀.hom ≫ pA.hom = pP.hom ≫ fst₁.hom := congrArg (·.hom) hPf
               have h2 : f₀.hom ≫ pS.hom = pA.hom ≫ f₁.hom := congrArg (·.hom) hAf
               rw [← Category.assoc, ← h1, Category.assoc, ← h2, Category.assoc])
        rw [Category.assoc, hsq, ← Category.assoc, ← (strictSquareDiagram _ _ _ _ _).map_comp]
      · exact absurd (ULift.up_le.{u, 0}.1 (leOfHom φ.2)) (by decide)
      · exact absurd (ULift.up_le.{u, 0}.1 (leOfHom φ.2)) (by decide)
      · exact absurd (ULift.up_le.{u, 0}.1 (leOfHom ψ.2)) (by decide)
      · exact (strictSquareDiagram _ _ _ _ _).map_comp φ.1 ψ.1 }

private theorem strictKanCubeDiagram_kanComplex {P₀ A₀ B₀ S₀ P₁ A₁ B₁ S₁ : KanCat.{u}}
    (fst₀ : P₀ ⟶ A₀) (snd₀ : P₀ ⟶ B₀) (f₀ : A₀ ⟶ S₀) (g₀ : B₀ ⟶ S₀)
    (w₀ : fst₀.hom ≫ f₀.hom = snd₀.hom ≫ g₀.hom)
    (fst₁ : P₁ ⟶ A₁) (snd₁ : P₁ ⟶ B₁) (f₁ : A₁ ⟶ S₁) (g₁ : B₁ ⟶ S₁)
    (w₁ : fst₁.hom ≫ f₁.hom = snd₁.hom ≫ g₁.hom)
    (pP : P₀ ⟶ P₁) (pA : A₀ ⟶ A₁) (pB : B₀ ⟶ B₁) (pS : S₀ ⟶ S₁)
    (hPf : fst₀ ≫ pA = pP ≫ fst₁) (hPs : snd₀ ≫ pB = pP ≫ snd₁)
    (hAf : f₀ ≫ pS = pA ≫ f₁) (hBg : g₀ ≫ pS = pB ≫ g₁)
    (x : SquarePoset.{u} × ULift.{u} (Fin 2)) :
    ((strictKanCubeDiagram fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg).obj x).KanComplex := by
  let := P₀.property; let := A₀.property; let := B₀.property; let := S₀.property
  let := P₁.property; let := A₁.property; let := B₁.property; let := S₁.property
  obtain ⟨x₁, ⟨xt⟩⟩ := x
  fin_cases xt
  · exact strictSquareDiagram_kanComplex fst₀.hom snd₀.hom f₀.hom g₀.hom w₀ x₁
  · exact strictSquareDiagram_kanComplex fst₁.hom snd₁.hom f₁.hom g₁.hom w₁ x₁

/-- The strict Kan cube comparing two strict commutative squares of Kan complexes. -/
private def strictKanCube {P₀ A₀ B₀ S₀ P₁ A₁ B₁ S₁ : KanCat.{u}}
    (fst₀ : P₀ ⟶ A₀) (snd₀ : P₀ ⟶ B₀) (f₀ : A₀ ⟶ S₀) (g₀ : B₀ ⟶ S₀)
    (w₀ : fst₀.hom ≫ f₀.hom = snd₀.hom ≫ g₀.hom)
    (fst₁ : P₁ ⟶ A₁) (snd₁ : P₁ ⟶ B₁) (f₁ : A₁ ⟶ S₁) (g₁ : B₁ ⟶ S₁)
    (w₁ : fst₁.hom ≫ f₁.hom = snd₁.hom ≫ g₁.hom)
    (pP : P₀ ⟶ P₁) (pA : A₀ ⟶ A₁) (pB : B₀ ⟶ B₁) (pS : S₀ ⟶ S₁)
    (hPf : fst₀ ≫ pA = pP ≫ fst₁) (hPs : snd₀ ≫ pB = pP ≫ snd₁)
    (hAf : f₀ ≫ pS = pA ≫ f₁) (hBg : g₀ ≫ pS = pB ≫ g₁) :
    ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u} :=
  cubeToNerve ≫ strictKanDiagramNerve
    (strictKanCubeDiagram fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg)
    (strictKanCubeDiagram_kanComplex fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg)

private def squareSliceFunctor (t : Fin 2) :
    SquarePoset.{u} ⥤ SquarePoset.{u} × ULift.{u} (Fin 2) where
  obj x := (x, ⟨t⟩)
  map h := (h, 𝟙 _)

private theorem ι₀_cubeToNerve :
    SSet.ι₀ ≫ cubeToNerve.{u} = squareIsoNerve.hom ≫ squareNerveLift ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squareSliceFunctor 0)) := by
  ext ⟨⟨n⟩⟩ ⟨s₁, s₂⟩
  apply ULift.ext
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private theorem ι₁_cubeToNerve :
    SSet.ι₁ ≫ cubeToNerve.{u} = squareIsoNerve.hom ≫ squareNerveLift ≫
      (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (squareSliceFunctor 1)) := by
  ext ⟨⟨n⟩⟩ ⟨s₁, s₂⟩
  apply ULift.ext
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

private theorem strictKanCube_ι₀ {P₀ A₀ B₀ S₀ P₁ A₁ B₁ S₁ : KanCat.{u}}
    (fst₀ : P₀ ⟶ A₀) (snd₀ : P₀ ⟶ B₀) (f₀ : A₀ ⟶ S₀) (g₀ : B₀ ⟶ S₀)
    (w₀ : fst₀.hom ≫ f₀.hom = snd₀.hom ≫ g₀.hom)
    (fst₁ : P₁ ⟶ A₁) (snd₁ : P₁ ⟶ B₁) (f₁ : A₁ ⟶ S₁) (g₁ : B₁ ⟶ S₁)
    (w₁ : fst₁.hom ≫ f₁.hom = snd₁.hom ≫ g₁.hom)
    (pP : P₀ ⟶ P₁) (pA : A₀ ⟶ A₁) (pB : B₀ ⟶ B₁) (pS : S₀ ⟶ S₁)
    (hPf : fst₀ ≫ pA = pP ≫ fst₁) (hPs : snd₀ ≫ pB = pP ≫ snd₁)
    (hAf : f₀ ≫ pS = pA ≫ f₁) (hBg : g₀ ≫ pS = pB ≫ g₁) :
    letI := P₀.property; letI := A₀.property; letI := B₀.property; letI := S₀.property
    SSet.ι₀ ≫ strictKanCube fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg =
      strictKanSquareNerve fst₀.hom snd₀.hom f₀.hom g₀.hom w₀ := by
  let := P₀.property; let := A₀.property; let := B₀.property; let := S₀.property
  rw [strictKanCube, ← Category.assoc, ι₀_cubeToNerve, Category.assoc, Category.assoc,
    strictKanDiagramNerve_restrict, strictKanSquareNerve_eq]
  rfl

private theorem strictKanCube_ι₁ {P₀ A₀ B₀ S₀ P₁ A₁ B₁ S₁ : KanCat.{u}}
    (fst₀ : P₀ ⟶ A₀) (snd₀ : P₀ ⟶ B₀) (f₀ : A₀ ⟶ S₀) (g₀ : B₀ ⟶ S₀)
    (w₀ : fst₀.hom ≫ f₀.hom = snd₀.hom ≫ g₀.hom)
    (fst₁ : P₁ ⟶ A₁) (snd₁ : P₁ ⟶ B₁) (f₁ : A₁ ⟶ S₁) (g₁ : B₁ ⟶ S₁)
    (w₁ : fst₁.hom ≫ f₁.hom = snd₁.hom ≫ g₁.hom)
    (pP : P₀ ⟶ P₁) (pA : A₀ ⟶ A₁) (pB : B₀ ⟶ B₁) (pS : S₀ ⟶ S₁)
    (hPf : fst₀ ≫ pA = pP ≫ fst₁) (hPs : snd₀ ≫ pB = pP ≫ snd₁)
    (hAf : f₀ ≫ pS = pA ≫ f₁) (hBg : g₀ ≫ pS = pB ≫ g₁) :
    letI := P₁.property; letI := A₁.property; letI := B₁.property; letI := S₁.property
    SSet.ι₁ ≫ strictKanCube fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg =
      strictKanSquareNerve fst₁.hom snd₁.hom f₁.hom g₁.hom w₁ := by
  let := P₁.property; let := A₁.property; let := B₁.property; let := S₁.property
  rw [strictKanCube, ← Category.assoc, ι₁_cubeToNerve, Category.assoc, Category.assoc,
    strictKanDiagramNerve_restrict, strictKanSquareNerve_eq]
  rfl

private theorem strictKanCube_verticalEdge {P₀ A₀ B₀ S₀ P₁ A₁ B₁ S₁ : KanCat.{u}}
    (fst₀ : P₀ ⟶ A₀) (snd₀ : P₀ ⟶ B₀) (f₀ : A₀ ⟶ S₀) (g₀ : B₀ ⟶ S₀)
    (w₀ : fst₀.hom ≫ f₀.hom = snd₀.hom ≫ g₀.hom)
    (fst₁ : P₁ ⟶ A₁) (snd₁ : P₁ ⟶ B₁) (f₁ : A₁ ⟶ S₁) (g₁ : B₁ ⟶ S₁)
    (w₁ : fst₁.hom ≫ f₁.hom = snd₁.hom ≫ g₁.hom)
    (pP : P₀ ⟶ P₁) (pA : A₀ ⟶ A₁) (pB : B₀ ⟶ B₁) (pS : S₀ ⟶ S₁)
    (hPf : fst₀ ≫ pA = pP ≫ fst₁) (hPs : snd₀ ≫ pB = pP ≫ snd₁)
    (hAf : f₀ ≫ pS = pA ≫ f₁) (hBg : g₀ ≫ pS = pB ≫ g₁)
    (i j : Fin 2) :
    let K := strictKanCube fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg
    let D := strictKanCubeDiagram fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg
    let hD := strictKanCubeDiagram_kanComplex fst₀ snd₀ f₀ g₀ w₀ fst₁ snd₁ f₁ g₁ w₁ pP pA pB pS hPf hPs hAf hBg
    let φ : ((⟨(i, j)⟩, ⟨(0 : Fin 2)⟩) : SquarePoset.{u} × ULift.{u} (Fin 2)) ⟶ (⟨(i, j)⟩, ⟨(1 : Fin 2)⟩) :=
      (𝟙 _, homOfLE (ULift.up_le.2 (by decide)))
    lift (SSet.const (squareTensorVertex i j)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom ((strictKanDiagram D hD).map φ)).edge := by
  intro K D hD φ
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  dsimp only [K, strictKanCube]
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  have hchain : SSet.yonedaEquiv (lift (SSet.const (squareTensorVertex i j)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      cubeToNerve) = ULift.up (ComposableArrows.mk₁ φ) := by
    apply ULift.ext
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [hchain]
  change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ ⋙ strictKanDiagram D hD) =
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((strictKanDiagram D hD).map φ))
  congr 1
  exact ComposableArrows.ext₁ rfl rfl (by simp)

/-! #### General pullback invariance under equivalent cospans -/

/-- Pullback squares in a quasicategory over equivalent cospans have isomorphic apexes in the
homotopy category. -/
theorem IsPullbackSquare.iso_apex_of_equiv_cospan {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs₁ : IsPullbackSquare s₁) (hs₃ : IsPullbackSquare s₃)
    {x₁ a₁ b₁ c₁ x₂ a₂ b₂ c₂ : C _⦋0⦌}
    {xa₁ : Edge x₁ a₁} {xb₁ : Edge x₁ b₁} {ac₁ : Edge a₁ c₁} {bc₁ : Edge b₁ c₁}
    {xa₂ : Edge x₂ a₂} {xb₂ : Edge x₂ b₂} {ac₂ : Edge a₂ c₂} {bc₂ : Edge b₂ c₂}
    (h₁ : IsSquareWithSides s₁ xa₁ xb₁ ac₁ bc₁)
    (h₃ : IsSquareWithSides s₃ xa₂ xb₂ ac₂ bc₂)
    {aa : Edge a₁ a₂} {bb : Edge b₁ b₂} {cc : Edge c₁ c₂}
    (haa : IsIso (homMk aa)) (hbb : IsIso (homMk bb)) (hcc : IsIso (homMk cc))
    (hac : homMk ac₁ ≫ homMk cc = homMk aa ≫ homMk ac₂)
    (hbc : homMk bc₁ ≫ homMk cc = homMk bb ≫ homMk bc₂) :
    Nonempty (HomotopyCategory.mk x₁ ≅ HomotopyCategory.mk x₂) := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, -, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨z₀, z₁, F₃, hF₃, h₃₀, -, h₃₂, h₃₃⟩ :=
    exists_edge_of_square h₃.left h₃.top h₃.bottom h₃.right
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₁
  have hC₃ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₃.edge) := by
    rw [hF₃, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hs₃
  have harr_src {p q : C _⦋0⦌} {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {e : Edge p q}
      (he : e.edge = (arrowVertexEdge v).edge) :
      (arrowEndpoint C 0).app (op ⦋0⦌) v = p ∧ (arrowEndpoint C 1).app (op ⦋0⦌) v = q := by
    have h0 : (arrowEndpoint C 0).app (op ⦋0⦌) v = C.δ 1 (arrowVertexEdge v).edge :=
      (arrowVertexEdge v).src_eq.symm
    have h1 : (arrowEndpoint C 1).app (op ⦋0⦌) v = C.δ 0 (arrowVertexEdge v).edge :=
      (arrowVertexEdge v).tgt_eq.symm
    exact ⟨h0.trans (he ▸ e.src_eq), h1.trans (he ▸ e.tgt_eq)⟩
  have ⟨hv₁₀, hv₁₁⟩ := harr_src h₁₃
  have ⟨hz₁₀, hz₁₁⟩ := harr_src h₃₃
  have ⟨hz₀₀, hz₀₁⟩ := harr_src h₃₀
  have ⟨hv₀₀, _⟩ := harr_src h₁₀
  have hev_eq {p q : C _⦋0⦌} {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {e : Edge p q}
      (he : e.edge = (arrowVertexEdge v).edge) (h0 : (arrowEndpoint C 0).app (op ⦋0⦌) v = p)
      (h1 : (arrowEndpoint C 1).app (op ⦋0⦌) v = q) :
      homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v) =
        eqToHom (congrArg HomotopyCategory.mk h0) ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk h1.symm) := by
    have hedge_eq : (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v).edge =
        e.edge := by
      rw [he, arrowVertexEdge_edge_eq]
      exact SSet.yonedaEquiv.symm.injective (by
        rw [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl)
    have hof : LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v =
        e.ofEq h0.symm h1.symm := Edge.ext hedge_eq
    rw [hof]
    have hof_eq : ∀ {p₁ p₂ q₁ q₂ : C _⦋0⦌} (hp : p₁ = p₂) (hq : q₁ = q₂) (k : Edge p₂ q₂),
        homMk (k.ofEq hp.symm hq.symm) =
          eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk k ≫
            eqToHom (congrArg HomotopyCategory.mk hq.symm) := by
      rintro _ _ _ _ rfl rfl k
      simp [Edge.ofEq]
      rfl
    exact hof_eq h0 h1 e
  -- Build equivalence edge `F₂ : Edge v₁ z₁` over `cc` with `0`-endpoint `bb`.
  let s₂ : (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison C).obj
      (HomotopyCategory.mk v₁) ⟶
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison C).obj
        (HomotopyCategory.mk z₁) :=
    Arrow.homMk
      (eqToHom (congrArg HomotopyCategory.mk hv₁₀) ≫ homMk bb ≫
        eqToHom (congrArg HomotopyCategory.mk hz₁₀.symm))
      (eqToHom (congrArg HomotopyCategory.mk hv₁₁) ≫ homMk cc ≫
        eqToHom (congrArg HomotopyCategory.mk hz₁₁.symm))
      (by
        change (eqToHom (congrArg HomotopyCategory.mk hv₁₀) ≫ homMk bb ≫
            eqToHom (congrArg HomotopyCategory.mk hz₁₀.symm)) ≫
            homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge z₁) =
          homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v₁) ≫
            (eqToHom (congrArg HomotopyCategory.mk hv₁₁) ≫ homMk cc ≫
              eqToHom (congrArg HomotopyCategory.mk hz₁₁.symm))
        rw [hev_eq h₁₃ hv₁₀ hv₁₁, hev_eq h₃₃ hz₁₀ hz₁₁]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (homMk bb), ← hbc, Category.assoc])
  obtain ⟨F₂, hF₂⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.exists_edge_of_comparison_hom s₂
  have hF₂₀ : homMk (F₂.map (arrowEndpoint C 0)) =
      eqToHom (congrArg HomotopyCategory.mk hv₁₀) ≫ homMk bb ≫
        eqToHom (congrArg HomotopyCategory.mk hz₁₀.symm) := by
    have h := congrArg Arrow.Hom.left hF₂
    rwa [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_left,
      SSet.mapHomotopyCategory_map_homMk] at h
  have hF₂₁ : homMk (F₂.map (arrowEndpoint C 1)) =
      eqToHom (congrArg HomotopyCategory.mk hv₁₁) ≫ homMk cc ≫
        eqToHom (congrArg HomotopyCategory.mk hz₁₁.symm) := by
    have h := congrArg Arrow.Hom.right hF₂
    rwa [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_right,
      SSet.mapHomotopyCategory_map_homMk] at h
  have isIso_conj {p₁ p₂ q₁ q₂ : C.HomotopyCategory} (h₁ : p₁ = p₂) (k : p₂ ⟶ q₁)
      (h₂ : q₁ = q₂) (hk : IsIso k) : IsIso (eqToHom h₁ ≫ k ≫ eqToHom h₂) := by
    subst h₁ h₂
    simpa using hk
  have hIsoF₂ : IsIso (homMk F₂) := by
    rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · change IsIso ((mapHomotopyCategory (arrowEndpoint C 0)).map (homMk F₂))
      rw [SSet.mapHomotopyCategory_map_homMk, hF₂₀]
      exact isIso_conj _ _ _ hbb
    · change IsIso ((mapHomotopyCategory (arrowEndpoint C 1)).map (homMk F₂))
      rw [SSet.mapHomotopyCategory_map_homMk, hF₂₁]
      exact isIso_conj _ _ _ hcc
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) :=
    ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) F₂).1 hIsoF₂).1
  -- Pick `ac₁₂ : Edge a₁ c₂` representing `ac₁ ≫ cc = aa ≫ ac₂`.
  obtain ⟨ac₁₂, hac₁₂⟩ : ∃ e : Edge ((arrowEndpoint C 1).app (op ⦋0⦌) v₀)
      ((arrowEndpoint C 1).app (op ⦋0⦌) z₁),
      homMk e = homMk (F₁.map (arrowEndpoint C 1)) ≫ homMk (F₂.map (arrowEndpoint C 1)) :=
    exists_edge_of_homotopyCategory_hom
      (x := HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) v₀))
      (y := HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) z₁)) _
  obtain ⟨t₁⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hac₁₂.symm
  obtain ⟨τ₁, hτ₁₂, hτ₁₀, hτ₁⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t₁.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₀, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ₁) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ₁
      (by rw [hτ₁₀]; exact hC₂)).1 (by rw [hτ₁₂]; exact hC₁)
  -- Build equivalence edge `F_a : Edge w₀ z₀` over `aa` with `0`-endpoint `Edge.id x₂`.
  obtain ⟨xa₂', hxa₂'⟩ : ∃ e : Edge x₂ a₁, homMk e = homMk xa₂ ≫ inv (homMk aa) :=
    exists_edge_of_homotopyCategory_hom
      (x := HomotopyCategory.mk x₂) (y := HomotopyCategory.mk a₁) _
  let w₀ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌ :=
    (arrowVertexEquiv C).symm (SSet.yonedaEquiv.symm xa₂'.edge)
  have hw₀_edge : xa₂'.edge = (arrowVertexEdge w₀).edge := by
    rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have ⟨hw₀₀, hw₀₁⟩ := harr_src hw₀_edge
  let s_a : (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison C).obj
      (HomotopyCategory.mk w₀) ⟶
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison C).obj
        (HomotopyCategory.mk z₀) :=
    Arrow.homMk
      (eqToHom (congrArg HomotopyCategory.mk (hw₀₀.trans hz₀₀.symm)))
      (eqToHom (congrArg HomotopyCategory.mk hw₀₁) ≫ homMk aa ≫
        eqToHom (congrArg HomotopyCategory.mk hz₀₁.symm))
      (by
        change eqToHom (congrArg HomotopyCategory.mk (hw₀₀.trans hz₀₀.symm)) ≫
            homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge z₀) =
          homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge w₀) ≫
            (eqToHom (congrArg HomotopyCategory.mk hw₀₁) ≫ homMk aa ≫
              eqToHom (congrArg HomotopyCategory.mk hz₀₁.symm))
        rw [hev_eq hw₀_edge hw₀₀ hw₀₁, hev_eq h₃₀ hz₀₀ hz₀₁]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hxa₂',
          IsIso.inv_hom_id_assoc])
  obtain ⟨F_a, hFa⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.exists_edge_of_comparison_hom s_a
  have hFa₀ : homMk (F_a.map (arrowEndpoint C 0)) =
      eqToHom (congrArg HomotopyCategory.mk (hw₀₀.trans hz₀₀.symm)) := by
    have h := congrArg Arrow.Hom.left hFa
    rwa [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_left,
      SSet.mapHomotopyCategory_map_homMk] at h
  have hFa₁ : homMk (F_a.map (arrowEndpoint C 1)) =
      eqToHom (congrArg HomotopyCategory.mk hw₀₁) ≫ homMk aa ≫
        eqToHom (congrArg HomotopyCategory.mk hz₀₁.symm) := by
    have h := congrArg Arrow.Hom.right hFa
    rwa [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_right,
      SSet.mapHomotopyCategory_map_homMk] at h
  have hIsoFa : IsIso (homMk F_a) := by
    rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · change IsIso ((mapHomotopyCategory (arrowEndpoint C 0)).map (homMk F_a))
      rw [SSet.mapHomotopyCategory_map_homMk, hFa₀]
      exact inferInstanceAs (IsIso (eqToIso (congrArg HomotopyCategory.mk (hw₀₀.trans hz₀₀.symm))).hom)
    · change IsIso ((mapHomotopyCategory (arrowEndpoint C 1)).map (homMk F_a))
      rw [SSet.mapHomotopyCategory_map_homMk, hFa₁]
      exact isIso_conj _ _ _ haa
  have hCa : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F_a.edge) :=
    ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1) F_a).1 hIsoFa).1
  -- Check that `F_a.map ev₁ ≫ F₃.map ev₁` agrees with `ac₁₂` up to `eqToHom` on the source!
  have hv₀₁ : (arrowEndpoint C 1).app (op ⦋0⦌) v₀ = a₁ := (harr_src h₁₀).2
  have hEqSrc : (arrowEndpoint C 1).app (op ⦋0⦌) w₀ = (arrowEndpoint C 1).app (op ⦋0⦌) v₀ :=
    hw₀₁.trans hv₀₁.symm
  have hF₁₁ : homMk (F₁.map (arrowEndpoint C 1)) =
      eqToHom (congrArg HomotopyCategory.mk hv₀₁) ≫ homMk ac₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hv₁₁.symm) := by
    have hof : F₁.map (arrowEndpoint C 1) = ac₁.ofEq hv₀₁.symm hv₁₁.symm := Edge.ext h₁₂.symm
    rw [hof]
    have hof_eq : ∀ {p₁ p₂ q₁ q₂ : C _⦋0⦌} (hp : p₁ = p₂) (hq : q₁ = q₂) (k : Edge p₂ q₂),
        homMk (k.ofEq hp.symm hq.symm) =
          eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk k ≫
            eqToHom (congrArg HomotopyCategory.mk hq.symm) := by
      rintro _ _ _ _ rfl rfl k
      simp [Edge.ofEq]
      rfl
    exact hof_eq hv₀₁ hv₁₁ ac₁
  have hF₃₁ : homMk (F₃.map (arrowEndpoint C 1)) =
      eqToHom (congrArg HomotopyCategory.mk hz₀₁) ≫ homMk ac₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hz₁₁.symm) := by
    have hof : F₃.map (arrowEndpoint C 1) = ac₂.ofEq hz₀₁.symm hz₁₁.symm := Edge.ext h₃₂.symm
    rw [hof]
    have hof_eq : ∀ {p₁ p₂ q₁ q₂ : C _⦋0⦌} (hp : p₁ = p₂) (hq : q₁ = q₂) (k : Edge p₂ q₂),
        homMk (k.ofEq hp.symm hq.symm) =
          eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk k ≫
            eqToHom (congrArg HomotopyCategory.mk hq.symm) := by
      rintro _ _ _ _ rfl rfl k
      simp [Edge.ofEq]
      rfl
    exact hof_eq hz₀₁ hz₁₁ ac₂
  have hcomp_a : homMk (F_a.map (arrowEndpoint C 1)) ≫ homMk (F₃.map (arrowEndpoint C 1)) =
      homMk (ac₁₂.ofEq hEqSrc.symm rfl) := by
    have hof_eq : ∀ {p₁ p₂ q : C _⦋0⦌} (hp : p₁ = p₂) (k : Edge p₂ q),
        homMk (k.ofEq hp.symm rfl) = eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk k := by
      rintro _ _ _ rfl k
      simp [Edge.ofEq]
      rfl
    rw [hof_eq hEqSrc ac₁₂, hac₁₂, hFa₁, hF₃₁, hF₁₁, hF₂₁]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (homMk aa), ← hac, Category.assoc]
  obtain ⟨t₂⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp_a
  obtain ⟨τ₂, hτ₂₂, hτ₂₀, hτ₂⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F_a.edge) (g := SSet.yonedaEquiv.symm F₃.edge)
    (by rw [F_a.δ_zero_yonedaEquiv_symm, F₃.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t₂.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t₂.d₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t₂.d₀, hedge])
  have hE' : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ₂) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ₂
      (by rw [hτ₂₀]; exact hC₃)).1 (by rw [hτ₂₂]; exact hCa)
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ₁ =
      stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) ≫ τ₂ := by
    have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
    rw [← Category.assoc, h, Category.assoc, hτ₁₀, F₂.δ_zero_yonedaEquiv_symm,
      ← Category.assoc, h, Category.assoc, hτ₂₀, F₃.δ_zero_yonedaEquiv_symm]
  have hbase : (stdSimplex.δ (1 : Fin 3) ≫ τ₁) ≫ arrowEndpoint C 1 =
      (stdSimplex.δ (1 : Fin 3) ≫ τ₂) ≫ arrowEndpoint C 1 := by
    rw [Category.assoc, hτ₁, Category.assoc, hτ₂, stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm, t₁.d₁, t₂.d₁]
    rfl
  have hkey := areHomotopic_source_of_isCartesianEdge hE hE' htgt hbase
  have hsrc₁ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ₁ =
      SSet.yonedaEquiv.symm v₀ := by
    rw [← Category.assoc, ← stdSimplex_δ_one_δ_two, Category.assoc, hτ₁₂,
      F₁.δ_one_yonedaEquiv_symm]
  have hsrc₂ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ₂ =
      SSet.yonedaEquiv.symm w₀ := by
    rw [← Category.assoc, ← stdSimplex_δ_one_δ_two, Category.assoc, hτ₂₂,
      F_a.δ_one_yonedaEquiv_symm]
  rw [hsrc₁, hsrc₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hkey
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hkey
  have hinv (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
      SSet.functionSpaceVertexEquiv _ C (arrowVertexEquiv C v) = v :=
    Equiv.apply_symm_apply _ v
  rw [hinv, hinv] at hkey
  obtain ⟨iV⟩ := hkey
  have i0 := (mapHomotopyCategory (arrowEndpoint C 0)).mapIso iV
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hv₀₀.symm) ≪≫ i0 ≪≫
    eqToIso (congrArg HomotopyCategory.mk hw₀₀)⟩

/-! #### Diagonal connectivity for `F ⟶ *` via `arrowEndpoints F` -/

/-- The unique map from a simplicial set to `onePointSpace.obj`. -/
private def toOnePoint (F : SSet.{u}) : F ⟶ onePointSpace.{u}.obj where
  app _ := TypeCat.ofHom fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

private theorem toOnePoint_ext {F : SSet.{u}} (f g : F ⟶ onePointSpace.{u}.obj) : f = g := by
  ext _ _; exact Subsingleton.elim (α := PUnit.{u + 1}) _ _

private theorem fibration_toOnePoint (F : SSet.{u}) [F.KanComplex] :
    Fibration (toOnePoint F) := by
  have hterm : IsTerminal onePointSpace.{u}.obj :=
    IsTerminal.ofUniqueHom (fun X ↦ toOnePoint X) (fun _ _ ↦ toOnePoint_ext _ _)
  let e : onePointSpace.{u}.obj ≅ ⊤_ SSet.{u} := hterm.uniqueUpToIso terminalIsTerminal
  have h : toOnePoint F = terminal.from F ≫ e.inv := toOnePoint_ext _ _
  rw [h]
  exact (HomotopicalAlgebra.fibration_iff _).2
    (MorphismProperty.comp_mem _ _ _ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
      (MorphismProperty.of_isIso _ _))

private theorem fibration_of_isPullback {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (hp : IsPullback f g h k) [Fibration k] : Fibration f :=
  (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback hp.flip
      ((modelCategoryQuillen.fibration_iff k).1 inferInstance))

private theorem kanComplex_prod (A B : SSet.{u}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  let : Fibration (terminalIsTerminal.from A) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 inferInstance
  let : Fibration (snd A B) := fibration_of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct A B) terminalIsTerminal).flip
  exact isFibrant_of_fibration (snd A B)

/-- `twoPoints = Δ[0] ⨿ Δ[0]` is isomorphic to the nerve of the discrete category on `Bool`. -/
private def twoPointsIsoNerveBool :
    (twoPoints : SSet.{u}) ≅ nerve (Discrete (ULift.{u} Bool)) := by
  let pt0 : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    ComposableArrows.mk₀ (Discrete.mk (ULift.up false))
  let pt1 : (nerve (Discrete (ULift.{u} Bool))) _⦋0⦌ :=
    ComposableArrows.mk₀ (Discrete.mk (ULift.up true))
  let hom : (twoPoints : SSet.{u}) ⟶ nerve (Discrete (ULift.{u} Bool)) :=
    coprod.desc (SSet.const pt0) (SSet.const pt1)
  let ptΔ (n : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj n :=
    stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0)
  have hptΔ {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) : (Δ[0] : SSet.{u}).map φ (ptΔ m) = ptΔ n := by
    apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
    exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  let inv : nerve (Discrete (ULift.{u} Bool)) ⟶ (twoPoints : SSet.{u}) :=
    { app n := TypeCat.ofHom fun σ ↦
        if (σ.obj 0).as.down then
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n)
        else
          (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n)
      naturality m n φ := by
        ext σ
        have hconst : (σ.obj (φ.unop.toOrderHom 0)).as.down = (σ.obj 0).as.down := by
          have h0 : (0 : Fin (m.unop.len + 1)) ≤ φ.unop.toOrderHom 0 := Fin.zero_le _
          exact congrArg ULift.down (Discrete.eq_of_hom (σ.map (homOfLE h0))).symm
        change (if (σ.obj (φ.unop.toOrderHom 0)).as.down then _ else _) =
          twoPoints.map φ (if (σ.obj 0).as.down then _ else _)
        rw [hconst]
        cases (σ.obj 0).as.down
        · change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) =
            twoPoints.map φ ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m (ptΔ m))
          rw [← hptΔ φ]
          exact ConcreteCategory.congr_hom
            ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) (ptΔ m)
        · change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app n (ptΔ n) =
            twoPoints.map φ ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app m (ptΔ m))
          rw [← hptΔ φ]
          exact ConcreteCategory.congr_hom
            ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).naturality φ) (ptΔ m) }
  refine ⟨hom, inv, ?_, ?_⟩
  · apply coprod.hom_ext
    · ext n x
      have hx : x = ptΔ n := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst hx
      have h : (coprod.inl ≫ hom).app n (ptΔ n) = (SSet.const pt0).app n (ptΔ n) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj n ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inl_desc (SSet.const pt0) (SSet.const pt1)) n)) (ptΔ n)
      change inv.app n ((coprod.inl ≫ hom).app n (ptΔ n)) = _
      rw [h]
      rfl
    · ext n x
      have hx : x = ptΔ n := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst hx
      have h : (coprod.inr ≫ hom).app n (ptΔ n) = (SSet.const pt1).app n (ptΔ n) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj n ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inr_desc (SSet.const pt0) (SSet.const pt1)) n)) (ptΔ n)
      change inv.app n ((coprod.inr ≫ hom).app n (ptΔ n)) = _
      rw [h]
      rfl
  · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro σ
    change hom.app (op ⦋d⦌) (inv.app (op ⦋d⦌) σ) = σ
    have hobj (k : Fin (d + 1)) : σ.obj k = σ.obj 0 :=
      Discrete.ext (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le k)))).symm
    cases hb : (σ.obj 0).as.down
    · have hinv : inv.app (op ⦋d⦌) σ =
          (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) := by
        change (if (σ.obj 0).as.down then _ else _) = _
        rw [hb]; rfl
      rw [hinv]
      have h : hom.app (op ⦋d⦌) ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌)
          (ptΔ (op ⦋d⦌))) = (SSet.const pt0).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj (op ⦋d⦌) ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inl_desc (SSet.const pt0) (SSet.const pt1)) (op ⦋d⦌)))
          (ptΔ (op ⦋d⦌))
      rw [h]
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [hobj k]
      exact Discrete.ext (ULift.ext hb.symm)
    · have hinv : inv.app (op ⦋d⦌) σ =
          (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) := by
        change (if (σ.obj 0).as.down then _ else _) = _
        rw [hb]; rfl
      rw [hinv]
      have h : hom.app (op ⦋d⦌) ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoPoints).app (op ⦋d⦌)
          (ptΔ (op ⦋d⦌))) = (SSet.const pt1).app (op ⦋d⦌) (ptΔ (op ⦋d⦌)) :=
        congrFun (congrArg (fun k : (Δ[0] : SSet.{u}).obj (op ⦋d⦌) ⟶ _ ↦ (k : _ → _))
          (NatTrans.congr_app (coprod.inr_desc (SSet.const pt0) (SSet.const pt1)) (op ⦋d⦌)))
          (ptΔ (op ⦋d⦌))
      rw [h]
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      rw [hobj k]
      exact Discrete.ext (ULift.ext hb.symm)

/-- Functor from `Join (Discrete Bool) (Discrete PUnit)` to `CospanPoset`. -/
private def joinBoolPUnitToCospan :
    Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1}) ⥤ CospanPoset.{u} where
  obj x := match x with
    | Join.left ⟨⟨false⟩⟩ => ⟨⟨(1, 0), by decide⟩⟩
    | Join.left ⟨⟨true⟩⟩ => ⟨⟨(0, 1), by decide⟩⟩
    | Join.right _ => ⟨⟨(1, 1), by decide⟩⟩
  map {x y} f := match x, y, f with
    | Join.left ⟨⟨false⟩⟩, Join.left ⟨⟨false⟩⟩, _ => 𝟙 _
    | Join.left ⟨⟨true⟩⟩, Join.left ⟨⟨true⟩⟩, _ => 𝟙 _
    | Join.left ⟨⟨false⟩⟩, Join.left ⟨⟨true⟩⟩, ⟨g⟩ =>
        absurd (congrArg ULift.down (Discrete.eq_of_hom g)) (by decide)
    | Join.left ⟨⟨true⟩⟩, Join.left ⟨⟨false⟩⟩, ⟨g⟩ =>
        absurd (congrArg ULift.down (Discrete.eq_of_hom g)) (by decide)
    | Join.left ⟨⟨false⟩⟩, Join.right _, _ => homOfLE (by change (1 : Fin 2) ≤ 1 ∧ (0 : Fin 2) ≤ 1; decide)
    | Join.left ⟨⟨true⟩⟩, Join.right _, _ => homOfLE (by change (0 : Fin 2) ≤ 1 ∧ (1 : Fin 2) ≤ 1; decide)
    | Join.right _, Join.right _, _ => 𝟙 _
    | Join.right _, Join.left _, f => PEmpty.elim f
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Inverse functor from `CospanPoset` to `Join (Discrete Bool) (Discrete PUnit)`. -/
private def cospanToJoinBoolPUnit :
    CospanPoset.{u} ⥤ Join (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1}) where
  obj x :=
    match x.down.val.1.val, x.down.val.2.val with
    | 1, 0 => Join.left ⟨⟨false⟩⟩
    | 0, 1 => Join.left ⟨⟨true⟩⟩
    | _, _ => Join.right ⟨PUnit.unit⟩
  map {x y} f :=
    match hx : x.down.val.1.val, hx' : x.down.val.2.val,
          hy : y.down.val.1.val, hy' : y.down.val.2.val with
    | 1, 0, 1, 0 => 𝟙 _
    | 0, 1, 0, 1 => 𝟙 _
    | 1, 0, 1, 1 => PUnit.unit
    | 0, 1, 1, 1 => PUnit.unit
    | 1, 1, 1, 1 => 𝟙 _
    | 0, 0, _, _ => absurd (Prod.ext (Fin.ext hx) (Fin.ext hx')) x.down.property
    | _, _, 0, 0 => absurd (Prod.ext (Fin.ext hy) (Fin.ext hy')) y.down.property
    | 1, 0, 0, 1 => False.elim (by
        have h1 : x.down.val.1.val ≤ y.down.val.1.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).1
        omega)
    | 0, 1, 1, 0 => False.elim (by
        have h2 : x.down.val.2.val ≤ y.down.val.2.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).2
        omega)
    | 1, 1, 1, 0 => False.elim (by
        have h2 : x.down.val.2.val ≤ y.down.val.2.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).2
        omega)
    | 1, 1, 0, 1 => False.elim (by
        have h1 : x.down.val.1.val ≤ y.down.val.1.val := (ULift.up_le.{u, 0}.1 (leOfHom f)).1
        omega)
    | n + 2, _, _, _ => absurd x.down.val.1.isLt (by omega)
    | _, n + 2, _, _ => absurd x.down.val.2.isLt (by omega)
    | _, _, n + 2, _ => absurd y.down.val.1.isLt (by omega)
    | _, _, _, n + 2 => absurd y.down.val.2.isLt (by omega)
  map_id x := by
    obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := x
    fin_cases a₁ <;> fin_cases a₂
    · exact absurd rfl ha
    · rfl
    · rfl
    · rfl
  map_comp {x y z} f g := by
    obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := x
    obtain ⟨⟨⟨b₁, b₂⟩, hb⟩⟩ := y
    obtain ⟨⟨⟨c₁, c₂⟩, hc⟩⟩ := z
    have hf : a₁ ≤ b₁ ∧ a₂ ≤ b₂ := ULift.up_le.{u, 0}.1 (leOfHom f)
    have hg : b₁ ≤ c₁ ∧ b₂ ≤ c₂ := ULift.up_le.{u, 0}.1 (leOfHom g)
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂
    all_goals
      first
      | exact absurd rfl ha
      | exact absurd rfl hb
      | exact absurd rfl hc
      | exact absurd hf.1 (by decide)
      | exact absurd hf.2 (by decide)
      | exact absurd hg.1 (by decide)
      | exact absurd hg.2 (by decide)
      | rfl

private theorem joinBoolPUnitToCospan_comp :
    joinBoolPUnitToCospan.{u} ⋙ cospanToJoinBoolPUnit = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
  · cases x with
    | left b => obtain ⟨⟨b⟩⟩ := b; cases b <;> rfl
    | right u => obtain ⟨⟨⟩⟩ := u; rfl
  · cases x with
    | left bx =>
      obtain ⟨⟨bx⟩⟩ := bx
      cases y with
      | left by' =>
        obtain ⟨⟨by'⟩⟩ := by'
        cases bx <;> cases by'
        · rfl
        · exact absurd (congrArg ULift.down (Discrete.eq_of_hom f.down)) (by decide)
        · exact absurd (congrArg ULift.down (Discrete.eq_of_hom f.down)) (by decide)
        · rfl
      | right _ => cases bx <;> rfl
    | right _ =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right _ => rfl

private theorem cospanToJoinBoolPUnit_comp :
    cospanToJoinBoolPUnit.{u} ⋙ joinBoolPUnitToCospan = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨⟨⟨a₁, a₂⟩, ha⟩⟩ := x
  fin_cases a₁ <;> fin_cases a₂
  · exact absurd rfl ha
  · rfl
  · rfl
  · rfl

/-- Canonical isomorphism `twoPoints ⋆ Δ[0] ≅ Λ[2, 2]`. -/
private def twoPointsJoinPointIsoHorn22 :
    simplicialJoin (twoPoints : SSet.{u}) (Δ[0] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit) ≪≫
    (nerveJoinIso (Discrete (ULift.{u} Bool)) (Discrete PUnit.{u + 1})).symm ≪≫
    { hom := nerveMap joinBoolPUnitToCospan
      inv := nerveMap cospanToJoinBoolPUnit
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
        change (σ ⋙ joinBoolPUnitToCospan) ⋙ cospanToJoinBoolPUnit = σ
        exact (Functor.assoc _ _ _).trans ((congrArg (σ ⋙ ·) joinBoolPUnitToCospan_comp).trans
          (Functor.comp_id σ))
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro σ
        change (σ ⋙ cospanToJoinBoolPUnit) ⋙ joinBoolPUnitToCospan = σ
        exact (Functor.assoc _ _ _).trans ((congrArg (σ ⋙ ·) cospanToJoinBoolPUnit_comp).trans
          (Functor.comp_id σ)) } ≪≫
    horn22IsoNerveCospan.symm

/-- The 5-object poset `Join (ULift (Fin 2)) CospanPoset` indexing the strict diagonal cone
morphism `F ⟶ F × F` over the one-point space. -/
private abbrev DiagPoset : Type u := Join (ULift.{u} (Fin 2)) CospanPoset.{u}

private instance diagPosetHomSubsingleton (x y : DiagPoset.{u}) : Subsingleton (x ⟶ y) := by
  cases x <;> cases y
  · exact ⟨fun (f g : ULift (_ ⟶ _)) ↦ congrArg ULift.up (Subsingleton.elim f.down g.down)⟩
  · exact ⟨fun _ _ ↦ rfl⟩
  · exact ⟨fun f ↦ PEmpty.elim f⟩
  · exact ⟨fun (f g : ULift (_ ⟶ _)) ↦ congrArg ULift.up (Subsingleton.elim f.down g.down)⟩

private def diagPosetDown : DiagPoset.{u + 1} ⥤ DiagPoset.{u} where
  obj x := match x with
    | Join.left ⟨k⟩ => Join.left ⟨k⟩
    | Join.right ⟨c⟩ => Join.right ⟨c⟩
  map {x y} f := match x, y, f with
    | Join.left ⟨_⟩, Join.left ⟨_⟩, ⟨h⟩ =>
        ⟨homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom h)))⟩
    | Join.left _, Join.right _, _ => PUnit.unit
    | Join.right ⟨_⟩, Join.right ⟨_⟩, ⟨h⟩ =>
        ⟨homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom h)))⟩
    | Join.right _, Join.left _, f => PEmpty.elim f
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · rfl
    · rfl
    · exact PEmpty.elim g
    · rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PEmpty.elim g
    · rfl

private def diagPosetNerveLift :
    nerve DiagPoset.{u + 1} ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve DiagPoset.{u}) where
  app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ diagPosetDown)
  naturality _ _ _ := rfl

private def diagFunctor (F : SSet.{u}) : DiagPoset.{u} ⥤ SSet.{u} where
  obj x := match x with
    | Join.left ⟨0⟩ => F
    | Join.left ⟨1⟩ => F ⊗ F
    | Join.right c =>
        (strictSquareDiagram (fst F F) (snd F F) (toOnePoint F) (toOnePoint F)
          (toOnePoint_ext _ _)).obj ⟨c.down.val⟩
  map {x y} f := match x, y, f with
    | Join.left ⟨0⟩, Join.left ⟨0⟩, _ => 𝟙 F
    | Join.left ⟨1⟩, Join.left ⟨1⟩, _ => 𝟙 (F ⊗ F)
    | Join.left ⟨0⟩, Join.left ⟨1⟩, _ => lift (𝟙 F) (𝟙 F)
    | Join.left ⟨1⟩, Join.left ⟨0⟩, ⟨h⟩ =>
        absurd (ULift.up_le.{u, 0}.1 (leOfHom h)) (by decide)
    | Join.left ⟨0⟩, Join.right ⟨⟨(1, 0), _⟩⟩, _ => 𝟙 F
    | Join.left ⟨0⟩, Join.right ⟨⟨(0, 1), _⟩⟩, _ => 𝟙 F
    | Join.left ⟨0⟩, Join.right ⟨⟨(1, 1), _⟩⟩, _ => toOnePoint F
    | Join.left ⟨0⟩, Join.right ⟨⟨(0, 0), h⟩⟩, _ => absurd rfl h
    | Join.left ⟨1⟩, Join.right ⟨⟨(1, 0), _⟩⟩, _ => fst F F
    | Join.left ⟨1⟩, Join.right ⟨⟨(0, 1), _⟩⟩, _ => snd F F
    | Join.left ⟨1⟩, Join.right ⟨⟨(1, 1), _⟩⟩, _ => toOnePoint (F ⊗ F)
    | Join.left ⟨1⟩, Join.right ⟨⟨(0, 0), h⟩⟩, _ => absurd rfl h
    | Join.right c₁, Join.right c₂, ⟨h⟩ =>
        (strictSquareDiagram (fst F F) (snd F F) (toOnePoint F) (toOnePoint F)
          (toOnePoint_ext _ _)).map (homOfLE (ULift.up_le.{u, 0}.2 (ULift.up_le.{u, 0}.1 (leOfHom h))))
    | Join.right _, Join.left _, f => PEmpty.elim f
  map_id x := by
    cases x with
    | left k => obtain ⟨k⟩ := k; fin_cases k <;> rfl
    | right c => exact (strictSquareDiagram _ _ _ _ _).map_id ⟨c.down.val⟩
  map_comp {x y z} f g := by
    cases x with
    | left kx =>
      obtain ⟨kx⟩ := kx
      cases y with
      | left ky =>
        obtain ⟨ky⟩ := ky
        cases z with
        | left kz =>
          obtain ⟨kz⟩ := kz
          have hf' := ULift.up_le.{u, 0}.1 (leOfHom f.down)
          have hg' := ULift.up_le.{u, 0}.1 (leOfHom g.down)
          fin_cases kx <;> fin_cases ky <;> fin_cases kz
          all_goals
            first
            | exact absurd hf' (by decide)
            | exact absurd hg' (by decide)
            | exact (Category.id_comp _).symm
        | right cz =>
          obtain ⟨⟨⟨z₁, z₂⟩, hz⟩⟩ := cz
          have hf' := ULift.up_le.{u, 0}.1 (leOfHom f.down)
          fin_cases kx <;> fin_cases ky <;> fin_cases z₁ <;> fin_cases z₂
          all_goals
            first
            | exact absurd rfl hz
            | exact absurd hf' (by decide)
            | exact (Category.id_comp _).symm
      | right cy =>
        obtain ⟨⟨⟨y₁, y₂⟩, hy⟩⟩ := cy
        cases z with
        | left _ => exact PEmpty.elim g
        | right cz =>
          obtain ⟨⟨⟨z₁, z₂⟩, hz⟩⟩ := cz
          have hg' : y₁ ≤ z₁ ∧ y₂ ≤ z₂ := ULift.up_le.{u, 0}.1 (leOfHom g.down)
          fin_cases kx <;> fin_cases y₁ <;> fin_cases y₂ <;> fin_cases z₁ <;> fin_cases z₂
          all_goals
            first
            | exact absurd rfl hy
            | exact absurd rfl hz
            | exact absurd hg'.1 (by decide)
            | exact absurd hg'.2 (by decide)
            | exact (Category.comp_id _).symm
    | right cx =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right cy =>
        cases z with
        | left _ => exact PEmpty.elim g
        | right cz =>
          exact (strictSquareDiagram _ _ _ _ _).map_comp _ _

private theorem diagFunctor_kanComplex (F : SSet.{u}) [F.KanComplex] (x : DiagPoset.{u}) :
    ((diagFunctor F).obj x).KanComplex := by
  have : (F ⊗ F).KanComplex := kanComplex_prod F F
  cases x with
  | left k =>
    obtain ⟨k⟩ := k
    fin_cases k
    · exact inferInstanceAs F.KanComplex
    · exact kanComplex_prod F F
  | right c =>
    exact strictSquareDiagram_kanComplex (fst F F) (snd F F) (toOnePoint F) (toOnePoint F)
      (toOnePoint_ext _ _) ⟨c.down.val⟩

private theorem inl_joinAssoc (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssoc X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  inl_simplicialJoinAssocIso_hom X Y Z

private theorem joinAssoc_naturality_left {X X' : SSet.{u}} (f : X ⟶ X') (Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Y) ×ₘ 𝟙 Z) ≫
        (joinAssoc X' Y Z).hom =
      (joinAssoc X Y Z).hom ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (simplicialJoin Y Z)) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, joinAssoc_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private abbrev stdOneIsoNerveULiftFin2 :
    (Δ[1] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 2)) :=
  stdSimplex.isoNerve 1

private def arrDiag (F : SSet.{u}) : ULift.{u} (Fin 2) ⥤ SSet.{u} where
  obj k := match k.down with
    | 0 => F
    | 1 => onePointSpace.{u}.obj
  map {a b} h := match ha : a.down, hb : b.down with
    | 0, 0 => 𝟙 F
    | 1, 1 => 𝟙 onePointSpace.{u}.obj
    | 0, 1 => toOnePoint F
    | 1, 0 => absurd (by
        have hle : a.down ≤ b.down := ULift.up_le.{u, 0}.1 (leOfHom h)
        rw [ha, hb] at hle; exact hle) (by decide)
  map_id a := by obtain ⟨a⟩ := a; fin_cases a <;> rfl
  map_comp {a b c} h₁ h₂ := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    have h₁' := ULift.up_le.{u, 0}.1 (leOfHom h₁)
    have h₂' := ULift.up_le.{u, 0}.1 (leOfHom h₂)
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      first
      | exact absurd h₁' (by decide)
      | exact absurd h₂' (by decide)
      | exact (Category.id_comp _).symm

private theorem arrDiag_kanComplex (F : SSet.{u}) [F.KanComplex] (k : ULift.{u} (Fin 2)) :
    ((arrDiag F).obj k).KanComplex := by
  obtain ⟨k⟩ := k; fin_cases k
  · exact inferInstanceAs F.KanComplex
  · exact onePointSpace.{u}.property

private def arrProj : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ ULift.{u} (Fin 2) where
  obj x := match x with
    | Join.left _ => ⟨0⟩
    | Join.right c =>
        match c.down.val.1.val, c.down.val.2.val with
        | 1, 1 => ⟨1⟩
        | _, _ => ⟨0⟩
  map {x y} h := match x, y, h with
    | Join.left _, Join.left _, _ => 𝟙 _
    | Join.left _, Join.right c, _ => homOfLE (by
        dsimp only
        split <;> exact ULift.up_le.{0, u}.2 (Fin.zero_le _))
    | Join.right _, Join.left _, h => PEmpty.elim h
    | Join.right ⟨⟨⟨a₁, a₂⟩, ha⟩⟩, Join.right ⟨⟨⟨b₁, b₂⟩, hb⟩⟩, h => homOfLE (by
        have hh' : a₁ ≤ b₁ ∧ a₂ ≤ b₂ := leOfHom h.down
        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
        all_goals
          first
          | exact absurd rfl ha
          | exact absurd rfl hb
          | exact absurd hh'.1 (by decide)
          | exact absurd hh'.2 (by decide)
          | exact le_rfl
          | exact ULift.up_le.{0, u}.2 (by decide))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def diagIncl0 : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ DiagPoset.{u} :=
  Join.mapPair (Functor.const _ |>.obj ⟨(0 : Fin 2)⟩) (𝟭 CospanPoset.{u})

private theorem diagIncl0_comp_diagFunctor (F : SSet.{u}) :
    diagIncl0.{u} ⋙ diagFunctor F = arrProj.{u} ⋙ arrDiag F := by
  have hobj : ∀ x, (diagIncl0.{u} ⋙ diagFunctor F).obj x = (arrProj.{u} ⋙ arrDiag F).obj x := by
    intro x
    cases x with
    | left _ => rfl
    | right c =>
      obtain ⟨⟨⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩, ha⟩⟩ := c
      match a₁, a₂ with
      | 0, 0 => exact absurd rfl ha
      | 1, 0 => rfl
      | 0, 1 => rfl
      | 1, 1 => rfl
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  refine CategoryTheory.Functor.ext hobj (fun x y f ↦ ?_)
  cases x with
  | left _ =>
    cases y with
    | left _ =>
      change 𝟙 F = eqToHom rfl ≫ 𝟙 F ≫ eqToHom rfl
      rw [eqToHom_refl, Category.id_comp, Category.comp_id]
    | right c =>
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := c
      match b₁, b₂ with
      | 0, 0 => exact absurd rfl hb
      | 1, 0 =>
        change 𝟙 F = eqToHom rfl ≫ 𝟙 F ≫ eqToHom rfl
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 0, 1 =>
        change 𝟙 F = eqToHom rfl ≫ 𝟙 F ≫ eqToHom rfl
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 1, 1 => exact toOnePoint_ext _ _
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  | right cx =>
    cases y with
    | left _ => exact PEmpty.elim f
    | right cy =>
      obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩, ha⟩⟩ := cx
      obtain ⟨⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩, hb⟩⟩ := cy
      have hf' : (⟨a₁, ha₁⟩ : Fin 2) ≤ ⟨b₁, hb₁⟩ ∧ (⟨a₂, ha₂⟩ : Fin 2) ≤ ⟨b₂, hb₂⟩ :=
        leOfHom f.down
      have h1 : a₁ ≤ b₁ := hf'.1
      have h2 : a₂ ≤ b₂ := hf'.2
      match a₁, a₂, b₁, b₂ with
      | 0, 0, _, _ => exact absurd rfl ha
      | _, _, 0, 0 => exact absurd rfl hb
      | 1, 0, 1, 0 =>
        change 𝟙 F = eqToHom rfl ≫ 𝟙 F ≫ eqToHom rfl
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 0, 1, 0, 1 =>
        change 𝟙 F = eqToHom rfl ≫ 𝟙 F ≫ eqToHom rfl
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 1, 1, 1, 1 =>
        change 𝟙 onePointSpace.{u}.obj = eqToHom rfl ≫ 𝟙 onePointSpace.{u}.obj ≫ eqToHom rfl
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]
      | 1, 0, 1, 1 => exact toOnePoint_ext _ _
      | 0, 1, 1, 1 => exact toOnePoint_ext _ _
      | 1, 0, 0, 1 => omega
      | 0, 1, 1, 0 => omega
      | 1, 1, 1, 0 => omega
      | 1, 1, 0, 1 => omega
      | _ + 2, _, _, _ => omega
      | _, _ + 2, _, _ => omega
      | _, _, _ + 2, _ => omega
      | _, _, _, _ + 2 => omega

/-- Base isomorphism `(twoPoints ⋆ Δ[0]) ≅ N(CospanPoset)`. -/
private def diagBaseIso :
    simplicialJoin (twoPoints : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≅
      nerve CospanPoset.{u + 1} :=
  twoPointsJoinPointIsoHorn22 ≪≫ horn22IsoNerveCospan

/-- Chart `Δ[1] ⋆ (twoPoints ⋆ Δ[0]) ⟶ ULift (N(DiagPoset))`. -/
private def diagChart :
    simplicialJoin (Δ[1] : SSet.{u + 1})
      (simplicialJoin (twoPoints : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve DiagPoset.{u}) :=
  simplicialJoinBifunctor.map (stdOneIsoNerveULiftFin2.hom ×ₘ diagBaseIso.hom) ≫
    (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv ≫ diagPosetNerveLift

private theorem diagKappa_inr (F : SSet.{u}) [F.KanComplex] :
    simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫
      diagChart.{u} ≫ strictKanDiagramNerve (diagFunctor F) (diagFunctor_kanComplex F) =
      SSet.const (spaces.ofKan onePointSpace.{u}) := by
  have h1 : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
      (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom =
      simplicialJoinInr twoPoints Δ[0] ≫ simplicialJoinInr Δ[1] (simplicialJoin twoPoints Δ[0]) := by
    rw [← mapInr_joinAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  have hchart : (SSet.yonedaEquiv (simplicialJoinInr twoPoints Δ[0] ≫
      simplicialJoinInr (Δ[1] : SSet.{u + 1}) (simplicialJoin twoPoints Δ[0]) ≫ diagChart.{u})) =
      ULift.up (nerveEquiv.symm (Join.right ⟨⟨(1, 1), by decide⟩⟩)) := by
    have hr : simplicialJoinInr (Δ[1] : SSet.{u + 1}) (simplicialJoin twoPoints Δ[0]) ≫
        diagChart.{u} =
        diagBaseIso.hom ≫ nerveMap (Join.inclRight (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) ≫
          diagPosetNerveLift := by
      dsimp only [diagChart]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc]
      congr 1
      exact nerveJoinIso_inr (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}
    have h0 : simplicialJoinInr twoPoints (Δ[0] : SSet.{u + 1}) ≫ diagBaseIso.hom =
        stdZeroIsoNerveDiscretePUnit.hom ≫
          nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
          nerveMap joinBoolPUnitToCospan := by
      dsimp only [diagBaseIso, twoPointsJoinPointIsoHorn22]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      rw [Iso.inv_hom_id, Category.comp_id, ← Category.assoc (simplicialJoinInr _ _),
        show (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit).hom =
          twoPointsIsoNerveBool.hom ×ₘ stdZeroIsoNerveDiscretePUnit.hom from rfl,
        simplicialJoinInr_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc]
      congr 1
      exact nerveJoinIso_inr (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})
    rw [hr, ← Category.assoc, h0, Category.assoc, Category.assoc]
    apply ULift.ext
    exact ComposableArrows.ext₀ rfl
  rw [← Category.assoc (simplicialJoinInr twoPoints Δ[0]),
    ← Category.assoc _ diagChart.{u} (strictKanDiagramNerve (diagFunctor F) (diagFunctor_kanComplex F)),
    SSet.yonedaEquiv_comp, Category.assoc, hchart]
  exact (strictKanDiagramNerve_vertex (diagFunctor F) (diagFunctor_kanComplex F)
    (Join.right ⟨⟨(1, 1), by decide⟩⟩)).trans rfl

private def diagKappaStrict (F : SSet.{u}) [F.KanComplex] :
    simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace.{u}) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
  (simplicialOvercategoryHomEquiv _ _).symm
    ⟨(joinAssoc Δ[1] twoPoints Δ[0]).hom ≫ diagChart.{u} ≫
        strictKanDiagramNerve (diagFunctor F) (diagFunctor_kanComplex F),
      diagKappa_inr F⟩

private def diagQStrict (F : SSet.{u}) [F.KanComplex] :
    simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶
      simplicialOvercategory (SSet.const (spaces.ofKan onePointSpace.{u}) :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
  simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ diagKappaStrict F

private theorem diagKappaStrict_isConstantConeMorphism (F : SSet.{u}) [F.KanComplex] :
    IsConstantConeMorphism
      (overcategoryVertex (spacesEdgeOfHom (X := KanCat.of F) (Y := onePointSpace.{u})
        (ObjectProperty.homMk (toOnePoint F))))
      (diagQStrict F) (diagKappaStrict F) := by
  let tF : Edge (spaces.ofKan (KanCat.of F)) (spaces.ofKan onePointSpace.{u}) :=
    spacesEdgeOfHom (X := KanCat.of F) (Y := onePointSpace.{u})
      (ObjectProperty.homMk (toOnePoint F))
  let D := diagFunctor F
  let hD := diagFunctor_kanComplex F
  let κ_amb := diagChart.{u} ≫ strictKanDiagramNerve D hD
  refine ⟨?_, rfl⟩
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  change overcategoryJoinDiagram _ _ = overcategoryJoinDiagram _ _
  have hlhs : overcategoryJoinDiagram _
      (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 twoPoints) ≫ diagKappaStrict F) =
      (joinAssoc Δ[0] twoPoints Δ[0]).hom ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
          κ_amb := by
    rw [overcategoryJoinDiagram_comp]
    have hκ_diag : overcategoryJoinDiagram _ (diagKappaStrict F) =
        (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫ κ_amb :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply _)
    rw [hκ_diag, ← Category.assoc, joinAssoc_naturality_left, Category.assoc]
  have hrhs : overcategoryJoinDiagram _
      (SSet.const (overcategoryVertex tF) : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ _) =
      simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm tF.edge := by
    have hconst : (SSet.const (overcategoryVertex tF) :
        simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ _) =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (overcategoryVertex tF) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hconst, overcategoryJoinDiagram_comp]
    congr 1
    change (simplicialOvercategoryVertexEquiv _ (overcategoryVertex tF)).val = _
    exact simplicialOvercategoryVertexEquiv_overcategoryVertex tF
  let incl0 := diagIncl0.{u}
  have hD0 : incl0 ⋙ D = arrProj.{u} ⋙ arrDiag F := diagIncl0_comp_diagFunctor F
  let u₀ : (Δ[1] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
    stdOneIsoNerveULiftFin2.hom ≫
      { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙
          { obj k := ⟨k.down⟩
            map h := homOfLE (X := ULift.{u} (Fin 2)) (leOfHom (X := ULift.{u + 1} (Fin 2)) h) })
        naturality _ _ _ := rfl }
  have hu₀ : u₀ ≫ strictKanDiagramNerve (arrDiag F) (arrDiag_kanComplex F) =
      SSet.yonedaEquiv.symm tF.edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ = _
    congr 1
    refine ComposableArrows.ext₁ ?_ ?_ ?_
    · rfl
    · rfl
    · exact ObjectProperty.hom_ext _ (toOnePoint_ext _ _)
  let downCospan : CospanPoset.{u + 1} ⥤ CospanPoset.{u} :=
    { obj c := ⟨c.down⟩
      map h := homOfLE (X := CospanPoset.{u}) (leOfHom (X := CospanPoset.{u + 1}) h) }
  let downJoin : Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1} ⥤
      Join (Discrete PUnit.{u + 1}) CospanPoset.{u} :=
    Join.mapPair (Functor.const (Discrete PUnit.{u + 2}) |>.obj ⟨PUnit.unit⟩) downCospan
  let p₀ : Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1} ⥤ ULift.{u} (Fin 2) :=
    downJoin ⋙ arrProj.{u}
  let mL : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
    (joinAssoc Δ[0] twoPoints Δ[0]).hom ≫
      simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
      (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
      { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ p₀)
        naturality _ _ _ := rfl }
  let mR : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))) :=
    simplicialJoinBifunctor.map (stdSimplex.isTerminalObj₀.from _ ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso 0 0).hom ≫ u₀
  have hmL : (joinAssoc Δ[0] twoPoints Δ[0]).hom ≫
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
        κ_amb = mL ≫ strictKanDiagramNerve (arrDiag F) (arrDiag_kanComplex F) := by
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ stdOneIsoNerveULiftFin2.hom =
        stdZeroIsoNerveDiscretePUnit.hom ≫ nerveMap (Functor.const _ |>.obj ⟨(0 : Fin 2)⟩) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
    let downJoinNerve : nerve (Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Join (Discrete PUnit.{u + 1}) CospanPoset.{u})) :=
      { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ downJoin)
        naturality _ _ _ := rfl }
    have hstep : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ diagChart.{u} =
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
          (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
          downJoinNerve ≫
          (SSet.uliftFunctor.{u + 1, u}).map (nerveMap incl0) := by
      dsimp only [diagChart]
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp]
      have hp : ((stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ (stdOneIsoNerveULiftFin2.hom ×ₘ diagBaseIso.hom)) =
          (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
            (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) :=
        Prod.ext hδ1 (by simp)
      rw [hp, Functor.map_comp]
      simp only [Category.assoc]
      refine whisker_eq _ ?_
      have hnat := nerveJoinIso_naturality
        (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
        (𝟭 CospanPoset.{u + 1})
      have hnat' : simplicialJoinBifunctor.map
          (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) ≫
          (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv =
          (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
            nerveMap (Join.mapPair
              (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
              (𝟭 CospanPoset.{u + 1})) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        exact ((congrArg ((nerveJoinIso _ _).inv ≫ ·) hnat).trans
          ((Iso.inv_hom_id_assoc (LeanFormalizations.Quasicategories.nerveJoinIso
            (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) _).trans
            (by rw [nerveMap_id']; rfl))).symm
      rw [← Category.assoc, hnat', Category.assoc]
      refine whisker_eq _ ?_
      ext ⟨⟨n⟩⟩ σ
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun x ↦ by
        change diagPosetDown.obj ((Join.mapPair
            (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(0 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
            (𝟭 CospanPoset.{u + 1})).obj (σ.obj x)) = incl0.obj (downJoin.obj (σ.obj x))
        cases σ.obj x <;> rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
    dsimp only [κ_amb]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), hstep, Category.assoc, Category.assoc,
      Category.assoc, strictKanDiagramNerve_restrict]
    have hD0' : strictKanDiagramNerve (incl0 ⋙ D) (fun a ↦ hD (incl0.obj a)) =
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap arrProj.{u}) ≫
          strictKanDiagramNerve (arrDiag F) (arrDiag_kanComplex F) := by
      rw [strictKanDiagramNerve_restrict]
      congr 1
    rw [hD0']
    dsimp only [mL]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    rw [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext ⟨⟨n⟩⟩ σ
    apply ULift.ext
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hmL_eq_mR : mL = mR := by
    have hposet {T : SSet.{u + 1}} (f g : T ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} (Fin 2))))
        (hv : ∀ x : T _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
      ext ⟨⟨d⟩⟩ x
      apply ULift.ext
      refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      let φ : op ⦋d⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op
      have hf := ConcreteCategory.congr_hom (f.naturality φ) x
      have hg := ConcreteCategory.congr_hom (g.naturality φ) x
      have h0 := hv (T.map φ x)
      have h1 : (f.app (op ⦋d⦌) x).down.obj k = (f.app (op ⦋0⦌) (T.map φ x)).down.obj 0 :=
        congrArg (fun s : ULift (ComposableArrows (ULift.{u} (Fin 2)) 0) ↦ s.down.obj 0) hf.symm
      have h2 : (g.app (op ⦋d⦌) x).down.obj k = (g.app (op ⦋0⦌) (T.map φ x)).down.obj 0 :=
        congrArg (fun s : ULift (ComposableArrows (ULift.{u} (Fin 2)) 0) ↦ s.down.obj 0) hg.symm
      exact h1.trans ((congrArg (fun s ↦ s.down.obj 0) h0).trans h2.symm)
    have hnj_inl_p : simplicialJoinInl (nerve (Discrete PUnit.{u + 2})) (nerve CospanPoset.{u + 1}) ≫
        (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv =
        nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) :=
      nerveJoinIso_inl _ _
    have hnj_inr_p : simplicialJoinInr (nerve (Discrete PUnit.{u + 2})) (nerve CospanPoset.{u + 1}) ≫
        (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv =
        nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) :=
      nerveJoinIso_inr _ _
    have hnj_inl_b : simplicialJoinInl (nerve (Discrete (ULift.{u + 1} Bool))) (nerve (Discrete PUnit.{u + 2})) ≫
        (nerveJoinIso (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})).inv =
        nerveMap (Join.inclLeft (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) :=
      nerveJoinIso_inl _ _
    have hnj_inr_b : simplicialJoinInr (nerve (Discrete (ULift.{u + 1} Bool))) (nerve (Discrete PUnit.{u + 2})) ≫
        (nerveJoinIso (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})).inv =
        nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) :=
      nerveJoinIso_inr _ _
    apply hposet
    intro x
    rcases simplicialJoin_vertex_mem_range _ _ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hR : mR.app (op ⦋0⦌) ((simplicialJoinInl _ Δ[0]).app (op ⦋0⦌) a) =
          ULift.up (ComposableArrows.mk₀ ⟨(0 : Fin 2)⟩) := by
        have h1 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫ mR =
            stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) ≫ u₀ := by
          dsimp only [mR]
          rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
            Category.assoc (stdSimplex.isTerminalObj₀.from _),
            simplicialJoinStdIso_zero_zero_inl, Category.assoc]
        have := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) a
        exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
      rw [hR]
      rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) twoPoints a with ⟨a₀, rfl⟩ | ⟨a₁, rfl⟩
      · have h1 : simplicialJoinInl Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫
            (joinAssoc Δ[0] twoPoints Δ[0]).hom = simplicialJoinInl Δ[0] (simplicialJoin twoPoints Δ[0]) := by
          rw [inl_joinAssoc, simplicialJoinInl_naturality, Category.id_comp]
        have h2 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (simplicialJoin twoPoints Δ[0]) ≫
            simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ diagBaseIso.hom) ≫
            (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv =
            stdZeroIsoNerveDiscretePUnit.hom ≫
              nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) := by
          rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hnj_inl_p]
        have h3 : simplicialJoinInl Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫ mL =
            stdZeroIsoNerveDiscretePUnit.hom ≫
              nerveMap (Join.inclLeft (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
              { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ p₀)
                naturality _ _ _ := rfl } := by
          dsimp only [mL]
          rw [reassoc_of% h1, reassoc_of% h2]
          rfl
        have := ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋0⦌)) a₀
        exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
      · have h1 : simplicialJoinInr Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫
            (joinAssoc Δ[0] twoPoints Δ[0]).hom =
            simplicialJoinInl twoPoints Δ[0] ≫ simplicialJoinInr Δ[0] (simplicialJoin twoPoints Δ[0]) := by
          rw [← Category.assoc, ← simplicialJoinInl_naturality (simplicialJoinInr Δ[0] twoPoints)
            (𝟙 Δ[0]), Category.assoc, mapInr_joinAssoc]
        have h2 : simplicialJoinInl twoPoints (Δ[0] : SSet.{u + 1}) ≫ diagBaseIso.hom =
            twoPointsIsoNerveBool.hom ≫
              nerveMap (Join.inclLeft (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
              nerveMap joinBoolPUnitToCospan := by
          dsimp only [diagBaseIso, twoPointsJoinPointIsoHorn22]
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
          rw [Iso.inv_hom_id, Category.comp_id, ← Category.assoc (simplicialJoinInl _ _),
            show (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit).hom =
              twoPointsIsoNerveBool.hom ×ₘ stdZeroIsoNerveDiscretePUnit.hom from rfl,
            simplicialJoinInl_naturality, Category.assoc,
            ← Category.assoc (simplicialJoinInl _ _), hnj_inl_b]
        have h3 : simplicialJoinInr Δ[0] twoPoints ≫ simplicialJoinInl _ Δ[0] ≫ mL =
            twoPointsIsoNerveBool.hom ≫
              nerveMap (Join.inclLeft (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
              nerveMap joinBoolPUnitToCospan ≫
              nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
              { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ p₀)
                naturality _ _ _ := rfl } := by
          dsimp only [mL]
          rw [reassoc_of% h1,
            ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _),
            simplicialJoinInr_naturality, Category.assoc,
            reassoc_of% hnj_inr_p, reassoc_of% h2]
          rfl
        have hval := ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋0⦌)) a₁
        refine hval.trans (ULift.ext (ComposableArrows.ext₀ ?_))
        change (p₀.obj (Join.right (joinBoolPUnitToCospan.obj
          (Join.left ((twoPointsIsoNerveBool.hom.app (op ⦋0⦌) a₁).obj 0))))) = ⟨(0 : Fin 2)⟩
        cases h0 : (twoPointsIsoNerveBool.hom.app (op ⦋0⦌) a₁).obj 0 with
        | mk x =>
          rcases x with ⟨b⟩
          cases b <;> rfl
    · have hR : mR.app (op ⦋0⦌) ((simplicialJoinInr _ Δ[0]).app (op ⦋0⦌) b) =
          ULift.up (ComposableArrows.mk₀ ⟨(1 : Fin 2)⟩) := by
        have h1 : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫ mR =
            stdSimplex.δ (0 : Fin 2) ≫ u₀ := by
          dsimp only [mR]
          rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
            simplicialJoinStdIso_zero_zero_inr]
        obtain rfl : b = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
        have := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
        exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
      have hL : mL.app (op ⦋0⦌) ((simplicialJoinInr _ Δ[0]).app (op ⦋0⦌) b) =
          ULift.up (ComposableArrows.mk₀ ⟨(1 : Fin 2)⟩) := by
        have h1 : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫
            (joinAssoc Δ[0] twoPoints Δ[0]).hom =
            simplicialJoinInr twoPoints Δ[0] ≫ simplicialJoinInr Δ[0] (simplicialJoin twoPoints Δ[0]) := by
          rw [← mapInr_joinAssoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        have h2 : simplicialJoinInr twoPoints (Δ[0] : SSet.{u + 1}) ≫ diagBaseIso.hom =
            stdZeroIsoNerveDiscretePUnit.hom ≫
              nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
              nerveMap joinBoolPUnitToCospan := by
          dsimp only [diagBaseIso, twoPointsJoinPointIsoHorn22]
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
          rw [Iso.inv_hom_id, Category.comp_id, ← Category.assoc (simplicialJoinInr _ _),
            show (twoPointsIsoNerveBool.prod stdZeroIsoNerveDiscretePUnit).hom =
              twoPointsIsoNerveBool.hom ×ₘ stdZeroIsoNerveDiscretePUnit.hom from rfl,
            simplicialJoinInr_naturality, Category.assoc,
            ← Category.assoc (simplicialJoinInr _ _), hnj_inr_b]
        have h3 : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints) Δ[0] ≫ mL =
            stdZeroIsoNerveDiscretePUnit.hom ≫
              nerveMap (Join.inclRight (Discrete (ULift.{u + 1} Bool)) (Discrete PUnit.{u + 2})) ≫
              nerveMap joinBoolPUnitToCospan ≫
              nerveMap (Join.inclRight (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ≫
              { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ p₀)
                naturality _ _ _ := rfl } := by
          dsimp only [mL]
          rw [reassoc_of% h1,
            ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u + 1}) _),
            simplicialJoinInr_naturality, Category.assoc,
            reassoc_of% hnj_inr_p, reassoc_of% h2]
          rfl
        have := ConcreteCategory.congr_hom (NatTrans.congr_app h3 (op ⦋0⦌)) b
        exact this.trans (ULift.ext (ComposableArrows.ext₀ rfl))
      exact hL.trans hR.symm
  rw [hlhs, hrhs, hmL, hmL_eq_mR]
  dsimp only [mR]
  rw [Category.assoc, Category.assoc, hu₀]

/-- The object map of `joinCospanNerveIsoSquare` on a simplex: the cone point goes to `(0, 0)` and
the cospan vertices go to themselves. -/
private def joinCospanToSquareObj (x : Join (Discrete PUnit.{u + 1}) CospanPoset.{u}) :
    SquarePoset.{u} :=
  match x with
  | Join.left _ => ⟨(0, 0)⟩
  | Join.right c => ⟨c.down.val⟩

/-- `joinCospanNerveIsoSquare` as the nerve of an explicit functor. -/
private def joinCospanToSquare : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ SquarePoset.{u} where
  obj := joinCospanToSquareObj
  map {x y} f := homOfLE (X := SquarePoset.{u}) (by
    cases x with
    | left _ => exact ⟨Fin.zero_le _, Fin.zero_le _⟩
    | right cx =>
      cases y with
      | left _ => exact PEmpty.elim f
      | right cy => exact leOfHom (X := CospanPoset.{u}) f.down)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem joinCospanNerveIsoSquare_hom_eq :
    joinCospanNerveIsoSquare.{u}.hom = nerveMap joinCospanToSquare := by
  unfold joinCospanNerveIsoSquare joinRemoveBotNerveIso
  dsimp only
  congr 1
  exact CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem joinCospanNerveIsoSquare_hom_app_obj {n : SimplexCategory}
    (σ : (nerve (Join (Discrete PUnit.{u + 1}) CospanPoset.{u})).obj (op n)) (k : Fin (n.len + 1)) :
    (joinCospanNerveIsoSquare.hom.app (op n) σ).obj k = joinCospanToSquareObj (σ.obj k) := by
  rw [joinCospanNerveIsoSquare_hom_eq]
  rfl

private theorem diagQStrict_isLimitDiagram (F : SSet.{u}) [F.KanComplex] :
    IsLimitDiagram (diagQStrict F) := by
  have : (F ⊗ F).KanComplex := kanComplex_prod F F
  let D := diagFunctor F
  let hD := diagFunctor_kanComplex F
  let κ_amb := diagChart.{u} ≫ strictKanDiagramNerve D hD
  rw [isLimitDiagram_overcategory_iff]
  let S_prod := strictKanSquareNerve (fst F F) (snd F F) (toOnePoint F) (toOnePoint F)
    (toOnePoint_ext _ _)
  have hpb_prod : IsPullback (fst F F) (snd F F) (toOnePoint F) (toOnePoint F) :=
    IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (fst F F) (snd F F) (toOnePoint_ext _ _)) fun s ↦
        ⟨lift s.fst s.snd, lift_fst _ _, lift_snd _ _, fun {m} hm₁ hm₂ ↦ by
          change m ≫ fst F F = s.fst at hm₁
          change m ≫ snd F F = s.snd at hm₂
          apply CartesianMonoidalCategory.hom_ext
          · rw [hm₁, lift_fst]
          · rw [hm₂, lift_snd]⟩)
  have hF_to : Fibration (toOnePoint F) := fibration_toOnePoint F
  have hS_lim : IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ S_prod) :=
    isPullbackSquare_strictKanSquareNerve (fst F F) (snd F F) (toOnePoint F) (toOnePoint F)
      hpb_prod
  have hcone_eq : overcategoryAmbientCone _ (diagQStrict F) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ twoPointsJoinPointIsoHorn22.hom) ≫
        horn22LeftConeIsoSquare.hom ≫ S_prod := by
    have h1 : overcategoryAmbientCone _ (diagQStrict F) =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (simplicialJoin twoPoints Δ[0])) ≫
          κ_amb := by
      rw [overcategoryAmbientCone, diagQStrict, overcategoryJoinDiagram_comp]
      have hκ_diag : overcategoryJoinDiagram _ (diagKappaStrict F) =
          (joinAssoc (Δ[1] : SSet.{u + 1}) twoPoints Δ[0]).hom ≫ κ_amb :=
        congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply _)
      rw [hκ_diag, ← Category.assoc _ (joinAssoc Δ[1] twoPoints Δ[0]).hom, joinAssoc_naturality_left,
        Category.assoc, Iso.inv_hom_id_assoc]
    rw [h1]
    let incl1 : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ DiagPoset.{u} :=
      Join.mapPair (Functor.const _ |>.obj ⟨(1 : Fin 2)⟩) (𝟭 CospanPoset.{u})
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ stdOneIsoNerveULiftFin2.hom =
        stdZeroIsoNerveDiscretePUnit.hom ≫ nerveMap (Functor.const _ |>.obj ⟨(1 : Fin 2)⟩) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      exact ComposableArrows.ext₀ rfl
    let downCospan1 : CospanPoset.{u + 1} ⥤ CospanPoset.{u} :=
      { obj c := ⟨c.down⟩
        map h := homOfLE (X := CospanPoset.{u}) (leOfHom (X := CospanPoset.{u + 1}) h) }
    let downJoin1 : Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1} ⥤
        Join (Discrete PUnit.{u + 1}) CospanPoset.{u} :=
      Join.mapPair (Functor.const (Discrete PUnit.{u + 2}) |>.obj ⟨PUnit.unit⟩) downCospan1
    let downJoinNerve1 : nerve (Join (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Join (Discrete PUnit.{u + 1}) CospanPoset.{u})) :=
      { app _ := TypeCat.ofHom fun σ ↦ ULift.up (σ ⋙ downJoin1)
        naturality _ _ _ := rfl }
    have hstep : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ diagChart.{u} =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ twoPointsJoinPointIsoHorn22.hom) ≫
          simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ horn22IsoNerveCospan.hom) ≫
          (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
          downJoinNerve1 ≫
          (SSet.uliftFunctor.{u + 1, u}).map (nerveMap incl1) := by
      dsimp only [diagChart, diagBaseIso, Iso.trans_hom]
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp]
      have hp : ((stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫
          (stdOneIsoNerveULiftFin2.hom ×ₘ (twoPointsJoinPointIsoHorn22.hom ≫ horn22IsoNerveCospan.hom))) =
          (𝟙 Δ[0] ×ₘ twoPointsJoinPointIsoHorn22.hom) ≫
            (stdZeroIsoNerveDiscretePUnit.hom ×ₘ horn22IsoNerveCospan.hom) ≫
            (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj
              (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) :=
        Prod.ext (hδ0.trans (Category.id_comp _).symm) (by simp)
      rw [hp, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      refine whisker_eq _ (whisker_eq _ ?_)
      have hnat := nerveJoinIso_naturality
        (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
        (𝟭 CospanPoset.{u + 1})
      have hnat' : simplicialJoinBifunctor.map
          (nerveMap (Functor.const (Discrete PUnit.{u + 2}) |>.obj
            (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2))) ×ₘ 𝟙 _) ≫
          (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv =
          (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
            nerveMap (Join.mapPair
              (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
              (𝟭 CospanPoset.{u + 1})) := by
        rw [Iso.comp_inv_eq, Category.assoc]
        exact ((congrArg ((nerveJoinIso _ _).inv ≫ ·) hnat).trans
          ((Iso.inv_hom_id_assoc (LeanFormalizations.Quasicategories.nerveJoinIso
            (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}) _).trans
            (by rw [nerveMap_id']; rfl))).symm
      rw [← Category.assoc, hnat', Category.assoc]
      refine whisker_eq _ ?_
      ext ⟨⟨n⟩⟩ σ
      apply ULift.ext
      exact CategoryTheory.Functor.ext (fun x ↦ by
        change diagPosetDown.obj ((Join.mapPair
            (Functor.const (Discrete PUnit.{u + 2}) |>.obj (⟨(1 : Fin 2)⟩ : ULift.{u + 1} (Fin 2)))
            (𝟭 CospanPoset.{u + 1})).obj (σ.obj x)) = incl1.obj (downJoin1.obj (σ.obj x))
        cases σ.obj x <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    dsimp only [κ_amb, S_prod]
    rw [← Category.assoc (simplicialJoinBifunctor.map _), hstep, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, strictKanDiagramNerve_restrict, strictKanSquareNerve_eq]
    have hsq : horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
        simplicialJoinBifunctor.map (stdZeroIsoNerveDiscretePUnit.hom ×ₘ horn22IsoNerveCospan.hom) ≫
          (nerveJoinIso (Discrete PUnit.{u + 2}) CospanPoset.{u + 1}).inv ≫
          joinCospanNerveIsoSquare.hom := by
      dsimp only [horn22LeftConeIsoSquare]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
      rfl
    rw [← Category.assoc (horn22LeftConeIsoSquare.hom), hsq, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    let jToSq : Join (Discrete PUnit.{u + 1}) CospanPoset.{u} ⥤ SquarePoset.{u} :=
      { obj x := match x with
          | Join.left _ => ⟨(0, 0)⟩
          | Join.right c => ⟨c.down.val⟩
        map {x y} f := homOfLE (X := SquarePoset.{u}) (by
          cases x with
          | left _ => exact ⟨Fin.zero_le _, Fin.zero_le _⟩
          | right cx =>
            cases y with
            | left _ => exact PEmpty.elim f
            | right cy => exact leOfHom (X := CospanPoset.{u}) f.down)
        map_id _ := Subsingleton.elim _ _
        map_comp _ _ := Subsingleton.elim _ _ }
    have hD1 : incl1 ⋙ D = jToSq ⋙ strictSquareDiagram (fst F F) (snd F F)
        (toOnePoint F) (toOnePoint F) (toOnePoint_ext _ _) := by
      refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
      · cases x with
        | left _ => rfl
        | right c => rfl
      · cases x with
        | left _ =>
          cases y with
          | left _ =>
            change 𝟙 (F ⊗ F) = eqToHom rfl ≫ 𝟙 (F ⊗ F) ≫ eqToHom rfl
            simp only [eqToHom_refl, Category.comp_id]
          | right c =>
            obtain ⟨⟨⟨b₁, b₂⟩, hb⟩⟩ := c
            fin_cases b₁ <;> fin_cases b₂
            · exact absurd rfl hb
            · change snd F F = eqToHom rfl ≫ snd F F ≫ eqToHom rfl
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            · change fst F F = eqToHom rfl ≫ fst F F ≫ eqToHom rfl
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            · exact toOnePoint_ext _ _
        | right cx =>
          cases y with
          | left _ => exact PEmpty.elim f
          | right cy =>
            change (strictSquareDiagram (fst F F) (snd F F) (toOnePoint F) (toOnePoint F)
                (toOnePoint_ext _ _)).map (jToSq.map f) =
              eqToHom rfl ≫ (strictSquareDiagram (fst F F) (snd F F) (toOnePoint F) (toOnePoint F)
                (toOnePoint_ext _ _)).map (jToSq.map f) ≫ eqToHom rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hD1' : strictKanDiagramNerve (incl1 ⋙ D) (fun a ↦ hD (incl1.obj a)) =
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap jToSq) ≫
          strictKanDiagramNerve (strictSquareDiagram (fst F F) (snd F F)
            (toOnePoint F) (toOnePoint F) (toOnePoint_ext _ _))
            (strictSquareDiagram_kanComplex _ _ _ _ _) := by
      rw [strictKanDiagramNerve_restrict]
      congr 1
    rw [hD1', ← Category.assoc, ← Category.assoc joinCospanNerveIsoSquare.hom]
    refine congrArg (· ≫ strictKanDiagramNerve (strictSquareDiagram (fst F F) (snd F F)
      (toOnePoint F) (toOnePoint F) (toOnePoint_ext _ _))
      (strictSquareDiagram_kanComplex _ _ _ _ _)) ?_
    ext ⟨⟨n⟩⟩ σ
    apply ULift.ext
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    change jToSq.obj (downJoin1.obj (σ.obj k)) =
      ((joinCospanNerveIsoSquare.hom.app (op ⦋n⦌) σ ⋙ squarePosetDown).obj k)
    refine Eq.trans ?_
      (congrArg squarePosetDown.obj (joinCospanNerveIsoSquare_hom_app_obj σ k)).symm
    cases σ.obj k <;> rfl
  rw [hcone_eq]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.map twoPointsJoinPointIsoHorn22.hom))
    (horn22LeftConeIsoSquare.hom ≫ S_prod)).1 hS_lim

/-- If a Kan complex `F` is nonempty and its path-endpoint fibration
`arrowEndpoints F : Fun(Δ¹, F) ⟶ F × F` is `m`-connective, then `F ⟶ *` is `(m + 1)`-connective. -/
private theorem isNConnective_succ_toOnePoint_of_arrowEndpoints (F : SSet.{u}) [F.KanComplex]
    [(F ⊗ F).KanComplex] (m : ℕ) (hne : Nonempty (F _⦋0⦌))
    (hdiag : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (X := KanCat.of ((ihom (Δ[1] : SSet.{u})).obj F))
        (Y := KanCat.of (F ⊗ F)) (ObjectProperty.homMk (arrowEndpoints F)))) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (X := KanCat.of F) (Y := onePointSpace.{u})
        (ObjectProperty.homMk (toOnePoint F))) := by
  let tF : Edge (spaces.ofKan (KanCat.of F)) (spaces.ofKan onePointSpace.{u}) :=
    spacesEdgeOfHom (X := KanCat.of F) (Y := onePointSpace.{u})
      (ObjectProperty.homMk (toOnePoint F))
  let D := diagFunctor F
  let hD := diagFunctor_kanComplex F
  let κ_amb := diagChart.{u} ≫ strictKanDiagramNerve D hD
  let κ_strict := diagKappaStrict F
  let q_strict := diagQStrict F
  have hκ_morph : IsConstantConeMorphism (overcategoryVertex tF) q_strict κ_strict :=
    diagKappaStrict_isConstantConeMorphism F
  have hlim_q : IsLimitDiagram q_strict := diagQStrict_isLimitDiagram F
  -- Identify `hκ_morph.apexEdge.map π` with `spacesEdgeOfHom (lift (𝟙 F) (𝟙 F))`.
  have hapex : (hκ_morph.apexEdge.map (simplicialOvercategoryProjection _)).edge =
      (spacesEdgeOfHom (X := KanCat.of F) (Y := KanCat.of (F ⊗ F))
        (ObjectProperty.homMk (lift (𝟙 F) (𝟙 F)))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hκ_morph.yonedaEquiv_symm_apexEdge_edge,
      Category.assoc]
    have hproj : κ_strict ≫ simplicialOvercategoryProjection _ =
        simplicialJoinInl (simplicialJoin (Δ[1] : SSet.{u + 1}) twoPoints) Δ[0] ≫
          (joinAssoc Δ[1] twoPoints Δ[0]).hom ≫ κ_amb := by
      dsimp only [κ_strict, diagKappaStrict]
      exact (simplicialOvercategoryProjection_homEquiv _ _).trans (by
        rw [Equiv.apply_symm_apply])
    rw [hproj, ← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinInl _ _),
      inl_joinAssoc, simplicialJoinInl_naturality, Category.id_comp]
    dsimp only [κ_amb, diagChart]
    have hnj_inl_d : simplicialJoinInl (nerve (ULift.{u + 1} (Fin 2))) (nerve CospanPoset.{u + 1}) ≫
        (nerveJoinIso (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}).inv =
        nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 2)) CospanPoset.{u + 1}) :=
      nerveJoinIso_inl _ _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc stdOneIsoNerveULiftFin2.hom, hnj_inl_d, Category.assoc]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ = _
    congr 1
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (ObjectProperty.hom_ext _ rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  -- Compare `lift (𝟙 F) (𝟙 F)` with `arrowEndpoints F` via `constantPath F`.
  have hdiag_lift : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
      (hκ_morph.apexEdge.map (simplicialOvercategoryProjection _)) := by
    rw [isNConnective_iff_of_edge_eq hapex]
    let cF : KanCat.of F ⟶ KanCat.of ((ihom (Δ[1] : SSet.{u})).obj F) :=
      ObjectProperty.homMk (SimplicialMappingPath.constantPath F)
    let ev₀ : KanCat.of ((ihom (Δ[1] : SSet.{u})).obj F) ⟶ KanCat.of F :=
      ObjectProperty.homMk (arrowEndpoint F 0)
    let epF : KanCat.of ((ihom (Δ[1] : SSet.{u})).obj F) ⟶ KanCat.of (F ⊗ F) :=
      ObjectProperty.homMk (arrowEndpoints F)
    have hcomp : cF ≫ epF = ObjectProperty.homMk (lift (𝟙 F) (𝟙 F)) := by
      apply ObjectProperty.hom_ext
      apply CartesianMonoidalCategory.hom_ext
      · change (SimplicialMappingPath.constantPath F ≫ arrowEndpoints F) ≫ fst F F =
          lift (𝟙 F) (𝟙 F) ≫ fst F F
        rw [Category.assoc, arrowEndpoints, lift_fst, lift_fst]
        exact SimplicialMappingPath.constantPath_endpoint F 0
      · change (SimplicialMappingPath.constantPath F ≫ arrowEndpoints F) ≫ snd F F =
          lift (𝟙 F) (𝟙 F) ≫ snd F F
        rw [Category.assoc, arrowEndpoints, lift_snd, lift_snd]
        exact SimplicialMappingPath.constantPath_endpoint F 1
    have hev₀_iso : IsIso (homMk (spacesEdgeOfHom ev₀)) :=
      isIso_homMk_spacesEdgeOfHom ev₀
        (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_monomorphisms_sourceEndpoint F))
    have hcF_iso : IsIso (homMk (spacesEdgeOfHom cF)) := by
      have h1 : homMk (spacesEdgeOfHom cF) ≫ homMk (spacesEdgeOfHom ev₀) = 𝟙 _ := by
        rw [← homMk_spacesEdgeOfHom_comp]
        have : cF ≫ ev₀ = 𝟙 (KanCat.of F) :=
          ObjectProperty.hom_ext _ (SimplicialMappingPath.constantPath_endpoint F 0)
        rw [this, homMk_spacesEdgeOfHom_id]
      have : IsIso (homMk (spacesEdgeOfHom cF) ≫ homMk (spacesEdgeOfHom ev₀)) := h1 ▸ inferInstance
      exact IsIso.of_isIso_comp_right (homMk (spacesEdgeOfHom cF)) (homMk (spacesEdgeOfHom ev₀))
    have hare : AreHomotopic
        (SSet.yonedaEquiv.symm (spacesEdgeOfHom (X := KanCat.of F) (Y := KanCat.of (F ⊗ F))
          (ObjectProperty.homMk (lift (𝟙 F) (𝟙 F)))).edge)
        (SSet.yonedaEquiv.symm (spacesEdgeOfHom epF).edge) :=
      areHomotopic_of_commSq (asIso (homMk (spacesEdgeOfHom cF))) (Iso.refl _) (by
        simp [← homMk_spacesEdgeOfHom_comp, hcomp])
    exact (isNConnective_iff_of_areHomotopic hare _).2 hdiag
  -- Conclude `IsNConnective (m + 1) tF` from `isNConnective_succ_iff`.
  refine (isInfinityTopos_spaces.connectivityAmbient.isNConnective_succ_iff hκ_morph hlim_q m).2 ⟨?_, hdiag_lift⟩
  rw [isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀]
  obtain ⟨x₀⟩ := hne
  intro c
  obtain ⟨⟨⟩, rfl⟩ := π₀.mk_surjective c
  exact ⟨π₀.mk x₀, rfl⟩

/-- A Kan complex whose terminal map has the right lifting property against monomorphisms is final
in `spaces`. -/
private theorem isFinal_of_rlp {Z : KanCat.{u}}
    (hZ : (monomorphisms SSet.{u}).rlp (terminal.from Z.obj)) :
    IsFinal spaces.{u} (spaces.ofKan Z) := by
  have : Z.obj.KanComplex := Z.property
  have hto1 : HasSimplicialHomotopyInverse (toOnePoint Z.obj) := by
    have hterm : IsTerminal onePointSpace.{u}.obj :=
      IsTerminal.ofUniqueHom (fun X ↦ toOnePoint X) (fun _ _ ↦ toOnePoint_ext _ _)
    let e : onePointSpace.{u}.obj ≅ ⊤_ SSet.{u} := hterm.uniqueUpToIso terminalIsTerminal
    have h : toOnePoint Z.obj = terminal.from Z.obj ≫ e.inv := toOnePoint_ext _ _
    rw [h]
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{u}).rlp.comp_mem _ _ hZ
        (MorphismProperty.rlp_of_isIso (monomorphisms SSet.{u}) e.inv))
  have hiso : IsIso (homMk (spacesEdgeOfHom (ObjectProperty.homMk (toOnePoint Z.obj) :
      Z ⟶ onePointSpace.{u}))) := isIso_homMk_spacesEdgeOfHom _ hto1
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
      (asIso (homMk (spacesEdgeOfHom (ObjectProperty.homMk (toOnePoint Z.obj) :
        Z ⟶ onePointSpace.{u}))))).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_onePointSpace))

/-- Two morphisms in `Ho(spaces)` from a final space `Z` to `W` agree if they send some point of
`Z` to the same path component of `W`. -/
private theorem homMk_eq_of_isFinal_π₀ {Z W : spaces.{u} _⦋0⦌} (hZ : IsFinal spaces.{u} Z)
    (m₁ m₂ : HomotopyCategory.mk Z ⟶ HomotopyCategory.mk W)
    (hπ : ∃ z : (spaces.vertexEquiv Z).obj _⦋0⦌,
      spacesπ₀.map m₁ (π₀.mk z) = spacesπ₀.map m₂ (π₀.mk z)) : m₁ = m₂ := by
  obtain ⟨z, hz⟩ := hπ
  obtain ⟨ZKan, rfl⟩ := spaces.vertexEquiv.symm.surjective Z
  obtain ⟨WKan, rfl⟩ := spaces.vertexEquiv.symm.surjective W
  obtain ⟨e₁, he₁⟩ : ∃ e : Edge (spaces.ofKan ZKan) (spaces.ofKan WKan), homMk e = m₁ :=
    exists_edge_of_homotopyCategory_hom m₁
  obtain ⟨e₂, he₂⟩ : ∃ e : Edge (spaces.ofKan ZKan) (spaces.ofKan WKan), homMk e = m₂ :=
    exists_edge_of_homotopyCategory_hom m₂
  subst he₁; subst he₂
  let pz : Edge (spaces.ofKan onePointSpace.{u}) (spaces.ofKan ZKan) :=
    spacesEdgeOfHom (pointHom z)
  have hpz_iso : IsIso (homMk pz) := isIso_homMk_of_isFinal isFinal_onePointSpace hZ pz
  apply (cancel_epi (homMk pz)).1
  obtain ⟨k₁, hk₁⟩ : ∃ k : Edge (spaces.ofKan onePointSpace.{u}) (spaces.ofKan WKan),
      homMk k = homMk pz ≫ homMk e₁ :=
    exists_edge_of_homotopyCategory_hom (homMk pz ≫ homMk e₁)
  obtain ⟨k₂, hk₂⟩ : ∃ k : Edge (spaces.ofKan onePointSpace.{u}) (spaces.ofKan WKan),
      homMk k = homMk pz ≫ homMk e₂ :=
    exists_edge_of_homotopyCategory_hom (homMk pz ≫ homMk e₂)
  rw [← hk₁, ← hk₂, ← spacesEdgeOfHom_spacesHom k₁, ← spacesEdgeOfHom_spacesHom k₂,
    eq_pointHom (spacesHom k₁), eq_pointHom (spacesHom k₂)]
  apply homMk_spacesEdgeOfHom_pointHom_eq
  have hpz_pt : spacesπ₀.map (homMk pz) (π₀.mk (PUnit.unit : onePointSpace.{u}.obj _⦋0⦌)) =
      π₀.mk z := by
    refine (spacesπ₀_map_homMk pz (π₀.mk (PUnit.unit : onePointSpace.{u}.obj _⦋0⦌))).trans ?_
    rw [spacesHom_spacesEdgeOfHom]
    change mapπ₀ (SSet.const (X := onePointSpace.{u}.obj) z) (π₀.mk PUnit.unit) = _
    rw [mapπ₀_mk]
    change π₀.mk (ZKan.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z) = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have h1 : π₀.mk ((spacesHom k₁).hom.app (op ⦋0⦌) PUnit.unit) =
      spacesπ₀.map (homMk e₁) (π₀.mk z) := by
    have hmk : mapπ₀ (spacesHom k₁).hom (π₀.mk (PUnit.unit : onePointSpace.{u}.obj _⦋0⦌)) =
        π₀.mk ((spacesHom k₁).hom.app (op ⦋0⦌) PUnit.unit) := mapπ₀_mk _ _
    rw [← hmk, ← spacesπ₀_map_homMk, hk₁, Functor.map_comp]
    exact congrArg (spacesπ₀.map (homMk e₁)) hpz_pt
  have h2 : π₀.mk ((spacesHom k₂).hom.app (op ⦋0⦌) PUnit.unit) =
      spacesπ₀.map (homMk e₂) (π₀.mk z) := by
    have hmk : mapπ₀ (spacesHom k₂).hom (π₀.mk (PUnit.unit : onePointSpace.{u}.obj _⦋0⦌)) =
        π₀.mk ((spacesHom k₂).hom.app (op ⦋0⦌) PUnit.unit) := mapπ₀_mk _ _
    rw [← hmk, ← spacesπ₀_map_homMk, hk₂, Functor.map_comp]
    exact congrArg (spacesπ₀.map (homMk e₂)) hpz_pt
  exact h1.trans (hz.trans h2.symm)

/-- Commutativity of the front left face `fst₀ ≫ pFS = cmMap ≫ fst₁` in the strict Kan cube
for `cylinderMappingFiberMap`. -/
private theorem fixedSourceTargetFiberIso_inv_comp_inclusion {X : SSet.{u}} (x y : X _⦋0⦌) :
    let xy : (X ⊗ X) _⦋0⦌ := (x, y)
    (fixedSourceTargetFiberIso x y).inv ≫ pullback.fst (fixedSourceArrowsTarget x) (SSet.const y) ≫
        fixedSourceArrowsInclusion x =
      pullback.fst (arrowEndpoints X) (SSet.const xy) := by
  intro xy
  apply (Iso.inv_comp_eq (fixedSourceTargetFiberIso x y)).2
  apply uncurry_injective
  have hc := LeanFormalizations.Quasicategories.fixedSourceTargetFiberIso_computation x y (𝟙 _)
  rw [Category.id_comp] at hc
  rw [← LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry, hc,
    Category.id_comp, LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_uncurry]

private theorem hvtx_arrow_eq (C : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u})
    (i j : Fin 2) :
    arrowVertexEquiv spaces.{u}
      ((curry ((β_ (Δ[1] : SSet.{u + 1}) ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).hom ≫ C)).app (op ⦋0⦌)
        (squareTensorVertex i j)) =
      lift (SSet.const (squareTensorVertex i j)) (𝟙 Δ[1]) ≫ C := by
  let A_sp := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}
  change uncurry' ((SSet.unitHomEquiv A_sp).symm ((curry ((β_ _ _).hom ≫ C)).app (op ⦋0⦌)
    (squareTensorVertex i j))) = _
  have h1 : (SSet.unitHomEquiv A_sp).symm ((curry ((β_ _ _).hom ≫ C)).app (op ⦋0⦌)
      (squareTensorVertex i j)) = SSet.const (squareTensorVertex i j) ≫
        curry ((β_ _ _).hom ≫ C) := by
    apply (SSet.unitHomEquiv A_sp).injective
    rw [Equiv.apply_symm_apply]
    change _ = (curry ((β_ _ _).hom ≫ C)).app (op ⦋0⦌)
      ((Δ[1] ⊗ Δ[1]).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (squareTensorVertex i j))
    simp only [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, types_id_apply]
  rw [h1, uncurry', uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Shared commutativity step for the two sides `hac` and `hbc` of the comparison between the
strict mapping-fiber cube and an abstract pullback cube in `Fun(Δ¹, spaces)`. -/
private theorem comm_side_of_isFinal_π₀
    {A E : KanCat.{u}} (iKan : A ⟶ E) [IsIso (homMk (spacesEdgeOfHom iKan))]
    {a' : spaces.{u} _⦋0⦌} (rA : Edge (spaces.ofKan A) a')
    {spV skV sp11 sk11 : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) _⦋0⦌}
    (spSide : Edge spV sp11) (skSide : Edge skV sk11)
    (vMap : Edge spV skV) (cc : Edge sp11 sk11)
    (hfinV : IsFinal ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) spV)
    {srcK : KanCat.{u}} {tK : spaces.{u} _⦋0⦌}
    (hspV0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) spV = spaces.ofKan srcK)
    (hskV0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) skV = tK)
    (hsp11_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) sp11 = spaces.ofKan E)
    (hsk11_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) sk11 = a')
    (hfin0 : IsFinal spaces.{u} ((arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) spV))
    (g : srcK ⟶ E) (u : Edge tK a')
    (hspSide0 : (spSide.map (arrowEndpoint spaces.{u} 0)).edge = (spacesEdgeOfHom g).edge)
    (hskSide0 : (skSide.map (arrowEndpoint spaces.{u} 0)).edge = u.edge)
    (hcc0 : homMk (cc.map (arrowEndpoint spaces.{u} 0)) =
      eqToHom (congrArg HomotopyCategory.mk hsp11_0) ≫
        inv (homMk (spacesEdgeOfHom iKan)) ≫ homMk rA ≫
        eqToHom (congrArg HomotopyCategory.mk hsk11_0.symm))
    (c₀ : srcK.obj _⦋0⦌) (x₀ : A.obj _⦋0⦌)
    (hg_c₀ : mapπ₀ g.hom (π₀.mk c₀) = mapπ₀ iKan.hom (π₀.mk x₀))
    (hu_π₀ : ∀ p : (spaces.vertexEquiv tK).obj _⦋0⦌,
      π₀.mk ((spacesHom u).hom.app (op ⦋0⦌) p) = π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x₀)) :
    homMk spSide ≫ homMk cc = homMk vMap ≫ homMk skSide := by
  let A_sp := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}
  have : A_sp.Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨lhs, hlhs⟩ : ∃ e : Edge spV sk11, homMk e = homMk spSide ≫ homMk cc :=
    exists_edge_of_homotopyCategory_hom (homMk spSide ≫ homMk cc)
  obtain ⟨rhs, hrhs⟩ : ∃ e : Edge spV sk11, homMk e = homMk vMap ≫ homMk skSide :=
    exists_edge_of_homotopyCategory_hom (homMk vMap ≫ homMk skSide)
  rw [← hlhs, ← hrhs]
  refine arrowHom_eq_of_source_eq hfinV ?_
  rw [← SSet.mapHomotopyCategory_map_homMk, ← SSet.mapHomotopyCategory_map_homMk, hlhs, hrhs,
    Functor.map_comp, Functor.map_comp]
  apply homMk_eq_of_isFinal_π₀ hfin0
  let c₀' : (spaces.vertexEquiv ((arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) spV)).obj _⦋0⦌ :=
    hspV0 ▸ c₀
  refine ⟨c₀', ?_⟩
  have hof_eq : ∀ {p₁ p₂ q₁ q₂ : spaces.{u} _⦋0⦌} (hp : p₁ = p₂) (hq : q₁ = q₂) (k : Edge p₂ q₂),
      homMk (k.ofEq hp.symm hq.symm) =
        eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk k ≫
          eqToHom (congrArg HomotopyCategory.mk hq.symm) := by
    rintro _ _ _ _ rfl rfl k; simp [Edge.ofEq]; rfl
  have hsp0 : (mapHomotopyCategory (arrowEndpoint spaces.{u} 0)).map (homMk spSide) =
      eqToHom (congrArg HomotopyCategory.mk hspV0) ≫ homMk (spacesEdgeOfHom g) ≫
        eqToHom (congrArg HomotopyCategory.mk hsp11_0.symm) := by
    rw [SSet.mapHomotopyCategory_map_homMk,
      show spSide.map (arrowEndpoint spaces.{u} 0) =
        (spacesEdgeOfHom g).ofEq hspV0.symm hsp11_0.symm from Edge.ext hspSide0]
    exact hof_eq hspV0 hsp11_0 (spacesEdgeOfHom g)
  have hsk0 : (mapHomotopyCategory (arrowEndpoint spaces.{u} 0)).map (homMk skSide) =
      eqToHom (congrArg HomotopyCategory.mk hskV0) ≫ homMk u ≫
        eqToHom (congrArg HomotopyCategory.mk hsk11_0.symm) := by
    rw [SSet.mapHomotopyCategory_map_homMk,
      show skSide.map (arrowEndpoint spaces.{u} 0) = u.ofEq hskV0.symm hsk11_0.symm from
        Edge.ext hskSide0]
    exact hof_eq hskV0 hsk11_0 u
  rw [hsp0, hsk0, SSet.mapHomotopyCategory_map_homMk, hcc0]
  have h_inv_i : spacesπ₀.map (inv (homMk (spacesEdgeOfHom iKan))) (mapπ₀ g.hom (π₀.mk c₀)) =
      π₀.mk x₀ := by
    have h1 : spacesπ₀.map (homMk (spacesEdgeOfHom iKan)) (π₀.mk x₀) = mapπ₀ g.hom (π₀.mk c₀) :=
      (spacesπ₀_map_homMk (spacesEdgeOfHom iKan) (π₀.mk x₀)).trans
        (by rw [spacesHom_spacesEdgeOfHom]; exact hg_c₀.symm)
    have h2 : spacesπ₀.map (inv (homMk (spacesEdgeOfHom iKan)))
        (spacesπ₀.map (homMk (spacesEdgeOfHom iKan)) (π₀.mk x₀)) = π₀.mk x₀ :=
      (CategoryTheory.Functor.map_comp_apply spacesπ₀ (homMk (spacesEdgeOfHom iKan))
        (inv (homMk (spacesEdgeOfHom iKan))) (π₀.mk x₀)).symm.trans
        (by rw [IsIso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl)
    rwa [h1] at h2
  have heq_t : ∀ {a b : spaces.{u} _⦋0⦌} (h : a = b) (v : (spaces.vertexEquiv b).obj _⦋0⦌),
      spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk h)) (π₀.mk (h ▸ v)) = π₀.mk v := by
    rintro _ _ rfl _; rfl
  let eL1 := eqToHom (congrArg HomotopyCategory.mk hspV0)
  let eL2 := homMk (spacesEdgeOfHom g)
  let eL3 := eqToHom (congrArg HomotopyCategory.mk hsp11_0.symm)
  let eL4 := eqToHom (congrArg HomotopyCategory.mk hsp11_0)
  let eL5 := inv (homMk (spacesEdgeOfHom iKan))
  let eL6 := homMk rA
  let eL7 := eqToHom (congrArg HomotopyCategory.mk hsk11_0.symm)
  have hL_eq : (eL1 ≫ eL2 ≫ eL3) ≫ (eL4 ≫ eL5 ≫ eL6 ≫ eL7) =
      eL1 ≫ eL2 ≫ eL5 ≫ eL6 ≫ eL7 := by
    simp only [eL3, eL4, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hL_val : spacesπ₀.map ((eL1 ≫ eL2 ≫ eL3) ≫ (eL4 ≫ eL5 ≫ eL6 ≫ eL7)) (π₀.mk c₀') =
      spacesπ₀.map eL7 (π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x₀)) := by
    rw [hL_eq]
    refine (CategoryTheory.Functor.map_comp_apply spacesπ₀ eL1 (eL2 ≫ eL5 ≫ eL6 ≫ eL7) (π₀.mk c₀')).trans ?_
    refine (congrArg (spacesπ₀.map (eL2 ≫ eL5 ≫ eL6 ≫ eL7)) (heq_t hspV0 c₀)).trans ?_
    refine (CategoryTheory.Functor.map_comp_apply spacesπ₀ eL2 (eL5 ≫ eL6 ≫ eL7) (π₀.mk c₀)).trans ?_
    refine (congrArg (spacesπ₀.map (eL5 ≫ eL6 ≫ eL7))
      ((spacesπ₀_map_homMk (spacesEdgeOfHom g) (π₀.mk c₀)).trans
        (congrArg (fun f : srcK ⟶ E ↦ mapπ₀ f.hom (π₀.mk c₀))
          (spacesHom_spacesEdgeOfHom g)))).trans ?_
    refine (CategoryTheory.Functor.map_comp_apply spacesπ₀ eL5 (eL6 ≫ eL7) _).trans ?_
    refine (congrArg (spacesπ₀.map (eL6 ≫ eL7)) h_inv_i).trans ?_
    refine (CategoryTheory.Functor.map_comp_apply spacesπ₀ eL6 eL7 (π₀.mk x₀)).trans ?_
    exact congrArg (spacesπ₀.map eL7) ((spacesπ₀_map_homMk rA (π₀.mk x₀)).trans (mapπ₀_mk _ _))
  let fR1 := (mapHomotopyCategory (arrowEndpoint spaces.{u} 0)).map (homMk vMap)
  let fR2 := eqToHom (congrArg HomotopyCategory.mk hskV0)
  let fR3 := homMk u
  obtain ⟨p, hp⟩ := π₀.mk_surjective (spacesπ₀.map fR2 (spacesπ₀.map fR1 (π₀.mk c₀')))
  have hR_val : spacesπ₀.map (fR1 ≫ fR2 ≫ fR3 ≫ eL7) (π₀.mk c₀') =
      spacesπ₀.map eL7 (π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x₀)) :=
    (CategoryTheory.Functor.map_comp_apply spacesπ₀ fR1 (fR2 ≫ fR3 ≫ eL7) (π₀.mk c₀')).trans
      ((CategoryTheory.Functor.map_comp_apply spacesπ₀ fR2 (fR3 ≫ eL7) _).trans
        ((CategoryTheory.Functor.map_comp_apply spacesπ₀ fR3 eL7 _).trans
          (congrArg (spacesπ₀.map eL7)
            ((congrArg (spacesπ₀.map fR3) hp.symm).trans
              ((spacesπ₀_map_homMk u (π₀.mk p)).trans ((mapπ₀_mk _ _).trans (hu_π₀ p)))))))
  exact hL_val.trans hR_val.symm

-- The default budget is just too small for this comparison of two cylinder mapping fibres.
set_option maxHeartbeats 400000 in
/-- Helper for `isNConnective_spaces_succ_of_forall_fiberProduct`: compare the strict
mapping-fiber map `cylinderMappingFiberMap R.p e e'` with the `(0, 0)`-edge of a pullback cube `K`
over an equivalent morphism `f'`. -/
private theorem isNConnective_cylinderMappingFiberMap_of_cube
    {A B : KanCat.{u}} (fKan : A ⟶ B) (m : ℕ)
    (R : KanFibrationReplacement fKan.hom)
    (e e' : R.obj _⦋0⦌)
    (hstep : ∀ (x x' : (spaces.vertexEquiv (spaces.ofKan A)).obj _⦋0⦌),
      ∃ (K : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u})
        (a' b' : spaces.{u} _⦋0⦌) (f' : Edge a' b')
        (rA : Edge (spaces.ofKan A) a') (rB : Edge (spaces.ofKan B) b')
        (_ : IsIso (homMk rA)) (_ : IsIso (homMk rB))
        (_ : homMk (spacesEdgeOfHom fKan) ≫ homMk rB = homMk rA ≫ homMk f')
        (g₀ t₁₀ t₀₁ g₁ t₁₁ t₀₁' : spaces.{u} _⦋0⦌)
        (u₁ : Edge t₁₀ a') (u₂ : Edge t₀₁ a')
        (v₁ : Edge t₁₁ b') (v₂ : Edge t₀₁' b')
        (p₁ : Edge g₀ t₁₀) (p₂ : Edge g₀ t₀₁)
        (q₁ : Edge g₁ t₁₁) (q₂ : Edge g₁ t₀₁')
        (f₀ : Edge g₀ g₁),
        IsPullbackSquare (SSet.ι₀ ≫ K) ∧
        IsPullbackSquare (SSet.ι₁ ≫ K) ∧
        IsSquareWithSides (SSet.ι₀ ≫ K) p₁ p₂ u₁ u₂ ∧
        IsSquareWithSides (SSet.ι₁ ≫ K) q₁ q₂ v₁ v₂ ∧
        IsFinal spaces.{u} t₁₀ ∧ IsFinal spaces.{u} t₀₁ ∧
        IsFinal spaces.{u} t₁₁ ∧ IsFinal spaces.{u} t₀₁' ∧
        lift (SSet.const (squareTensorVertex 1 1)) (𝟙 Δ[1]) ≫ K = SSet.yonedaEquiv.symm f'.edge ∧
        lift (SSet.const (squareTensorVertex 0 0)) (𝟙 Δ[1]) ≫ K = SSet.yonedaEquiv.symm f₀.edge ∧
        (∀ p : (spaces.vertexEquiv t₁₀).obj _⦋0⦌,
          π₀.mk ((spacesHom u₁).hom.app (op ⦋0⦌) p) = π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x)) ∧
        (∀ p : (spaces.vertexEquiv t₀₁).obj _⦋0⦌,
          π₀.mk ((spacesHom u₂).hom.app (op ⦋0⦌) p) = π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x')) ∧
        IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f₀) :
    haveI : A.obj.KanComplex := A.property
    haveI : B.obj.KanComplex := B.property
    haveI : Fibration R.p := R.fibration
    haveI : R.obj.KanComplex := isFibrant_of_fibration R.p
    haveI : (cylinderMappingFiber e e').KanComplex := cylinderMappingFiber_kanComplex e e'
    haveI : (cylinderMappingFiber (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')).KanComplex :=
      cylinderMappingFiber_kanComplex (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (X := KanCat.of (cylinderMappingFiber e e'))
        (Y := KanCat.of (cylinderMappingFiber (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')))
        (ObjectProperty.homMk (cylinderMappingFiberMap R.p e e'))) := by
  have : A.obj.KanComplex := A.property
  have : B.obj.KanComplex := B.property
  have : Fibration R.p := R.fibration
  have : R.obj.KanComplex := isFibrant_of_fibration R.p
  have : (cylinderMappingFiber e e').KanComplex := cylinderMappingFiber_kanComplex e e'
  have : (cylinderMappingFiber (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')).KanComplex :=
    cylinderMappingFiber_kanComplex (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')
  let E : KanCat.{u} := KanCat.of R.obj
  let iKan : A ⟶ E := ObjectProperty.homMk R.i
  let pKan : E ⟶ B := ObjectProperty.homMk R.p
  have hi_iso : IsIso (homMk (spacesEdgeOfHom iKan)) :=
    isIso_homMk_spacesEdgeOfHom iKan R.hasSimplicialHomotopyInverse
  have hip : iKan ≫ pKan = fKan := ObjectProperty.hom_ext _ R.fac
  let cmE : KanCat.{u} := KanCat.of (cylinderMappingFiber e e')
  let cmB : KanCat.{u} := KanCat.of (cylinderMappingFiber (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e'))
  let cmMap : cmE ⟶ cmB := ObjectProperty.homMk (cylinderMappingFiberMap R.p e e')
  -- Step 5: Pick points `x₁, x₂` in `A` hitting `π₀.mk e, π₀.mk e'` under `R.i`, invoke `hstep`,
  -- and compare `strictKanCube` with `K` via `IsPullbackSquare.iso_apex_of_equiv_cospan` in `Fun(Δ¹, spaces)`.
  have hsurj_i : Function.Surjective (mapπ₀ R.i) := by
    have h := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ (spacesEdgeOfHom iKan)).1
      (isEffectiveEpimorphism_of_isIso (spacesEdgeOfHom iKan) hi_iso)
    rw [spacesHom_spacesEdgeOfHom] at h
    exact h
  obtain ⟨c₁, hc₁⟩ := hsurj_i (π₀.mk e)
  obtain ⟨c₂, hc₂⟩ := hsurj_i (π₀.mk e')
  obtain ⟨x₁, rfl⟩ := π₀.mk_surjective c₁
  obtain ⟨x₂, rfl⟩ := π₀.mk_surjective c₂
  obtain ⟨K, a', b', f', rA, rB, hrA, hrB, hsq, g₀, t₁₀, t₀₁, g₁, t₁₁, t₀₁',
    u₁, u₂, v₁, v₂, p₁, p₂, q₁, q₂, f₀, hK0_pb, hK1_pb, hK0_sides, hK1_sides,
    ht₁₀, ht₀₁, ht₁₁, ht₀₁', hK11, hK00, hu₁_π₀, hu₂_π₀, hf₀_m⟩ := hstep x₁ x₂
  -- Build the strict Kan cube for `cmMap : cylinderMappingFiber e e' ⟶ cylinderMappingFiber (p e) (p e')`.
  have : Fibration (arrowEndpoints R.obj) := fibration_arrowEndpoints R.obj
  have : Fibration (arrowEndpoints B.obj) := fibration_arrowEndpoints B.obj
  have : Fibration (fixedSourceArrowsTarget e) :=
    fibration_of_isPullback (isPullback_fixedSourceArrowsTarget e).flip
  have : Fibration (fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e)) :=
    fibration_of_isPullback (isPullback_fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e)).flip
  have : (fixedSourceArrows e).KanComplex := isFibrant_of_fibration (fixedSourceArrowsTarget e)
  have : (fixedSourceArrows (R.p.app (op ⦋0⦌) e)).KanComplex :=
    isFibrant_of_fibration (fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e))
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let fsE : KanCat.{u} := KanCat.of (fixedSourceArrows e)
  let fsB : KanCat.{u} := KanCat.of (fixedSourceArrows (R.p.app (op ⦋0⦌) e))
  let pt0 : KanCat.{u} := KanCat.of (Δ[0] : SSet.{u})
  let fst₀ : cmE ⟶ fsE := ObjectProperty.homMk
    ((fixedSourceTargetFiberIso e e').inv ≫ pullback.fst (fixedSourceArrowsTarget e)
      (SSet.const e' : (Δ[0] : SSet.{u}) ⟶ R.obj))
  let snd₀ : cmE ⟶ pt0 := ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)
  let f₀_s : fsE ⟶ E := ObjectProperty.homMk (fixedSourceArrowsTarget e)
  let g₀_s : pt0 ⟶ E := ObjectProperty.homMk (SSet.const e')
  have hw₀ : fst₀.hom ≫ f₀_s.hom = snd₀.hom ≫ g₀_s.hom := by
    change ((fixedSourceTargetFiberIso e e').inv ≫ pullback.fst _ _) ≫ fixedSourceArrowsTarget e =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const e'
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  let fst₁ : cmB ⟶ fsB := ObjectProperty.homMk
    ((fixedSourceTargetFiberIso (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')).inv ≫
      pullback.fst (fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e))
        (SSet.const (R.p.app (op ⦋0⦌) e') : (Δ[0] : SSet.{u}) ⟶ B.obj))
  let snd₁ : cmB ⟶ pt0 := ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)
  let f₁_s : fsB ⟶ B := ObjectProperty.homMk (fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e))
  let g₁_s : pt0 ⟶ B := ObjectProperty.homMk (SSet.const (R.p.app (op ⦋0⦌) e'))
  have hw₁ : fst₁.hom ≫ f₁_s.hom = snd₁.hom ≫ g₁_s.hom := by
    change ((fixedSourceTargetFiberIso (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')).inv ≫
      pullback.fst (fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e))
        (SSet.const (R.p.app (op ⦋0⦌) e'))) ≫
      fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e) =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (R.p.app (op ⦋0⦌) e')
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]
  let pFS : fsE ⟶ fsB := ObjectProperty.homMk
    (pullback.lift (fixedSourceArrowsInclusion e ≫ (ihom (Δ[1] : SSet.{u})).map R.p)
      (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
          ← Category.assoc]
        change (pullback.fst (arrowEndpoint R.obj 0) (SSet.const e) ≫ arrowEndpoint R.obj 0) ≫ R.p = _
        rw [pullback.condition, Category.assoc, SSet.const_comp, SSet.comp_const, SSet.comp_const]
        rfl))
  have hPf : fst₀ ≫ pFS = cmMap ≫ fst₁ := by
    apply ObjectProperty.hom_ext
    dsimp only [fst₀, pFS, cmMap, fst₁]
    apply pullback.hom_ext
    · change ((fixedSourceTargetFiberIso e e').inv ≫ pullback.fst _ _) ≫
          pullback.lift _ _ _ ≫ pullback.fst _ _ =
        cylinderMappingFiberMap R.p e e' ≫ (fixedSourceTargetFiberIso _ _).inv ≫
          pullback.fst _ _ ≫ fixedSourceArrowsInclusion _
      rw [pullback.lift_fst]
      let pe : B.obj _⦋0⦌ := R.p.app (op ⦋0⦌) e
      let pe' : B.obj _⦋0⦌ := R.p.app (op ⦋0⦌) e'
      have h1 := fixedSourceTargetFiberIso_inv_comp_inclusion e e'
      have h2 := fixedSourceTargetFiberIso_inv_comp_inclusion pe pe'
      change ((fixedSourceTargetFiberIso e e').inv ≫ pullback.fst (fixedSourceArrowsTarget e)
          (SSet.const e')) ≫ fixedSourceArrowsInclusion e ≫ (ihom (Δ[1] : SSet.{u})).map R.p =
        cylinderMappingFiberMap R.p e e' ≫ (fixedSourceTargetFiberIso pe pe').inv ≫
          pullback.fst (fixedSourceArrowsTarget pe) (SSet.const pe') ≫ fixedSourceArrowsInclusion pe
      rw [← Category.assoc _ (fixedSourceArrowsInclusion e) ((ihom (Δ[1] : SSet.{u})).map R.p),
        Category.assoc (fixedSourceTargetFiberIso e e').inv, h1, h2]
      apply uncurry_injective
      have hmap := cylinderMappingFiberHomEquiv_map R.p e e' (𝟙 (cylinderMappingFiber e e'))
      rw [Category.id_comp] at hmap
      have h_id : uncurry (pullback.fst (arrowEndpoints R.obj)
            (SSet.const ((e, e') : (R.obj ⊗ R.obj) _⦋0⦌))) =
          (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv e e'
            (𝟙 (cylinderMappingFiber e e'))).val :=
        (congrArg uncurry (Category.id_comp _).symm).trans
          (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry e e'
            (𝟙 (cylinderMappingFiber e e'))).symm
      have h_rhs : uncurry (cylinderMappingFiberMap R.p e e' ≫
          pullback.fst (arrowEndpoints B.obj)
            (SSet.const ((pe, pe') : (B.obj ⊗ B.obj) _⦋0⦌))) =
          (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv pe pe'
            (cylinderMappingFiberMap R.p e e')).val :=
        (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry pe pe'
          (cylinderMappingFiberMap R.p e e')).symm
      exact (uncurry_natural_right (pullback.fst (arrowEndpoints R.obj)
          (SSet.const ((e, e') : (R.obj ⊗ R.obj) _⦋0⦌))) R.p).trans
        ((congrArg (· ≫ R.p) h_id).trans (hmap.symm.trans h_rhs.symm))
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPs : snd₀ ≫ 𝟙 pt0 = cmMap ≫ snd₁ :=
    ObjectProperty.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hAf : f₀_s ≫ pKan = pFS ≫ f₁_s := by
    apply ObjectProperty.hom_ext
    change fixedSourceArrowsInclusion e ≫ arrowEndpoint R.obj 1 ≫ R.p =
      pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ arrowEndpoint B.obj 1
    rw [pullback.lift_fst_assoc, Category.assoc,
      LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
  have hBg : g₀_s ≫ pKan = 𝟙 pt0 ≫ g₁_s := by
    apply ObjectProperty.hom_ext
    simp [g₀_s, g₁_s, pKan, SSet.const_comp]
  let Kp := strictKanCube fst₀ snd₀ f₀_s g₀_s hw₀ fst₁ snd₁ f₁_s g₁_s hw₁
    cmMap pFS (𝟙 pt0) pKan hPf hPs hAf hBg
  have hKp0_pb : IsPullbackSquare (SSet.ι₀ ≫ Kp) := by
    rw [strictKanCube_ι₀]
    have : Fibration f₀_s.hom := fibration_of_isPullback (isPullback_fixedSourceArrowsTarget e).flip
    refine isPullbackSquare_strictKanSquareNerve fst₀.hom snd₀.hom f₀_s.hom g₀_s.hom ?_
    exact (IsPullback.of_hasPullback (fixedSourceArrowsTarget e) (SSet.const e')).of_iso
      (fixedSourceTargetFiberIso e e') (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by dsimp [fst₀]; rw [Iso.hom_inv_id_assoc, Category.comp_id])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by dsimp [f₀_s]; rw [Category.id_comp, Category.comp_id])
      (by dsimp [g₀_s]; rw [Category.comp_id])
  have hKp1_pb : IsPullbackSquare (SSet.ι₁ ≫ Kp) := by
    rw [strictKanCube_ι₁]
    have : Fibration f₁_s.hom :=
      fibration_of_isPullback (isPullback_fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e)).flip
    refine isPullbackSquare_strictKanSquareNerve fst₁.hom snd₁.hom f₁_s.hom g₁_s.hom ?_
    exact (IsPullback.of_hasPullback (fixedSourceArrowsTarget (R.p.app (op ⦋0⦌) e))
        (SSet.const (R.p.app (op ⦋0⦌) e'))).of_iso
      (fixedSourceTargetFiberIso (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e'))
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by dsimp [fst₁]; rw [Iso.hom_inv_id_assoc, Category.comp_id])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by dsimp [f₁_s]; rw [Category.id_comp, Category.comp_id])
      (by dsimp [g₁_s]; rw [Category.comp_id])
  -- Transpose both `Kp` and `K` to pullback squares in `Fun(Δ¹, spaces)`.
  let A_sp := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}
  let : A_sp.Quasicategory := functorSimplicialSet_quasicategory _ _
  let Sp : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A_sp :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).hom ≫ Kp)
  let SK : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A_sp :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1])).hom ≫ K)
  have hSp_pb : IsPullbackSquare Sp := isPullbackSquare_curry_cube Kp hKp0_pb hKp1_pb
  have hSK_pb : IsPullbackSquare SK := isPullbackSquare_curry_cube K hK0_pb hK1_pb
  -- Extract sides of `Sp` and `SK` using `Edge.mk'` on the 4 edges of `Δ¹ × Δ¹`.
  let sideOf {T : SSet.{u + 1}} (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ T) (s : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) :
      Edge (T.δ 1 (SSet.yonedaEquiv (s ≫ S))) (T.δ 0 (SSet.yonedaEquiv (s ≫ S))) :=
    Edge.mk' (SSet.yonedaEquiv (s ≫ S))
  have hsideOf_eq {T : SSet.{u + 1}} (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ T)
      (s : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) :
      SSet.yonedaEquiv.symm (sideOf S s).edge = s ≫ S :=
    Equiv.symm_apply_apply SSet.yonedaEquiv (s ≫ S)
  have hSp_ev (j : Fin 2) : Sp ≫ arrowEndpoint spaces.{u} j =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Kp := by
    rw [show arrowEndpoint spaces.{u} j = evalAtVertex (stdSimplex.obj₀Equiv.symm j) spaces.{u} from rfl,
      comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
  have hSK_ev (j : Fin 2) : SK ≫ arrowEndpoint spaces.{u} j =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ K := by
    rw [show arrowEndpoint spaces.{u} j = evalAtVertex (stdSimplex.obj₀Equiv.symm j) spaces.{u} from rfl,
      comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
  let sideL : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let sideT : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  let sideB : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
  let sideR : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] := lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  -- Build `IsSquareWithSides` for `Sp` and `SK` at their four corners.
  let vtx (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A_sp) (i j : Fin 2) : A_sp _⦋0⦌ :=
    S.app (op ⦋0⦌) (squareTensorVertex i j)
  have hvtx_arrow (C : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u}) (i j : Fin 2) :
      arrowVertexEquiv spaces.{u} (vtx (curry ((β_ _ _).hom ≫ C)) i j) =
        lift (SSet.const (squareTensorVertex i j)) (𝟙 Δ[1]) ≫ C :=
    hvtx_arrow_eq C i j
  -- Extract canonical edges for `Sp` and `SK`.
  have mkEdge (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ A_sp)
      (s : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]) {i₁ j₁ i₂ j₂ : Fin 2}
      (h1 : stdSimplex.δ (1 : Fin 2) ≫ s = SSet.const (squareTensorVertex i₁ j₁))
      (h0 : stdSimplex.δ (0 : Fin 2) ≫ s = SSet.const (squareTensorVertex i₂ j₂)) :
      ∃ e : Edge (vtx S i₁ j₁) (vtx S i₂ j₂), SSet.yonedaEquiv.symm e.edge = s ≫ S := by
    refine ⟨Edge.mk (SSet.yonedaEquiv (s ≫ S)) ?_ ?_, Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h1, SSet.const_comp, SSet.yonedaEquiv_const]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h0, SSet.const_comp, SSet.yonedaEquiv_const]
  have hsL1 : stdSimplex.δ (1 : Fin 2) ≫ sideL = SSet.const (squareTensorVertex 0 0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideL, stdSimplex.δ_one_eq_const, lift_fst, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 0 0) (fst _ _)).symm
    · simp only [sideL, stdSimplex.δ_one_eq_const, lift_snd, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 0 0) (snd _ _)).symm
  have hsL0 : stdSimplex.δ (0 : Fin 2) ≫ sideL = SSet.const (squareTensorVertex 1 0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideL, stdSimplex.δ_zero_eq_const, lift_fst, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 1 0) (fst _ _)).symm
    · simp only [sideL, stdSimplex.δ_zero_eq_const, lift_snd, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 1 0) (snd _ _)).symm
  have hsT1 : stdSimplex.δ (1 : Fin 2) ≫ sideT = SSet.const (squareTensorVertex 0 0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideT, stdSimplex.δ_one_eq_const, lift_fst, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 0 0) (fst _ _)).symm
    · simp only [sideT, stdSimplex.δ_one_eq_const, lift_snd, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 0 0) (snd _ _)).symm
  have hsT0 : stdSimplex.δ (0 : Fin 2) ≫ sideT = SSet.const (squareTensorVertex 0 1) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideT, stdSimplex.δ_zero_eq_const, lift_fst, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 0 1) (fst _ _)).symm
    · simp only [sideT, stdSimplex.δ_zero_eq_const, lift_snd, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 0 1) (snd _ _)).symm
  have hsB1 : stdSimplex.δ (1 : Fin 2) ≫ sideB = SSet.const (squareTensorVertex 1 0) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideB, stdSimplex.δ_one_eq_const, lift_fst, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 1 0) (fst _ _)).symm
    · simp only [sideB, stdSimplex.δ_one_eq_const, lift_snd, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 1 0) (snd _ _)).symm
  have hsB0 : stdSimplex.δ (0 : Fin 2) ≫ sideB = SSet.const (squareTensorVertex 1 1) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideB, stdSimplex.δ_zero_eq_const, lift_fst, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 1 1) (fst _ _)).symm
    · simp only [sideB, stdSimplex.δ_zero_eq_const, lift_snd, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 1 1) (snd _ _)).symm
  have hsR1 : stdSimplex.δ (1 : Fin 2) ≫ sideR = SSet.const (squareTensorVertex 0 1) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideR, stdSimplex.δ_one_eq_const, lift_fst, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 0 1) (fst _ _)).symm
    · simp only [sideR, stdSimplex.δ_one_eq_const, lift_snd, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 0 1) (snd _ _)).symm
  have hsR0 : stdSimplex.δ (0 : Fin 2) ≫ sideR = SSet.const (squareTensorVertex 1 1) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [sideR, stdSimplex.δ_zero_eq_const, lift_fst, Category.assoc, Category.comp_id]
      exact (SSet.const_comp (squareTensorVertex 1 1) (fst _ _)).symm
    · simp only [sideR, stdSimplex.δ_zero_eq_const, lift_snd, Category.assoc, SSet.comp_const]
      exact (SSet.const_comp (squareTensorVertex 1 1) (snd _ _)).symm
  obtain ⟨SpL, hSpL⟩ := mkEdge Sp sideL hsL1 hsL0
  obtain ⟨SpT, hSpT⟩ := mkEdge Sp sideT hsT1 hsT0
  obtain ⟨SpB, hSpB⟩ := mkEdge Sp sideB hsB1 hsB0
  obtain ⟨SpR, hSpR⟩ := mkEdge Sp sideR hsR1 hsR0
  obtain ⟨SKL, hSKL⟩ := mkEdge SK sideL hsL1 hsL0
  obtain ⟨SKT, hSKT⟩ := mkEdge SK sideT hsT1 hsT0
  obtain ⟨SKB, hSKB⟩ := mkEdge SK sideB hsB1 hsB0
  obtain ⟨SKR, hSKR⟩ := mkEdge SK sideR hsR1 hsR0
  have hSp_sides : IsSquareWithSides Sp SpL SpT SpB SpR := ⟨hSpL, hSpT, hSpB, hSpR⟩
  have hSK_sides : IsSquareWithSides SK SKL SKT SKB SKR := ⟨hSKL, hSKT, hSKB, hSKR⟩
  -- Check finality of `(1, 0)` and `(0, 1)` corners in `A_sp`.
  have isFinal_arrow {v : A_sp _⦋0⦌}
      (h0v : IsFinal spaces.{u} ((arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) v))
      (h1v : IsFinal spaces.{u} ((arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) v)) :
      IsFinal A_sp v := by
    rw [show v = SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}
        (arrowVertexEquiv spaces.{u} v) from (Equiv.apply_symm_apply _ _).symm]
    refine isFinal_functionSpace_of_forall (arrowVertexEquiv spaces.{u} v) fun x ↦ ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have hval (k : Fin 2) : (arrowVertexEquiv spaces.{u} v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
        (arrowEndpoint spaces.{u} k).app (op ⦋0⦌) v := by
      have := evalAtVertex_functionSpaceVertexEquiv (arrowVertexEquiv spaces.{u} v)
        (stdSimplex.obj₀Equiv.symm k)
      rw [show SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}
        (arrowVertexEquiv spaces.{u} v) = v from Equiv.apply_symm_apply _ _] at this
      exact this.symm
    rw [hval j]
    fin_cases j
    · exact h0v
    · exact h1v
  -- Endpoints of `vtx Sp` and `vtx SK`!
  have hvtx_ep (C : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u}) (i j k : Fin 2) :
      (arrowEndpoint spaces.{u} k).app (op ⦋0⦌) (vtx (curry ((β_ _ _).hom ≫ C)) i j) =
        (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ C).app (op ⦋0⦌)
          (squareTensorVertex i j) := by
    change (curry ((β_ _ _).hom ≫ C) ≫ arrowEndpoint spaces.{u} k).app (op ⦋0⦌) (squareTensorVertex i j) = _
    rw [show arrowEndpoint spaces.{u} k = evalAtVertex (stdSimplex.obj₀Equiv.symm k) spaces.{u} from rfl,
      comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
  have hfin_Sp10 : IsFinal A_sp (vtx Sp 1 0) := by
    refine isFinal_arrow ?_ ?_
    · rw [hvtx_ep Kp 1 0 0]; change IsFinal spaces.{u} ((SSet.ι₀ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 1 0))
      rw [strictKanCube_ι₀, strictKanSquareNerve_vertex₁₀]
      exact isFinal_of_rlp (rlp_monomorphisms_fixedSourceArrows_terminal e)
    · rw [hvtx_ep Kp 1 0 1]; change IsFinal spaces.{u} ((SSet.ι₁ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 1 0))
      rw [strictKanCube_ι₁, strictKanSquareNerve_vertex₁₀]
      exact isFinal_of_rlp (rlp_monomorphisms_fixedSourceArrows_terminal (R.p.app (op ⦋0⦌) e))
  have hfin_Sp01 : IsFinal A_sp (vtx Sp 0 1) := by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    have hpt : (monomorphisms SSet.{u}).rlp (terminal.from (Δ[0] : SSet.{u})) :=
      MorphismProperty.rlp_of_isIso (monomorphisms SSet.{u}) (terminal.from (Δ[0] : SSet.{u}))
    refine isFinal_arrow ?_ ?_
    · rw [hvtx_ep Kp 0 1 0]; change IsFinal spaces.{u} ((SSet.ι₀ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 0 1))
      rw [strictKanCube_ι₀, strictKanSquareNerve_vertex₀₁]
      exact isFinal_of_rlp hpt
    · rw [hvtx_ep Kp 0 1 1]; change IsFinal spaces.{u} ((SSet.ι₁ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 0 1))
      rw [strictKanCube_ι₁, strictKanSquareNerve_vertex₀₁]
      exact isFinal_of_rlp hpt
  have hSK10_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) (vtx SK 1 0) = t₁₀ := by
    rw [hvtx_ep K 1 0 0]
    have h := congrArg (fun k ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ k)) hK0_sides.bottom
    rw [← Category.assoc, hsB1, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, u₁.src_eq] at h
    exact h.symm
  have hSK10_1 : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) (vtx SK 1 0) = t₁₁ := by
    rw [hvtx_ep K 1 0 1]
    have h := congrArg (fun k ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ k)) hK1_sides.bottom
    rw [← Category.assoc, hsB1, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, v₁.src_eq] at h
    exact h.symm
  have hSK01_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) (vtx SK 0 1) = t₀₁ := by
    rw [hvtx_ep K 0 1 0]
    have h := congrArg (fun k ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ k)) hK0_sides.right
    rw [← Category.assoc, hsR1, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, u₂.src_eq] at h
    exact h.symm
  have hSK01_1 : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) (vtx SK 0 1) = t₀₁' := by
    rw [hvtx_ep K 0 1 1]
    have h := congrArg (fun k ↦ SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ k)) hK1_sides.right
    rw [← Category.assoc, hsR1, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, v₂.src_eq] at h
    exact h.symm
  have hfin_SK10 : IsFinal A_sp (vtx SK 1 0) :=
    isFinal_arrow (hSK10_0 ▸ ht₁₀) (hSK10_1 ▸ ht₁₁)
  have hfin_SK01 : IsFinal A_sp (vtx SK 0 1) :=
    isFinal_arrow (hSK01_0 ▸ ht₀₁) (hSK01_1 ▸ ht₀₁')
  -- Obtain unique equivalences `aa : vtx Sp 1 0 ≃ vtx SK 1 0` and `bb : vtx Sp 0 1 ≃ vtx SK 0 1`.
  obtain ⟨aa_e, haa₁, haa₀⟩ := hfin_SK10.exists_hom (vtx Sp 1 0)
  let aa : Edge (vtx Sp 1 0) (vtx SK 1 0) := Edge.mk aa_e haa₁ haa₀
  have haa : IsIso (homMk aa) := isIso_homMk_of_isFinal hfin_Sp10 hfin_SK10 aa
  obtain ⟨bb_e, hbb₁, hbb₀⟩ := hfin_SK01.exists_hom (vtx Sp 0 1)
  let bb : Edge (vtx Sp 0 1) (vtx SK 0 1) := Edge.mk bb_e hbb₁ hbb₀
  have hbb : IsIso (homMk bb) := isIso_homMk_of_isFinal hfin_Sp01 hfin_SK01 bb
  -- Build equivalence `cc : vtx Sp 1 1 ≃ vtx SK 1 1` from `inv iKan ≫ rA` and `rB`.
  have hSp11_edge : arrowVertexEquiv spaces.{u} (vtx Sp 1 1) =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom pKan).edge := by
    rw [hvtx_arrow Kp 1 1]
    exact strictKanCube_verticalEdge fst₀ snd₀ f₀_s g₀_s hw₀ fst₁ snd₁ f₁_s g₁_s hw₁
      cmMap pFS (𝟙 pt0) pKan hPf hPs hAf hBg 1 1
  have hSK11_edge : arrowVertexEquiv spaces.{u} (vtx SK 1 1) = SSet.yonedaEquiv.symm f'.edge := by
    rw [hvtx_arrow K 1 1, hK11]
  have hSp11_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) (vtx Sp 1 1) = spaces.ofKan E := by
    rw [hvtx_ep Kp 1 1 0]; change (SSet.ι₀ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 1 1) = _
    rw [strictKanCube_ι₀, strictKanSquareNerve_vertex₁₁]
  have hSp11_1 : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) (vtx Sp 1 1) = spaces.ofKan B := by
    rw [hvtx_ep Kp 1 1 1]; change (SSet.ι₁ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 1 1) = _
    rw [strictKanCube_ι₁, strictKanSquareNerve_vertex₁₁]
  have hSK11_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) (vtx SK 1 1) = a' := by
    rw [hvtx_ep K 1 1 0]
    have h := congrArg (fun k ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ k)) hK0_sides.bottom
    rw [← Category.assoc, hsB0, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, u₁.tgt_eq] at h
    exact h.symm
  have hSK11_1 : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) (vtx SK 1 1) = b' := by
    rw [hvtx_ep K 1 1 1]
    have h := congrArg (fun k ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ k)) hK1_sides.bottom
    rw [← Category.assoc, hsB0, SSet.const_comp, SSet.yonedaEquiv_const,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, v₁.tgt_eq] at h
    exact h.symm
  have hev_edge {p q : spaces.{u} _⦋0⦌} {v : A_sp _⦋0⦌} {k : Edge p q}
      (hk : arrowVertexEquiv spaces.{u} v = SSet.yonedaEquiv.symm k.edge)
      (h0v : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) v = p)
      (h1v : (arrowEndpoint spaces.{u} 1).app (op ⦋0⦌) v = q) :
      homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v) =
        eqToHom (congrArg HomotopyCategory.mk h0v) ≫ homMk k ≫
          eqToHom (congrArg HomotopyCategory.mk h1v.symm) := by
    have heq : (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v).edge = k.edge :=
      SSet.yonedaEquiv.symm.injective (by
        rw [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry,
          Equiv.symm_apply_apply]
        exact hk)
    have hof : LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v =
        k.ofEq h0v.symm h1v.symm := Edge.ext heq
    rw [hof]
    have hof_eq : ∀ {p₁ p₂ q₁ q₂ : spaces.{u} _⦋0⦌} (hp : p₁ = p₂) (hq : q₁ = q₂) (m : Edge p₂ q₂),
        homMk (m.ofEq hp.symm hq.symm) =
          eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk m ≫
            eqToHom (congrArg HomotopyCategory.mk hq.symm) := by
      rintro _ _ _ _ rfl rfl m; simp [Edge.ofEq]; rfl
    exact hof_eq h0v h1v k
  let s_cc : (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison spaces.{u}).obj
      (HomotopyCategory.mk (vtx Sp 1 1)) ⟶
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison spaces.{u}).obj
        (HomotopyCategory.mk (vtx SK 1 1)) :=
    Arrow.homMk
      (eqToHom (congrArg HomotopyCategory.mk hSp11_0) ≫
        inv (homMk (spacesEdgeOfHom iKan)) ≫ homMk rA ≫
        eqToHom (congrArg HomotopyCategory.mk hSK11_0.symm))
      (eqToHom (congrArg HomotopyCategory.mk hSp11_1) ≫ homMk rB ≫
        eqToHom (congrArg HomotopyCategory.mk hSK11_1.symm))
      (by
        change (eqToHom (congrArg HomotopyCategory.mk hSp11_0) ≫
            inv (homMk (spacesEdgeOfHom iKan)) ≫ homMk rA ≫
            eqToHom (congrArg HomotopyCategory.mk hSK11_0.symm)) ≫
            homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge (vtx SK 1 1)) =
          homMk (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge (vtx Sp 1 1)) ≫
            (eqToHom (congrArg HomotopyCategory.mk hSp11_1) ≫ homMk rB ≫
              eqToHom (congrArg HomotopyCategory.mk hSK11_1.symm))
        rw [hev_edge hSp11_edge hSp11_0 hSp11_1, hev_edge hSK11_edge hSK11_0 hSK11_1]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hcomp_ip : homMk (spacesEdgeOfHom iKan) ≫ homMk (spacesEdgeOfHom pKan) =
            homMk (spacesEdgeOfHom fKan) := by
          rw [← homMk_spacesEdgeOfHom_comp, hip]
        have hp_eq : homMk (spacesEdgeOfHom pKan) =
            inv (homMk (spacesEdgeOfHom iKan)) ≫ homMk (spacesEdgeOfHom fKan) := by
          rw [← hcomp_ip, IsIso.inv_hom_id_assoc]
        rw [hp_eq, Category.assoc, ← Category.assoc (homMk (spacesEdgeOfHom fKan)), hsq,
          Category.assoc])
  obtain ⟨cc, hcc_map⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.exists_edge_of_comparison_hom s_cc
  have hcc₀ : homMk (cc.map (arrowEndpoint spaces.{u} 0)) =
      eqToHom (congrArg HomotopyCategory.mk hSp11_0) ≫
        inv (homMk (spacesEdgeOfHom iKan)) ≫ homMk rA ≫
        eqToHom (congrArg HomotopyCategory.mk hSK11_0.symm) := by
    have h := congrArg Arrow.Hom.left hcc_map
    rwa [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_left,
      SSet.mapHomotopyCategory_map_homMk] at h
  have hcc₁ : homMk (cc.map (arrowEndpoint spaces.{u} 1)) =
      eqToHom (congrArg HomotopyCategory.mk hSp11_1) ≫ homMk rB ≫
        eqToHom (congrArg HomotopyCategory.mk hSK11_1.symm) := by
    have h := congrArg Arrow.Hom.right hcc_map
    rwa [LeanFormalizations.Quasicategories.ArrowHomotopyComparison.comparison_map_right,
      SSet.mapHomotopyCategory_map_homMk] at h
  have hcc : IsIso (homMk cc) := by
    have isIso_eqToHom_sp : ∀ {X Y : spaces.{u}.HomotopyCategory} (h : X = Y), IsIso (eqToHom h) := by
      rintro _ _ rfl; infer_instance
    rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
    intro v
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j
    · change IsIso ((mapHomotopyCategory (arrowEndpoint spaces.{u} 0)).map (homMk cc))
      rw [SSet.mapHomotopyCategory_map_homMk, hcc₀]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_eqToHom_sp _)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hrA (isIso_eqToHom_sp _)))
    · change IsIso ((mapHomotopyCategory (arrowEndpoint spaces.{u} 1)).map (homMk cc))
      rw [SSet.mapHomotopyCategory_map_homMk, hcc₁]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_eqToHom_sp _)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hrB (isIso_eqToHom_sp _))
  -- Check `hac : homMk SpB ≫ homMk cc = homMk aa ≫ homMk SKB` and `hbc : homMk SpR ≫ homMk cc = homMk bb ≫ homMk SKR`
  -- via `comm_side_of_isFinal_π₀`!
  have hac : homMk SpB ≫ homMk cc = homMk aa ≫ homMk SKB := by
    have hSp10_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) (vtx Sp 1 0) = spaces.ofKan fsE := by
      rw [hvtx_ep Kp 1 0 0]; change (SSet.ι₀ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 1 0) = _
      rw [strictKanCube_ι₀, strictKanSquareNerve_vertex₁₀]
    let c_e : (fixedSourceArrows e) _⦋0⦌ :=
      SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv e).symm
        ⟨SSet.const e, SSet.comp_const _ _⟩)
    refine comm_side_of_isFinal_π₀ iKan rA SpB SKB aa cc hfin_Sp10 hSp10_0 hSK10_0 hSp11_0 hSK11_0
      (by rw [hSp10_0]; exact isFinal_of_rlp (rlp_monomorphisms_fixedSourceArrows_terminal e))
      f₀_s u₁ ?_ ?_ hcc₀ c_e x₁ ?_ hu₁_π₀
    · apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSpB, Category.assoc, hSp_ev 0]
      change sideB ≫ SSet.ι₀ ≫ Kp = _
      rw [strictKanCube_ι₀]
      exact (isSquareWithSides_strictKanSquareNerve fst₀ snd₀ f₀_s g₀_s hw₀).bottom.symm
    · apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSKB, Category.assoc, hSK_ev 0]
      exact hK0_sides.bottom.symm
    · have htarget : f₀_s.hom.app (op ⦋0⦌) c_e = e := by
        have h0 : SSet.yonedaEquiv.symm c_e ≫ fixedSourceArrowsTarget e = SSet.const e := by
          rw [← LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv_target,
            show SSet.yonedaEquiv.symm c_e =
              (LeanFormalizations.Quasicategories.fixedSourceArrowsHomEquiv e).symm
                ⟨SSet.const e, SSet.comp_const _ _⟩ from Equiv.symm_apply_apply _ _,
            Equiv.apply_symm_apply, SSet.comp_const]
        have h1 := congrArg SSet.yonedaEquiv h0
        rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h1
      rw [mapπ₀_mk, htarget]
      exact hc₁.symm
  have hbc : homMk SpR ≫ homMk cc = homMk bb ≫ homMk SKR := by
    have hSp01_0 : (arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) (vtx Sp 0 1) = spaces.ofKan pt0 := by
      rw [hvtx_ep Kp 0 1 0]; change (SSet.ι₀ ≫ Kp).app (op ⦋0⦌) (squareTensorVertex 0 1) = _
      rw [strictKanCube_ι₀, strictKanSquareNerve_vertex₀₁]
    let ptΔ0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    refine comm_side_of_isFinal_π₀ iKan rA SpR SKR bb cc hfin_Sp01 hSp01_0 hSK01_0 hSp11_0 hSK11_0
      (by
        rw [hSp01_0]
        have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
          isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
        exact isFinal_of_rlp
          (MorphismProperty.rlp_of_isIso (monomorphisms SSet.{u}) (terminal.from (Δ[0] : SSet.{u}))))
      g₀_s u₂ ?_ ?_ hcc₀ ptΔ0 x₂ ?_ hu₂_π₀
    · apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSpR, Category.assoc, hSp_ev 0]
      change sideR ≫ SSet.ι₀ ≫ Kp = _
      rw [strictKanCube_ι₀]
      exact (isSquareWithSides_strictKanSquareNerve fst₀ snd₀ f₀_s g₀_s hw₀).right.symm
    · apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hSKR, Category.assoc, hSK_ev 0]
      exact hK0_sides.right.symm
    · rw [mapπ₀_mk]
      change π₀.mk (R.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op e') = _
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
      exact hc₂.symm
  -- Apply `IsPullbackSquare.iso_apex_of_equiv_cospan` in `Fun(Δ¹, spaces)`!
  obtain ⟨isoApex⟩ := hSp_pb.iso_apex_of_equiv_cospan hSK_pb hSp_sides hSK_sides haa hbb hcc hac hbc
  have hare_apex : AreHomotopic (SSet.yonedaEquiv.symm (spacesEdgeOfHom cmMap).edge)
      (SSet.yonedaEquiv.symm f₀.edge) := by
    have hSp00 : arrowVertexEquiv spaces.{u} (vtx Sp 0 0) =
        SSet.yonedaEquiv.symm (spacesEdgeOfHom cmMap).edge := by
      rw [hvtx_arrow Kp 0 0]
      exact strictKanCube_verticalEdge fst₀ snd₀ f₀_s g₀_s hw₀ fst₁ snd₁ f₁_s g₁_s hw₁
        cmMap pFS (𝟙 pt0) pKan hPf hPs hAf hBg 0 0
    have hSK00 : arrowVertexEquiv spaces.{u} (vtx SK 0 0) = SSet.yonedaEquiv.symm f₀.edge := by
      rw [hvtx_arrow K 0 0, hK00]
    rw [← hSp00, ← hSK00, AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    have hinv (v : A_sp _⦋0⦌) :
        SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u} (arrowVertexEquiv spaces.{u} v) = v :=
      Equiv.apply_symm_apply _ v
    rw [hinv, hinv]
    exact ⟨isoApex⟩
  exact (isNConnective_iff_of_areHomotopic hare_apex _).2 hf₀_m

private theorem strictFiber_pullbackSquare {E B : KanCat.{u}} (p : E ⟶ B) [Fibration p.hom]
    (y : B.obj _⦋0⦌) :
    have : E.obj.KanComplex := E.property
    have : B.obj.KanComplex := B.property
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (pullback p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj)).KanComplex :=
      kanComplex_of_isPullback (IsPullback.of_hasPullback p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj))
    let Fb := pullback p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj)
    let FbKan : KanCat.{u} := KanCat.of Fb
    let to1Fb : FbKan ⟶ onePointSpace.{u} := ObjectProperty.homMk (toOnePoint Fb)
    let πFb : FbKan ⟶ E := ObjectProperty.homMk (pullback.fst p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj))
    ∃ (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u}),
      IsPullbackSquare s ∧
      IsSquareWithSides s (spacesEdgeOfHom to1Fb) (spacesEdgeOfHom πFb)
        (spacesEdgeOfHom (pointHom y)) (spacesEdgeOfHom p) ∧
      mapπ₀ (spacesHom (spacesEdgeOfHom (pointHom y))).hom (π₀.mk PUnit.unit) = π₀.mk y := by
  have : E.obj.KanComplex := E.property
  have : B.obj.KanComplex := B.property
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (pullback p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj)).KanComplex :=
    kanComplex_of_isPullback (IsPullback.of_hasPullback p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj))
  let Fb := pullback p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj)
  let FbKan : KanCat.{u} := KanCat.of Fb
  let to1Fb : FbKan ⟶ onePointSpace.{u} := ObjectProperty.homMk (toOnePoint Fb)
  let πFb : FbKan ⟶ E := ObjectProperty.homMk (pullback.fst p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj))
  have hw : to1Fb.hom ≫ (pointHom y).hom = πFb.hom ≫ p.hom := by
    change toOnePoint Fb ≫ SSet.const y = pullback.fst p.hom (SSet.const y) ≫ p.hom
    rw [pullback.condition, SSet.comp_const, SSet.comp_const]
  have hpb : IsPullback to1Fb.hom πFb.hom (pointHom y).hom p.hom := by
    let e0 : (Δ[0] : SSet.{u}) ≅ onePointSpace.{u}.obj :=
      stdSimplex.isTerminalObj₀.uniqueUpToIso
        (IsTerminal.ofUniqueHom (fun X ↦ toOnePoint X) (fun _ _ ↦ toOnePoint_ext _ _))
    exact (IsPullback.of_hasPullback p.hom (SSet.const y : (Δ[0] : SSet.{u}) ⟶ B.obj)).flip.of_iso
      (Iso.refl _) e0 (Iso.refl _) (Iso.refl _) (toOnePoint_ext _ _)
      (by dsimp [πFb]; exact (Category.id_comp _).symm)
      (by dsimp [pointHom]; exact Category.comp_id _)
      (by exact (Category.id_comp _).symm)
  refine ⟨strictKanSquareNerve to1Fb.hom πFb.hom (pointHom y).hom p.hom hw,
    isPullbackSquare_strictKanSquareNerve_of_fibration_bottom to1Fb.hom πFb.hom
      (pointHom y).hom p.hom hpb,
    isSquareWithSides_strictKanSquareNerve to1Fb πFb (pointHom y) p hw, ?_⟩
  rw [spacesHom_spacesEdgeOfHom]
  change mapπ₀ (SSet.const (X := onePointSpace.{u}.obj) y) (π₀.mk PUnit.unit) = π₀.mk y
  rw [mapπ₀_mk]
  change π₀.mk (B.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = π₀.mk y
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- **Fiber-product connectivity induction in `spaces`.** A morphism `f : a ⟶ b` of spaces is
`(m + 1)`-connective if it is an effective epimorphism (`0`-connective) and for every pair of
points `x, x'` of `a`, there is a cube `K : (Δ¹ × Δ¹) × Δ¹ ⟶ spaces` whose `0`-face and `1`-face
are pullback squares of two final objects over an equivalent morphism `f' : a' ⟶ b'` (hitting the
path components of `x` and `x'` transported to `a'`), such that the `(0, 0)`-edge of `K` is
`m`-connective.

This is the space-level inductive step in the proof of
[HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726). -/
theorem isNConnective_spaces_succ_of_forall_fiberProduct {a b : spaces.{u} _⦋0⦌}
    (f : Edge a b) (m : ℕ) (h0 : IsEffectiveEpimorphism f)
    (hstep : ∀ (x x' : (spaces.vertexEquiv a).obj _⦋0⦌),
      ∃ (K : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ spaces.{u})
        (a' b' : spaces.{u} _⦋0⦌) (f' : Edge a' b')
        (rA : Edge a a') (rB : Edge b b') (_ : IsIso (homMk rA)) (_ : IsIso (homMk rB))
        (_ : homMk f ≫ homMk rB = homMk rA ≫ homMk f')
        (g₀ t₁₀ t₀₁ g₁ t₁₁ t₀₁' : spaces.{u} _⦋0⦌)
        (u₁ : Edge t₁₀ a') (u₂ : Edge t₀₁ a')
        (v₁ : Edge t₁₁ b') (v₂ : Edge t₀₁' b')
        (p₁ : Edge g₀ t₁₀) (p₂ : Edge g₀ t₀₁)
        (q₁ : Edge g₁ t₁₁) (q₂ : Edge g₁ t₀₁')
        (f₀ : Edge g₀ g₁),
        IsPullbackSquare (SSet.ι₀ ≫ K) ∧
        IsPullbackSquare (SSet.ι₁ ≫ K) ∧
        IsSquareWithSides (SSet.ι₀ ≫ K) p₁ p₂ u₁ u₂ ∧
        IsSquareWithSides (SSet.ι₁ ≫ K) q₁ q₂ v₁ v₂ ∧
        IsFinal spaces.{u} t₁₀ ∧ IsFinal spaces.{u} t₀₁ ∧
        IsFinal spaces.{u} t₁₁ ∧ IsFinal spaces.{u} t₀₁' ∧
        lift (SSet.const (squareTensorVertex 1 1)) (𝟙 Δ[1]) ≫ K = SSet.yonedaEquiv.symm f'.edge ∧
        lift (SSet.const (squareTensorVertex 0 0)) (𝟙 Δ[1]) ≫ K = SSet.yonedaEquiv.symm f₀.edge ∧
        (∀ p : (spaces.vertexEquiv t₁₀).obj _⦋0⦌,
          π₀.mk ((spacesHom u₁).hom.app (op ⦋0⦌) p) = π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x)) ∧
        (∀ p : (spaces.vertexEquiv t₀₁).obj _⦋0⦌,
          π₀.mk ((spacesHom u₂).hom.app (op ⦋0⦌) p) = π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x')) ∧
        IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) f₀) :
    IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) f := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective a
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective b
  change Edge (spaces.ofKan A) (spaces.ofKan B) at f
  obtain ⟨fKan, rfl⟩ : ∃ g : A ⟶ B, f = spacesEdgeOfHom g := ⟨_, (spacesEdgeOfHom_spacesHom f).symm⟩
  have : A.obj.KanComplex := A.property
  have : B.obj.KanComplex := B.property
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  -- Replace `fKan.hom` by a Kan fibration `R.p : R.obj ⟶ B.obj`.
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty fKan.hom
  have : Fibration R.p := R.fibration
  have : R.obj.KanComplex := isFibrant_of_fibration R.p
  let E : KanCat.{u} := KanCat.of R.obj
  let iKan : A ⟶ E := ObjectProperty.homMk R.i
  let pKan : E ⟶ B := ObjectProperty.homMk R.p
  have : Fibration pKan.hom := R.fibration
  have hi_iso : IsIso (homMk (spacesEdgeOfHom iKan)) :=
    isIso_homMk_spacesEdgeOfHom iKan R.hasSimplicialHomotopyInverse
  have hip : iKan ≫ pKan = fKan := ObjectProperty.hom_ext _ R.fac
  have hare_fp : AreHomotopic (SSet.yonedaEquiv.symm (spacesEdgeOfHom fKan).edge)
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom pKan).edge) :=
    areHomotopic_of_commSq (asIso (homMk (spacesEdgeOfHom iKan))) (Iso.refl _) (by
      simp [← homMk_spacesEdgeOfHom_comp, hip])
  change IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (spacesEdgeOfHom fKan)
  rw [isNConnective_iff_of_areHomotopic hare_fp]
  have h0p : IsEffectiveEpimorphism (spacesEdgeOfHom pKan) :=
    (isEffectiveEpimorphism_iff_of_areHomotopic hare_fp).1 h0
  -- Test `(m + 1)`-connectivity of `pKan` on every strict fiber `Fb = pullback R.p (const y)`.
  refine isNConnective_spaces_of_forall_fiber (m + 1) (spacesEdgeOfHom pKan) fun y ↦ ?_
  let yB : B.obj _⦋0⦌ := y
  let Fb := pullback pKan.hom (SSet.const yB : (Δ[0] : SSet.{u}) ⟶ B.obj)
  have : Fb.KanComplex := kanComplex_of_isPullback
    (IsPullback.of_hasPullback pKan.hom (SSet.const yB : (Δ[0] : SSet.{u}) ⟶ B.obj))
  let FbKan : KanCat.{u} := KanCat.of Fb
  let πFb : FbKan ⟶ E := ObjectProperty.homMk (pullback.fst pKan.hom (SSet.const yB : (Δ[0] : SSet.{u}) ⟶ B.obj))
  let to1Fb : FbKan ⟶ onePointSpace.{u} := ObjectProperty.homMk (toOnePoint Fb)
  obtain ⟨sFb, hsFb_pb, hsFb_sides, hsFb_pt⟩ := strictFiber_pullbackSquare pKan yB
  refine ⟨spaces.ofKan FbKan, sFb, spacesEdgeOfHom to1Fb, spacesEdgeOfHom πFb,
    spacesEdgeOfHom (pointHom yB), hsFb_pb, hsFb_sides, hsFb_pt, ?_⟩
  -- Step 1: `Fb` is nonempty since `pKan` is an effective epimorphism.
  have hneFb : Nonempty (Fb _⦋0⦌) := by
    have h0Fb : IsEffectiveEpimorphism (spacesEdgeOfHom to1Fb) :=
      (isNConnective_zero_iff _).1
        (isInfinityTopos_spaces.connectivityAmbient.isNConnective_of_isPullbackSquare hsFb_pb hsFb_sides
          ((isNConnective_zero_iff _).2 h0p))
    obtain ⟨z, _⟩ := (isEffectiveEpimorphism_spaces_iff_surjective_mapπ₀ _).1 h0Fb
      (π₀.mk PUnit.unit)
    obtain ⟨z₀, rfl⟩ := π₀.mk_surjective z
    exact ⟨z₀⟩
  -- Step 2: Apply `isNConnective_succ_toOnePoint_of_arrowEndpoints` to `Fb`.
  have : (Fb ⊗ Fb).KanComplex := kanComplex_prod Fb Fb
  refine isNConnective_succ_toOnePoint_of_arrowEndpoints Fb m hneFb ?_
  -- Step 3: Apply `isNConnective_spaces_of_forall_fiber m` to `arrowEndpoints Fb`.
  let epFb : KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Fb) ⟶ KanCat.of (Fb ⊗ Fb) :=
    ObjectProperty.homMk (arrowEndpoints Fb)
  have : Fibration epFb.hom := fibration_arrowEndpoints Fb
  refine isNConnective_spaces_of_forall_fiber m (spacesEdgeOfHom epFb) fun xx' ↦ ?_
  rcases (xx' : (Fb ⊗ Fb) _⦋0⦌) with ⟨x, x'⟩
  let pXX' : (Fb ⊗ Fb) _⦋0⦌ := (x, x')
  let fib := pullback epFb.hom (SSet.const pXX' : (Δ[0] : SSet.{u}) ⟶ Fb ⊗ Fb)
  have : fib.KanComplex := kanComplex_of_isPullback
    (IsPullback.of_hasPullback epFb.hom (SSet.const pXX' : (Δ[0] : SSet.{u}) ⟶ Fb ⊗ Fb))
  let fibKan : KanCat.{u} := KanCat.of fib
  let to1Fib : fibKan ⟶ onePointSpace.{u} := ObjectProperty.homMk (toOnePoint fib)
  let incFib : fibKan ⟶ KanCat.of ((ihom (Δ[1] : SSet.{u})).obj Fb) :=
    ObjectProperty.homMk (pullback.fst epFb.hom (SSet.const pXX' : (Δ[0] : SSet.{u}) ⟶ Fb ⊗ Fb))
  obtain ⟨sFib, hsFib_pb, hsFib_sides, hsFib_pt⟩ := strictFiber_pullbackSquare epFb pXX'
  refine ⟨spaces.ofKan fibKan, sFib, spacesEdgeOfHom to1Fib, spacesEdgeOfHom incFib,
    spacesEdgeOfHom (pointHom pXX'), hsFib_pb, hsFib_sides, hsFib_pt, ?_⟩
  -- Step 4: Identify `fib ⟶ *` as the fiber of `cylinderMappingFiberMap R.p e e'`.
  let e : R.obj _⦋0⦌ := (pullback.fst R.p (SSet.const yB : (Δ[0] : SSet.{u}) ⟶ B.obj)).app (op ⦋0⦌) x
  let e' : R.obj _⦋0⦌ := (pullback.fst R.p (SSet.const yB : (Δ[0] : SSet.{u}) ⟶ B.obj)).app (op ⦋0⦌) x'
  have he : R.p.app (op ⦋0⦌) e = yB := by
    simpa [e] using ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := R.p)
        (g := (SSet.const yB : (Δ[0] : SSet.{u}) ⟶ B.obj))) (op ⦋0⦌)) x
  have he' : R.p.app (op ⦋0⦌) e' = yB := by
    simpa [e'] using ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := R.p)
        (g := (SSet.const yB : (Δ[0] : SSet.{u}) ⟶ B.obj))) (op ⦋0⦌)) x'
  let cB := constPathVertexEq R.p he he'
  have : (cylinderMappingFiber e e').KanComplex := cylinderMappingFiber_kanComplex e e'
  have : (cylinderMappingFiber (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')).KanComplex :=
    cylinderMappingFiber_kanComplex (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e')
  let cmE : KanCat.{u} := KanCat.of (cylinderMappingFiber e e')
  let cmB : KanCat.{u} := KanCat.of (cylinderMappingFiber (R.p.app (op ⦋0⦌) e) (R.p.app (op ⦋0⦌) e'))
  let cmMap : cmE ⟶ cmB := ObjectProperty.homMk (cylinderMappingFiberMap R.p e e')
  have : Fibration cmMap.hom := fibration_cylinderMappingFiberMap R.p e e'
  have : (pullback cmMap.hom (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ cmB.obj)).KanComplex :=
    kanComplex_of_isPullback (IsPullback.of_hasPullback cmMap.hom (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ cmB.obj))
  let isoFib : fib ≅ pullback cmMap.hom (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ cmB.obj) :=
    cylinderMappingFiberPullbackIso R.p yB x x' rfl rfl he he'
  obtain ⟨sCm, hsCm_pb, hsCm_sides, -⟩ := strictFiber_pullbackSquare cmMap cB
  have hCmFib_m : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdgeOfHom (X := KanCat.of (pullback cmMap.hom (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ cmB.obj)))
        (Y := onePointSpace.{u}) (ObjectProperty.homMk (toOnePoint _))) :=
    isInfinityTopos_spaces.connectivityAmbient.isNConnective_of_isPullbackSquare hsCm_pb hsCm_sides
      (isNConnective_cylinderMappingFiberMap_of_cube fKan m R e e' hstep)
  have hiso_fib : IsIso (homMk (spacesEdgeOfHom (X := fibKan)
      (Y := KanCat.of (pullback cmMap.hom (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ cmB.obj)))
      (ObjectProperty.homMk isoFib.hom))) :=
    isIso_homMk_spacesEdgeOfHom _ (hasSimplicialHomotopyInverse_of_isIso isoFib.hom)
  have hare_fib : AreHomotopic (SSet.yonedaEquiv.symm (spacesEdgeOfHom to1Fib).edge)
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom
        (X := KanCat.of (pullback cmMap.hom (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ cmB.obj)))
        (Y := onePointSpace.{u}) (ObjectProperty.homMk (toOnePoint _))).edge) :=
    areHomotopic_of_commSq (asIso (homMk (spacesEdgeOfHom (X := fibKan)
      (Y := KanCat.of (pullback cmMap.hom (SSet.const cB : (Δ[0] : SSet.{u}) ⟶ cmB.obj)))
      (ObjectProperty.homMk isoFib.hom)))) (Iso.refl _) (by
      simp only [Iso.refl_hom, asIso_hom, Category.comp_id, ← homMk_spacesEdgeOfHom_comp]
      exact congrArg (fun g ↦ homMk (spacesEdgeOfHom g)) (ObjectProperty.hom_ext _ (toOnePoint_ext _ _)))
  exact (isNConnective_iff_of_areHomotopic hare_fib _).2 hCmFib_m

end FiberProductInduction

end

end HigherToposTheory
