module

public import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization
public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
public import HigherToposTheory.Chapter6.CompactSubobjectStability
public import HigherToposTheory.Chapter6.LocalMorphismClasses
public import HigherToposTheory.Chapter6.RelativeCompactClassifierDescent
public import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SlicePullbackSquares

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter4.UndercategoryVertexChange
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import all HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import all HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter6.RelativelyCompactMonomorphisms
import HigherToposTheory.Chapter6.FilteredCompactRetract
import HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.TestMapPullback

/-!
# Classifying objects for relatively compact local classes of morphisms

Formalization of [HTT Proposition 6.1.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=586)
(April 9, 2017, printed pp. 568–570):

> Let `X` be a presentable ∞-category in which colimits are universal and let `S` be a local
> class of morphisms in `X`. For each regular cardinal `κ`, let `S_κ` denote the collection of all
> morphisms `f` which belong to `S` and are relatively `κ`-compact. If `κ` is sufficiently large,
> then `S_κ` has a classifying object.

## Proof architecture

1. **Pullback closure of compact objects at sufficiently large regular ranks
   (`IsPullbackClosedCompactObjects`, `isPullbackClosedCompactObjects_of_sharp`,
   `exists_regular_pullbackClosed_above`)**:
   - Using HTT Proposition 5.4.7.4 (`IsKappaCompactObject.of_isLimitDiagram_finite`), in any
     `κ`-accessible quasicategory `X : SSet.{u + 1}` with small generator `B`, for every
     uncountable regular cardinal `τ` sharply above `κ` (`HasSharpCardinalBound κ τ`) with
     `IsKappaSmall B τ`, the full subcategory `X^τ` of `τ`-compact objects is closed under
     pullbacks (`IsPullbackClosedCompactObjects X τ`) and `X` is `τ`-accessible.
2. **Pullback stability and small coproduct stability of `S_τ` (for every regular `τ ≥ κ`)**:
   - Pullback stability of `S_τ = S ∩ relativelyKappaCompactArrows X τ` follows from pullback
     stability of `S` and `isPullbackStableArrowClass_relativelyKappaCompactArrows`.
   - Small coproduct stability (`IsStableUnderSmallCoproducts`) holds for every regular `τ ≥ κ`
     without pullback closure of `X^τ`. A test map from a `τ`-compact object into the coproduct
     of the targets is pulled back to a Cartesian coproduct over that test object
     (`isRelativelyKappaCompact_apex_of_testPullbacks`); its targets are refined by `τ`-compact
     colimits via HTT Proposition 4.4.1.1 (`CoproductColimits`) and a small-subcomplex filtered
     decomposition (`SmallSubcomplexColimitAssembly`); HTT Corollary 5.3.4.15
     (`IsKappaCompactObject.of_isColimitDiagram_smallCardinal`) makes the stage sources
     `τ`-compact, and the test source is a retract of a stage source
     (`isKappaCompactObject_source_of_filteredConePullbacks`).
3. **Essential smallness of restricted slices `arrowClassSlice S_τ x` (unconditional)**:
   - For every `x : X _⦋0⦌`, writing `x` as a `u`-small colimit `q : K▷ ⟶ X` of `τ`-compact
     objects and pulling back along `q` embeds the isomorphism classes of arrows over `x` in `S_τ`
     into a `u`-small index built from a small model of `X^τ` (`CompactObjectsEssentiallySmall`).
4. **Assembly of HTT Proposition 6.1.6.7**:
   - Cartesian pushout stability of `S_τ` reduces directly to HTT Lemma 6.1.6.6
     (`RelativeCompactCartesianPushoutHypothesis`, matching the exact statement of PR #1827).
   - Locality of `S_τ` then follows from `isLocalMorphismClass_iff_coproductAndPushoutDescent`.
   - Existence of a classifying object for `S_τ` then follows directly from HTT Proposition 6.1.6.3
     (`exists_classifyingObject_iff_local_and_essentiallySmall` in
     `ClassifyingObjectCharacterization`), leaving only its `ArrowClassLocalityPreservesLimits S_τ`
     hypothesis (the `(2) ↔ (3)` limit-preservation clause of HTT Lemma 6.1.3.7).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Core definitions and pullback-closure bounds -/

/-- The class `S_κ` of morphisms in `S` that are relatively `κ`-compact
(HTT Proposition 6.1.6.7). -/
def relativelyKappaCompactLocalClass (X : SSet.{u + 1})
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) (κ : Cardinal.{u}) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ X) :=
  S ∩ relativelyKappaCompactArrows X κ

/-- Stability of the `τ`-compact objects of `X` under pullbacks (`IsPullbackSquare`), matching the
exact pullback-closure hypothesis of HTT Lemma 6.1.6.6. -/
def IsPullbackClosedCompactObjects (X : SSet.{u + 1}) (τ : Cardinal.{u}) : Prop :=
  ∀ P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X, IsPullbackSquare P →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 1 0)) →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 1 1)) →
    IsKappaCompactObject.{u + 1, u, u} τ (P.app (op ⦋0⦌) (squareShapeVertex 0 0))

/-- Exact statement of **HTT Lemma 6.1.6.6** at fixed rank `τ` (matching
`isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares` from PR #1827): for a Cartesian
transformation between two pushout squares in `X`, relative `τ`-compactness of the three span
components implies relative `τ`-compactness of the fourth component. -/
def RelativeCompactCartesianPushoutHypothesis (X : SSet.{u + 1})
    (τ : Cardinal.{u}) : Prop :=
  ∀ (α : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
    IsCartesianTransformation α →
    IsPushoutSquare (α ≫ arrowEndpoint X 0) ∧ IsPushoutSquare (α ≫ arrowEndpoint X 1) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (α.app (op ⦋0⦌) (squareShapeVertex 1 1)))

/-- If `S` is pullback-stable, then `S_κ = S ∩ relativelyKappaCompactArrows X κ` is
pullback-stable. -/
theorem isPullbackStableArrowClass_relativelyKappaCompactLocalClass {X : SSet.{u + 1}}
    [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : IsPullbackStableArrowClass S) (κ : Cardinal.{u}) :
    IsPullbackStableArrowClass (relativelyKappaCompactLocalClass X S κ) :=
  fun F hF h0 ↦
    ⟨hS F hF h0.1, isPullbackStableArrowClass_relativelyKappaCompactArrows κ F hF h0.2⟩

private theorem ι₀_app_zero_coord (j : Fin 2) :
    (SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex j 0 := by
  apply Prod.ext
  · rfl
  · change ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm 0
    rfl

private theorem ι₁_app_zero_coord (j : Fin 2) :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex j 1 := by
  apply Prod.ext
  · rfl
  · change ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm 1
    rfl

private theorem leftCylinderEndpoint_app_zero_coord (i j : Fin 2) :
    (leftCylinderEndpoint i (Δ[1] : SSet.{u + 1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex i j := by
  apply Prod.ext
  · change ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm j) = stdSimplex.obj₀Equiv.symm i
    rfl
  · rfl

/-- When `X^τ` is closed under pullbacks, any morphism `f : Δ[1] ⟶ X` whose source and target are
`τ`-compact is relatively `τ`-compact. -/
theorem isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed {X : SSet.{u + 1}}
    {τ : Cardinal.{u}} (hPull : IsPullbackClosedCompactObjects X τ)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ X)
    (hSrc : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hTgt : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsRelativelyKappaCompact.{u + 1, u, u} τ f := by
  intro P hPRight hPPull hPLow
  have h00 : (SSet.ι₀ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      P.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    rw [← ι₀_app_zero_coord 0]; rfl
  have h01 : (SSet.ι₁ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      P.app (op ⦋0⦌) (squareShapeVertex 0 1) := by
    rw [← ι₁_app_zero_coord 0]; rfl
  have h10 : P.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← hPRight, ← leftCylinderEndpoint_app_zero_coord 1 0]; rfl
  have h11 : P.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← hPRight, ← leftCylinderEndpoint_app_zero_coord 1 1]; rfl
  rw [h00]
  exact hPull P hPPull (h10.symm ▸ hSrc) (h01 ▸ hPLow) (h11.symm ▸ hTgt)

private def horn22VertexLocal (k : Fin 3) : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌ :=
  match k with
  | 0 => SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  | 1 => SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  | 2 => SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)

private theorem horn22_vertex_cases_local (v : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) :
    ∃ k : Fin 3, v = horn22VertexLocal k := by
  obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
  refine ⟨k, Subtype.ext (hk.symm.trans ?_)⟩
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases k <;> rfl

private theorem simplicialJoinInl_ne_inr_local {A B : SSet.{u + 1}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (simplicialJoinInl A B).app (op ⦋0⦌) a ≠ (simplicialJoinInr A B).app (op ⦋0⦌) b := by
  let tA := stdSimplex.isTerminalObj₀.from A
  let tB := stdSimplex.isTerminalObj₀.from B
  let π : simplicialJoin A B ⟶ (Δ[1] : SSet.{u + 1}) :=
    simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom
  intro hEq
  have hπ := congrArg (stdSimplex.obj₀Equiv ∘ π.app (op ⦋0⦌)) hEq
  have hL : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌) ((simplicialJoinInl A B).app (op ⦋0⦌) a)) = 0 := by
    change stdSimplex.obj₀Equiv (((simplicialJoinInl A B ≫
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌)) a) = 0
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialJoinStdIso_inl]
    have hx : tA.app (op ⦋0⦌) a = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change stdSimplex.obj₀Equiv ((stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)).app
      (op ⦋0⦌) (tA.app (op ⦋0⦌) a)) = 0
    rw [hx]; rfl
  have hR : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌) ((simplicialJoinInr A B).app (op ⦋0⦌) b)) = 1 := by
    change stdSimplex.obj₀Equiv (((simplicialJoinInr A B ≫
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌)) b) = 1
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
    have hy : tB.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change stdSimplex.obj₀Equiv ((stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app
      (op ⦋0⦌) (tB.app (op ⦋0⦌) b)) = 1
    rw [hy]; rfl
  exact absurd (hL.symm.trans (hπ.trans hR)) (by decide)

private theorem horn22LeftConeIsoSquare_inr_comp_local :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom :=
  (congrArg (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ ·)
    horn22LeftConeIsoSquare_hom_eq).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom) productSquareCospan_eq))

private theorem horn22LeftConeIsoSquare_inr_vertex_local (k : Fin 3) :
    (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
      (horn22VertexLocal k) =
      match k with
      | 0 => squareShapeVertex 1 0
      | 1 => squareShapeVertex 0 1
      | 2 => squareShapeVertex 1 1 := by
  fin_cases k
  · change ((SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [horn22LeftConeIsoSquare_inr_comp_local, ← Category.assoc, productSquareCospan_first,
      ι₁_braiding_eq_leftCylinderEndpoint]
    exact leftCylinderEndpoint_app_zero_coord 1 0
  · change ((SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [horn22LeftConeIsoSquare_inr_comp_local, ← Category.assoc, productSquareCospan_second]
    have hLift : CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) (𝟙 Δ[1]) ≫
        (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [hLift]
    exact ι₁_app_zero_coord 0
  · change ((SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) = _
    rw [horn22LeftConeIsoSquare_inr_comp_local, ← Category.assoc, productSquareCospan_first,
      ι₁_braiding_eq_leftCylinderEndpoint]
    exact leftCylinderEndpoint_app_zero_coord 1 1

private theorem horn22LeftConeIsoSquare_apex_vertex_local :
    horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2]) =
      squareShapeVertex 0 0 := by
  have hApexEq : simplicialLeftConeVertex (Λ[2, 2] : SSet.{u + 1}) =
      (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) := by
    have h : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Λ[2, 2] := by
      rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.{u + 1}.hom_ext _ _, Category.id_comp]
    exact (congrArg SSet.yonedaEquiv h.symm).trans (by rw [SSet.const_comp, SSet.yonedaEquiv_const])
  let w₀ := horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2])
  obtain ⟨ia, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective w₀.1
  obtain ⟨ib, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective w₀.2
  have hw₀ : w₀ = squareShapeVertex ia ib := Prod.ext ha.symm hb.symm
  have hInj : Function.Injective (horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌)) :=
    (ConcreteCategory.bijective_of_isIso (horn22LeftConeIsoSquare.{u + 1}.hom.app (op ⦋0⦌))).1
  fin_cases ia <;> fin_cases ib
  · exact hw₀
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex_local 1).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr_local _ _ hEq
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex_local 0).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr_local _ _ hEq
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex_local 2).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr_local _ _ hEq

/-- Via HTT Proposition 5.4.7.4 (`IsKappaCompactObject.of_isLimitDiagram_finite`), in any
`κ`-accessible quasicategory `X` witnessed by a small generator `B`, for every uncountable regular
cardinal `τ` sharply above `κ` with `IsKappaSmall B τ`, the `τ`-compact objects of `X` are closed
under pullbacks (`IsPullbackClosedCompactObjects X τ`). -/
theorem isPullbackClosedCompactObjects_of_sharp {X B : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hBsmall : IsKappaSmall B τ) (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (_ : IsKappaFiltered J κ) (d : J ⟶ B) (c : simplicialRightCone J ⟶ X),
      simplicialRightConeDiagram.app J ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
        SSet.HomotopyCategory.mk x)) :
    IsPullbackClosedCompactObjects X τ := by
  intro P hPPull h10 h01 h11
  let c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ X := horn22LeftConeIsoSquare.hom ≫ P
  have hBase (v : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialLeftConeDiagram.app Λ[2, 2] ≫ c).app (op ⦋0⦌) v) := by
    obtain ⟨k, rfl⟩ := horn22_vertex_cases_local v
    have hVal : (simplicialLeftConeDiagram.app Λ[2, 2] ≫ c).app (op ⦋0⦌) (horn22VertexLocal k) =
        P.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
            horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) (horn22VertexLocal k)) := rfl
    rw [hVal, horn22LeftConeIsoSquare_inr_vertex_local]
    fin_cases k
    · exact h10
    · exact h01
    · exact h11
  have hApexComp := IsKappaCompactObject.of_isLimitDiagram_finite
    hCol hτ hτ₀ hκτ hBsmall f hf hComp hGen c hPPull hBase
  have hApexEq : c.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2]) =
      P.app (op ⦋0⦌) (squareShapeVertex 0 0) := by
    change P.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
      (simplicialLeftConeVertex Λ[2, 2])) = _
    rw [horn22LeftConeIsoSquare_apex_vertex_local]
  rwa [← hApexEq]

/-- In any presentable quasicategory `X : SSet.{u + 1}`, for every cardinal cutoff `κ₀` there
exists an uncountable regular cardinal `τ ≥ κ₀` strictly above an accessibility rank `κ` of `X`
such that `X` is `τ`-accessible and `X^τ` is closed under pullbacks. -/
theorem exists_regular_pullbackClosed_above {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) (κ₀ : Cardinal.{u}) :
    ∃ (κ τ : Cardinal.{u}), κ.IsRegular ∧ τ.IsRegular ∧ κ₀ ≤ τ ∧ κ < τ ∧
      Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      IsPullbackClosedCompactObjects X τ := by
  obtain ⟨⟨_, κ, hAcc⟩, _⟩ := hPres
  have hAcc' := hAcc
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc'
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  obtain ⟨σB, _, _, hBsmall⟩ := exists_isKappaSmall_of_small B
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ₀ (max κ σB))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hκ₀τ : κ₀ ≤ τ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (Cardinal.cantor μ).le (Order.le_succ _))
  have hκμ : κ ≤ μ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hκτ : κ < τ := lt_of_le_of_lt (le_trans hκμ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hτ₀ : Cardinal.aleph0 < τ :=
    lt_of_le_of_lt (le_trans hμ₀ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hSharp : HasSharpCardinalBound κ τ := hasSharpCardinalBound_succ_two_pow hκμ hμ₀
  have hσBτ : σB ≤ τ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (Cardinal.cantor μ).le (Order.le_succ _))
  have hBτ : IsKappaSmall B τ := lt_of_lt_of_le hBsmall (Cardinal.lift_le.2 hσBτ)
  exact ⟨κ, τ, hCol.isRegular, hτReg, hκ₀τ, hκτ, hτ₀, hAcc,
    hAcc.of_hasSharpCardinalBound hτReg hSharp,
    isPullbackClosedCompactObjects_of_sharp hCol hτReg hτ₀ hSharp hBτ f hf hComp hGen⟩

/-! ### Section 2: Small coproduct stability of `S_τ` -/

/-- Two Cartesian edges over the same base edge with the same target have isomorphic sources in
the homotopy category. -/
private theorem nonempty_iso_source_of_two_cartesianEdges {E S : SSet.{u + 1}}
    [E.Quasicategory] [S.Quasicategory] {p : E ⟶ S} [InnerFibration p]
    {e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ E}
    (h₁ : IsCartesianEdge p e₁) (h₂ : IsCartesianEdge p e₂)
    (hTgt : stdSimplex.δ (0 : Fin 2) ≫ e₁ = stdSimplex.δ (0 : Fin 2) ≫ e₂)
    (hBase : e₁ ≫ p = e₂ ≫ p) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₁)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₂))) := by
  obtain ⟨t, ht₀, ht₁, htp⟩ := exists_triangle_of_isCartesianEdge p h₂ hTgt.symm hBase.symm
  have hLast : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ t) := ht₀.symm ▸ h₂
  have hLong : IsCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ t) := ht₁.symm ▸ h₁
  have hFirst : IsCartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ t) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p t hLast).2 hLong
  let f := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t))
  have hinv : Nonempty f.InvStruct := by
    refine LeanFormalizations.Quasicategories.invStruct_of_cartesian_of_map p f ?_ ?_
    · rw [← isCartesianEdge_iff_shared]
      simpa only [f, Edge.mk'_edge, Equiv.symm_apply_apply] using hFirst
    · refine ⟨(Edge.InvStruct.invStructId
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₁ ≫ p))).ofEq ?_⟩
      rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
        htp, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), stdSimplex_δ_two_comp_σ_zero,
        Category.assoc, stdSimplex.yonedaEquiv_σ_comp]
  have hfIso : IsIso (HomotopyCategory.homMk f) :=
    (isIso_homMk_iff_nonempty_invStruct f).2 hinv
  have hSrcEq : E.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t)) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₁) := by
    have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) := by
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 2) =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 1)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ, Category.assoc, ht₁]
  have hTgtEq : E.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ t)) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e₂) := by
    have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) := by
      change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 2) =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 0)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ, Category.assoc, ht₀]
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hSrcEq.symm) ≪≫
    asIso (HomotopyCategory.homMk f) ≪≫ eqToIso (congrArg HomotopyCategory.mk hTgtEq)⟩

/-- Generic lifting of a `coherentIso`-cylinder along a monomorphism `j : A ⟶ B` and a
categorical fibration `p : E ⟶ S`. -/
private theorem exists_coherentCylinder_lift_over {A B E S : SSet.{u + 1}}
    (j : A ⟶ B) [Mono j] (p : E ⟶ S) (hp : SSet.categoricalFibrations p)
    (top0 : B ⟶ E) (sideA : A ⊗ SSet.coherentIso.{u + 1} ⟶ E)
    (hCompat0 : j ≫ top0 =
      CartesianMonoidalCategory.lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) ≫ sideA)
    (base : B ⊗ SSet.coherentIso.{u + 1} ⟶ S)
    (hBase0 : CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ base =
      top0 ≫ p)
    (hBaseA : (j ▷ SSet.coherentIso.{u + 1}) ≫ base = sideA ≫ p) :
    ∃ L : B ⊗ SSet.coherentIso.{u + 1} ⟶ E,
      CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ L = top0 ∧
      (j ▷ SSet.coherentIso.{u + 1}) ≫ L = sideA ∧
      L ≫ p = base := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j
    SSet.coherentIso.sourceInclusion.{u + 1}
  have hAnod : categoricalAnodyneExtensions sq.ι :=
    categoricalAnodyneExtensions_coherentSource_pushoutProduct sq
  let topMap : B ⊗ (Δ[0] : SSet.{u + 1}) ⟶ E := CartesianMonoidalCategory.fst _ _ ≫ top0
  have hCompat : (j ▷ (Δ[0] : SSet.{u + 1})) ≫ topMap =
      (A ◁ SSet.coherentIso.sourceInclusion.{u + 1}) ≫ sideA := by
    dsimp only [topMap]
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hCompat0]
    have hEq : CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u + 1}) ≫
        CartesianMonoidalCategory.lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) =
        A ◁ SSet.coherentIso.sourceInclusion.{u + 1} := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
    rw [← hEq, Category.assoc]
  let descMap : sq.pt ⟶ E := sq.isPushout.desc topMap sideA hCompat
  have hInl : sq.inl ≫ sq.ι = B ◁ SSet.coherentIso.sourceInclusion.{u + 1} := sq.inl_ι
  have hInr : sq.inr ≫ sq.ι = j ▷ SSet.coherentIso.{u + 1} := sq.inr_ι
  have hSqComm : descMap ≫ p = sq.ι ≫ base := by
    apply sq.isPushout.hom_ext
    · rw [sq.isPushout.inl_desc_assoc, ← Category.assoc, hInl]
      have hEq : B ◁ SSet.coherentIso.sourceInclusion.{u + 1} =
          CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u + 1}) ≫
            CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
      rw [hEq, Category.assoc]
      exact (congrArg (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u + 1}) ≫ ·) hBase0).symm
    · rw [sq.isPushout.inr_desc_assoc, ← Category.assoc, hInr, hBaseA]
  have hLiftProp : HasLiftingProperty sq.ι p := hp sq.ι hAnod
  obtain ⟨l⟩ := (hLiftProp.sq_hasLift ⟨hSqComm⟩).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · have h0 : CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) =
        CartesianMonoidalCategory.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫
          (B ◁ SSet.coherentIso.sourceInclusion.{u + 1}) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
    have hL : (B ◁ SSet.coherentIso.sourceInclusion.{u + 1}) ≫ l.l = topMap := by
      rw [← hInl, Category.assoc, l.fac_left]
      exact sq.isPushout.inl_desc topMap sideA hCompat
    rw [h0, Category.assoc, hL]
    simp [topMap]
  · rw [← hInr, Category.assoc, l.fac_left]
    exact sq.isPushout.inr_desc topMap sideA hCompat

/-- Lifting a `coherentIso`-homotopy in the base along a categorical fibration `p : E ⟶ S`. -/
private theorem exists_coherentCylinder_lift_total {B E S : SSet.{u + 1}}
    (p : E ⟶ S) (hp : SSet.categoricalFibrations p)
    (top0 : B ⟶ E) (base : B ⊗ SSet.coherentIso.{u + 1} ⟶ S)
    (hBase0 : CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ base =
      top0 ≫ p) :
    ∃ L : B ⊗ SSet.coherentIso.{u + 1} ⟶ E,
      CartesianMonoidalCategory.lift (𝟙 B) (SSet.const SSet.coherentIso.x₀) ≫ L = top0 ∧
      L ≫ p = base := by
  let A : SSet.{u + 1} := (⊥ : B.Subcomplex).toSSet
  let j : A ⟶ B := (⊥ : B.Subcomplex).ι
  have hInitA : Limits.IsInitial A := Subcomplex.isInitialBot
  have hInitProd : Limits.IsInitial (A ⊗ SSet.coherentIso.{u + 1}) := by
    refine Limits.IsInitial.ofUniqueHom (fun Y ↦ ?_) (fun Y m ↦ ?_)
    · exact { app d := TypeCat.ofHom fun x ↦ False.elim x.1.property
              naturality _ _ _ := by ext x; exact False.elim x.1.property }
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      exact False.elim x.1.property
  obtain ⟨L, hL0, _, hLp⟩ := exists_coherentCylinder_lift_over j p hp top0 (hInitProd.to E)
    (hInitA.hom_ext _ _) base hBase0 (hInitProd.hom_ext _ _)
  exact ⟨L, hL0, hLp⟩

private theorem small_smallSubcomplex_local (L : SSet.{u + 1}) [FunctorToTypes.Small.{u} L]
    (τ : Cardinal.{u}) : Small.{u} (SmallSubcomplex L τ) := by
  have hSmallSub : Small.{u} L.Subcomplex := by
    let : ∀ n : ℕ, Small.{u} (Set (L _⦋n⦌)) := fun n ↦ by
      let : Small.{u} (L _⦋n⦌) := inferInstance
      exact small_of_injective (f := fun s : Set (L _⦋n⦌) ↦ (equivShrink.{u} (L _⦋n⦌)) '' s)
        (Set.image_injective.2 (equivShrink.{u} (L _⦋n⦌)).injective)
    refine small_of_injective (f := fun (A : L.Subcomplex) (n : ℕ) ↦ A.obj (op ⦋n⦌)) ?_
    intro A B h
    apply CategoryTheory.Subfunctor.ext
    funext ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n => exact congrFun h n
  exact small_of_injective (f := Subtype.val) Subtype.val_injective

private theorem small_nerve_smallSubcomplex_local (L : SSet.{u + 1}) [FunctorToTypes.Small.{u} L]
    (τ : Cardinal.{u}) : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex L τ)) := by
  let : Small.{u} (SmallSubcomplex L τ) := small_smallSubcomplex_local L τ
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (SmallSubcomplex L τ) n)
    refine small_of_injective
      (f := fun (x : ComposableArrows (SmallSubcomplex L τ) n) (i : Fin (n + 1)) ↦ x.obj i) ?_
    intro x y h
    exact ComposableArrows.ext (fun i ↦ congrFun h i) (fun _ _ ↦ Subsingleton.elim _ _)

/-- Evaluating the source or target of `arrowVertexEquiv X v` agrees with `arrowEndpoint X i`. -/
private theorem arrowVertexEquiv_app_zero {X : SSet.{u + 1}}
    (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) (i : Fin 2) :
    (arrowVertexEquiv X v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (arrowEndpoint X i).app (op ⦋0⦌) v := by
  have hEdge : SSet.yonedaEquiv (arrowVertexEquiv X v) = (arrowVertexEdge v).edge :=
    (arrowVertexEdge_edge_eq v).symm
  have hEv : (arrowVertexEquiv X v).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ arrowVertexEquiv X v) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1; apply stdSimplex.obj₀Equiv.injective; fin_cases i <;> rfl
  rw [hEv, stdSimplex.yonedaEquiv_δ_comp, hEdge]
  fin_cases i
  · exact (arrowVertexEdge v).src_eq
  · exact (arrowVertexEdge v).tgt_eq

/-- Pullback square `P` associated to a Cartesian edge `e : Δ[1] ⟶ Fun(Δ[1], X)`. -/
private def cartesianEdgeSquare {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
  (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ uncurry e

private theorem uncurry_horizontalArrowDiagram_eq_local {X : SSet.{u + 1}}
    (P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) :
    uncurry (horizontalArrowDiagram P) = (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ P := by
  rw [← cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom, uncurry_horizontalArrowDiagram,
    SymmetricCategory.symmetry_assoc]

private theorem cartesianEdgeSquare_isPullback {X : SSet.{u + 1}} [X.Quasicategory]
    {e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (he : IsCartesianEdge (arrowEndpoint X 1) e) :
    IsPullbackSquare (cartesianEdgeSquare e) := by
  have hDiag : horizontalArrowDiagram (cartesianEdgeSquare e) = e := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram (cartesianEdgeSquare e)
  rw [← isCartesianEdge_horizontalArrowDiagram_iff, hDiag]
  exact he

private theorem cartesianEdgeSquare_right {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) := by
  have hDiag : horizontalArrowDiagram (cartesianEdgeSquare e) = e := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram (cartesianEdgeSquare e)
  have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      horizontalArrowDiagram (cartesianEdgeSquare e))) =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e := by
    rw [arrowClassEdge_eq, uncurry_horizontalArrowDiagram_eq_local, ← Category.assoc]
    rfl
  rw [hDiag] at h1
  exact h1.symm

private theorem cartesianEdgeSquare_left {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) := by
  have hDiag : horizontalArrowDiagram (cartesianEdgeSquare e) = e := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram (cartesianEdgeSquare e)
  have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
      horizontalArrowDiagram (cartesianEdgeSquare e))) =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ cartesianEdgeSquare e := by
    rw [arrowClassEdge_eq, uncurry_horizontalArrowDiagram_eq_local, ← Category.assoc]
    rfl
  rw [hDiag] at h1
  exact h1.symm

private theorem cartesianEdgeSquare_bottom {X : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    SSet.ι₁ ≫ cartesianEdgeSquare e = e ≫ arrowEndpoint X 1 := by
  dsimp only [cartesianEdgeSquare]
  rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
  have h := LeanFormalizations.Quasicategories.curry_arrowEndpoint (1 : Fin 2) (uncurry e)
  rw [curry_uncurry] at h
  exact h.symm

private theorem rightConeLeg_δ_one {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k =
      SSet.const k ≫ simplicialRightConeDiagram.app K := by
  dsimp only [rightConeLeg]
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    have hδ : stdSimplex.δ (1 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
      congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    exact hδ.trans (simplicialJoinStdIso_inl 0 0).symm
  rw [h1, simplicialJoinInl_naturality]
  rfl

private theorem rightConeLeg_δ_zero {K : SSet.{u + 1}} (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg k = simplicialRightConePoint.app K := by
  dsimp only [rightConeLeg]
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    apply (Iso.comp_inv_eq _).2
    have hδ : stdSimplex.δ (0 : Fin 2) =
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
      congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    exact hδ.trans (simplicialJoinStdIso_inr 0 0).symm
  rw [h1, simplicialJoinInr_naturality, Category.id_comp]
  rfl

private theorem isKappaCompactObject_source_of_rel {X : SSet.{u + 1}} [X.Quasicategory]
    {τ : Cardinal.{u}} {f : (Δ[1] : SSet.{u + 1}) ⟶ X}
    (hf : IsRelativelyKappaCompact.{u + 1, u, u} τ f)
    (ht : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let e : X.Edge (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (SSet.yonedaEquiv f)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const])
  have hf' : SSet.yonedaEquiv.symm e.edge = f := Equiv.symm_apply_apply SSet.yonedaEquiv f
  exact IsRelativelyKappaCompact.isKappaCompactObject_source (hf'.symm ▸ hf) ht

private theorem simplicialRightConePoint_naturality {A B : SSet.{u + 1}} (f : A ⟶ B) :
    simplicialRightConePoint.app A ≫ simplicialRightConeFunctor.map f =
      simplicialRightConePoint.app B :=
  (simplicialJoinInr_naturality f (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)

private def evalZeroIso (X : SSet.{u + 1}) : (ihom (Δ[0] : SSet.{u + 1})).obj X ≅ X where
  hom := LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    (Δ[0] : SSet.{u + 1}) X (stdSimplex.obj₀Equiv.symm 0)
  inv := curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) X)
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have hId : uncurry (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj X)) =
        (ihom.ev (Δ[0] : SSet.{u + 1})).app X := by
      rw [uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [hId]
    unfold LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    rw [CartesianMonoidalCategory.whiskerLeft_snd]
    have hLift : CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) _ ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj X)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [← Category.assoc, hLift, Category.id_comp]
  inv_hom_id := by
    unfold LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    have h1 : curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) X) ≫
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj X)) =
        CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫
          ((Δ[0] : SSet.{u + 1}) ◁ curry (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) X)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, ← uncurry_eq, uncurry_curry]
    exact CartesianMonoidalCategory.lift_snd _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every isomorphism `mk x ≅ mk y` in `X.HomotopyCategory` is witnessed by a map
`coherentIso ⟶ X` sending `x₀ ↦ x` and `x₁ ↦ y`. -/
private theorem exists_coherentIso_of_iso {X : SSet.{u + 1}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ H : SSet.coherentIso.{u + 1} ⟶ X,
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ H =
        SSet.const x ∧
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ H =
        SSet.const y := by
  have hHom : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) (SSet.const y) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    let ev0 := (evalZeroIso X).hom
    have hev : SimplicialMap.IsCategoricalEquivalence ev0 :=
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso (evalZeroIso X).hom)
    let : (SSet.mapHomotopyCategory ev0).IsEquivalence := hev.isEquivalence_mapHomotopyCategory
    have hEval (z : X _⦋0⦌) :
        (SSet.mapHomotopyCategory ev0).obj
          (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) X
            (SSet.const z))) = HomotopyCategory.mk z :=
      congrArg HomotopyCategory.mk ((evaluation_point_vertex (SSet.const z)).trans
        (SSet.yonedaEquiv_const z))
    exact ⟨(SSet.mapHomotopyCategory ev0).preimageIso
      (eqToIso (hEval x) ≪≫ e ≪≫ eqToIso (hEval y).symm)⟩
  obtain ⟨H0, hH0, hH1⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom)
  refine ⟨CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H0, ?_, ?_⟩
  · rw [← Category.assoc]
    have h0 : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u + 1})
          (𝟙 _) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [h0, hH0]
  · rw [← Category.assoc]
    have h1 : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫
        CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u + 1})
          (𝟙 _) =
        CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp
    rw [h1, hH1]

private def coproductDegreeIso {I : Type (u + 1)} (K : I → SSet.{u + 1}) (d : SimplexCategoryᵒᵖ) :
    (∐ K).obj d ≅ (Σ i : I, (K i).obj d) :=
  (PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d) K) ≪≫
    Types.coproductIso.{u + 1, u + 1} _

private theorem coproductDegreeIso_ι {I : Type (u + 1)} (K : I → SSet.{u + 1})
    (d : SimplexCategoryᵒᵖ) (i : I) (a : (K i).obj d) :
    (coproductDegreeIso K d).hom ((Sigma.ι K i).app d a) = ⟨i, a⟩ := by
  let F := (evaluation SimplexCategoryᵒᵖ (Type (u + 1))).obj d
  have h : F.map (Sigma.ι K i) ≫ (PreservesCoproduct.iso F K).hom =
      Sigma.ι (fun j ↦ F.obj (K j)) i := by
    rw [← cancel_mono (PreservesCoproduct.iso F K).inv, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom]
    simp
  change ((F.map (Sigma.ι K i) ≫ (PreservesCoproduct.iso F K).hom ≫
    (Types.coproductIso.{u + 1, u + 1} _).hom) a) = _
  rw [← Category.assoc, h, Types.coproductIso_ι_comp_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Helper: decompose a `u`-small colimit cone `q : L▷ ⟶ X` over the `τ`-filtered poset
`SmallSubcomplex L τ`. -/
private theorem exists_smallSubcomplexCone_of_colimit
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (q : simplicialRightCone L ⟶ X) (hq : IsColimitDiagram q) :
    let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)
    ∃ (r : DiagramDecomposition.decompositionSSet F ⟶ X)
      (qDecomp : simplicialRightCone (DiagramDecomposition.decompositionSSet F) ⟶ X),
      DiagramDecomposition.prefixInclusion F ≫ r = simplicialRightConeDiagram.app L ≫ q ∧
      simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F) ≫ qDecomp = r ∧
      (∀ A : SmallSubcomplex L τ, IsColimitDiagram (DiagramDecomposition.coneMap F A ≫ r)) ∧
      simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F) ≫ qDecomp = q ∧
      IsColimitDiagram (simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp) := by
  dsimp only
  let p : L ⟶ X := simplicialRightConeDiagram.app L ≫ q
  let P := SmallSubcomplex L τ
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)
  have hStageSmall (A : P) : FunctorToTypes.Small.{u} (F.obj A).left := fun d ↦
    small_of_injective (β := L.obj d) (f := Subtype.val) Subtype.val_injective
  have hStageEx (A : P) : ∃ c : simplicialRightCone (F.obj A).left ⟶ X,
      simplicialRightConeDiagram.app (F.obj A).left ≫ c = (F.obj A).hom ≫ p ∧ IsColimitDiagram c :=
    @hColim (F.obj A).left (hStageSmall A) ((F.obj A).hom ≫ p)
  choose stage hstageBase hstageColim using hStageEx
  obtain ⟨r, hrPrefix, hrCones⟩ :=
    DiagramDecomposition.exists_decomposition_extension F p stage hstageBase hstageColim
  have hStageColim (A : P) : IsColimitDiagram (DiagramDecomposition.coneMap F A ≫ r) :=
    hrCones A ▸ hstageColim A
  obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions L hτ
  have hRightAnod : IsRightAnodyne (DiagramDecomposition.nerveInclusion F) :=
    DiagramDecomposition.isRightAnodyne_nerveInclusion F hnd hdeg
  obtain ⟨hPrefTriv, _⟩ := DiagramDecomposition.trivialKanFibrations_colimitComparison
    F p r hrPrefix hStageColim hRightAnod
  let cP : (simplicialUndercategory p) _⦋0⦌ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hcPInit : SimplicialMap.IsHInitial cP :=
    (isInfinityColimit_iff_isHInitial p cP).1
      ((isInfinityColimit_iff_isColimitDiagram p cP).2 (by simpa only [cP, Equiv.apply_symm_apply]))
  obtain ⟨cR, hcR⟩ := trivialKanFibrations_surjective_app hPrefTriv (op ⦋0⦌) cP
  have hCompIff := DiagramDecomposition.isHInitial_colimitComparison_iff
    F p r hrPrefix hStageColim hRightAnod cR
  have hcRInit : SimplicialMap.IsHInitial cR := hCompIff.1.2 (hcR.symm ▸ hcPInit)
  let cNVert := (DiagramDecomposition.nerveUndercategoryRestriction F r).app (op ⦋0⦌) cR
  have hcNInit : SimplicialMap.IsHInitial cNVert := hCompIff.2.1 hcRInit
  let qDecomp : simplicialRightCone (DiagramDecomposition.decompositionSSet F) ⟶ X :=
    (simplicialUndercategoryVertexEquiv r cR).val
  have hqDecomp_prefix : simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F) ≫
      qDecomp = q := by
    have h1 := congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv p v).val) hcR
    rw [DiagramDecomposition.prefixUndercategoryRestriction,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
    dsimp only [cP] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  have hcNColim : IsColimitDiagram
      (simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp) := by
    have h1 : (simplicialUndercategoryVertexEquiv (DiagramDecomposition.nerveInclusion F ≫ r)
        cNVert).val =
        simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp := by
      dsimp only [cNVert]
      rw [DiagramDecomposition.nerveUndercategoryRestriction,
        simplicialUndercategoryVertexEquiv_change, Category.comp_id]; rfl
    rw [← h1]
    exact (isInfinityColimit_iff_isColimitDiagram _ cNVert).1
      ((isInfinityColimit_iff_isHInitial _ cNVert).2 hcNInit)
  exact ⟨r, qDecomp, hrPrefix, (simplicialUndercategoryVertexEquiv r cR).property,
    hStageColim, hqDecomp_prefix, hcNColim⟩

set_option backward.isDefEq.respectTransparency false in
private theorem colimitConeApex_comp_local {K A B : SSet.{u + 1}}
    (c : simplicialRightCone K ⟶ A) (g : A ⟶ B) :
    colimitConeApex (c ≫ g) = g.app (op ⦋0⦌) (colimitConeApex c) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c ≫ g) =
    g.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))
  rw [← Category.assoc, SSet.yonedaEquiv_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Helper: once the small-subcomplex decomposition cone `qDecomp` and its Cartesian pullback `Γ`
are supplied as opaque parameters, apply HTT Lemma 6.1.6.5 and HTT Corollary 5.3.4.15 to deduce
relative `τ`-compactness of the apex arrow. -/
private theorem isRelativelyKappaCompact_of_decompositionCone
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hPull : IsPullbackClosedCompactObjects X τ)
    (β : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hβCart : IsCartesianTransformation β)
    (hBaseRel : ∀ l : L _⦋0⦌, IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X ((simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l)))
    (hBaseTgt : ∀ l : L _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l))
    (r : DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)) ⟶ X)
    (qDecomp : simplicialRightCone (DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ⟶ X)
    (hqDecomp_base : simplicialRightConeDiagram.app _ ≫ qDecomp = r)
    (hStageColim : ∀ A : SmallSubcomplex L τ,
      IsColimitDiagram (DiagramDecomposition.coneMap
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)) A ≫ r))
    (hqDecomp_prefix : simplicialRightConeFunctor.map
      (DiagramDecomposition.prefixInclusion
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ≫ qDecomp =
      β ≫ arrowEndpoint X 1)
    (hcNColim : IsColimitDiagram (simplicialRightConeFunctor.map
      (DiagramDecomposition.nerveInclusion
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ≫ qDecomp))
    (Γ : simplicialRightCone (DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hΓCart : IsCartesianTransformation Γ)
    (hΓTgt : Γ ≫ arrowEndpoint X 1 = qDecomp)
    (hΓApex : simplicialRightConePoint.app _ ≫ Γ = simplicialRightConePoint.app L ≫ β) :
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex L))) := by
  let P := SmallSubcomplex L τ
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)
  let : FunctorToTypes.Small.{u} (nerve P) := small_nerve_smallSubcomplex_local L τ
  have hFiltP : IsKappaFiltered (nerve P) τ := SmallSubcomplex.isKappaFiltered_nerve hτ
  have hStageSmall (A : P) : FunctorToTypes.Small.{u} (F.obj A).left := fun d ↦
    small_of_injective (β := L.obj d) (f := Subtype.val) Subtype.val_injective
  let cN : simplicialRightCone (nerve P) ⟶ X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp
  let fPt : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConePoint.app L ≫ β
  let f : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex L))
  have hfEq : arrowVertexEquiv X (SSet.yonedaEquiv fPt) = f := by
    dsimp only [fPt, f]; rw [SSet.yonedaEquiv_comp]; rfl
  have hqDecomp_apex : simplicialRightConePoint.app (DiagramDecomposition.decompositionSSet F) ≫
      qDecomp = simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    rw [← simplicialRightConePoint_naturality (DiagramDecomposition.prefixInclusion F),
      Category.assoc, hqDecomp_prefix]
  have hcN_apex : simplicialRightConePoint.app (nerve P) ≫ cN =
      simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    dsimp only [cN]
    rw [← Category.assoc, simplicialRightConePoint_naturality, hqDecomp_apex]
  have hfTgt : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialRightConePoint.app (nerve P) ≫ cN := by
    rw [hcN_apex]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, ← arrowVertexEdge_edge_eq, (arrowVertexEdge _).tgt_eq,
      SSet.yonedaEquiv_comp]
    rfl
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv L).1
  have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let γ : simplicialRightCone (nerve P) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ Γ
  have hγCart : IsCartesianTransformation γ :=
    hΓCart.precomp (simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F))
  have hγTgt : γ ≫ arrowEndpoint X 1 = cN := by dsimp only [γ, cN]; rw [Category.assoc, hΓTgt]
  have hγApex : simplicialRightConePoint.app (nerve P) ≫ γ = fPt := by
    dsimp only [γ]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΓApex]
  let ΓL : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F) ≫ Γ
  have hΓLCart : IsCartesianTransformation ΓL :=
    hΓCart.precomp (simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F))
  have hΓLTgt : ΓL ≫ arrowEndpoint X 1 = β ≫ arrowEndpoint X 1 := by
    dsimp only [ΓL]; rw [Category.assoc, hΓTgt, hqDecomp_prefix]
  have hΓLApex : simplicialRightConePoint.app L ≫ ΓL = fPt := by
    dsimp only [ΓL]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΓApex]
  have hΓLSrcCompact (l : L _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l) := by
    have h1 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg l ≫ ΓL) :=
      (isCartesianTransformation_iff_cartesianEdges ΓL).1 hΓLCart (rightConeLeg l)
    have h2 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg l ≫ β) :=
      (isCartesianTransformation_iff_cartesianEdges β).1 hβCart (rightConeLeg l)
    have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg l ≫ ΓL =
        stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg l ≫ β := by
      rw [← Category.assoc, rightConeLeg_δ_zero, hΓLApex, ← Category.assoc, rightConeLeg_δ_zero]
    have hBaseEq : (rightConeLeg l ≫ ΓL) ≫ arrowEndpoint X 1 =
        (rightConeLeg l ≫ β) ≫ arrowEndpoint X 1 := by
      rw [Category.assoc, hΓLTgt, Category.assoc]
    obtain ⟨eArrow⟩ := nonempty_iso_source_of_two_cartesianEdges h1 h2 hTgtEq hBaseEq
    have hSrcIso := (mapHomotopyCategory (arrowEndpoint X 0)).mapIso eArrow
    have hSrcBeta : IsKappaCompactObject.{u + 1, u, u} τ
        ((arrowEndpoint X 0).app (op ⦋0⦌)
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ β))) := by
      have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ β) =
          (simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l := by
        rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
          SSet.yonedaEquiv_const]; rfl
      rw [hv, ← arrowVertexEquiv_app_zero]
      exact isKappaCompactObject_source_of_rel (hBaseRel l)
        (by rw [arrowVertexEquiv_app_zero]; exact hBaseTgt l)
    have hSrcGamma : (arrowEndpoint X 0).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ ΓL)) =
        (simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    exact hSrcGamma ▸ hSrcBeta.of_iso hSrcIso.symm
  have hColτ : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ :=
    ⟨inferInstance, hτ, fun {_} _ _ d ↦ hColim d⟩
  let R (k : (nerve P) _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
    cartesianEdgeSquare (rightConeLeg k ≫ γ)
  have hR (k : (nerve P) _⦋0⦌) : IsPullbackSquare (R k) :=
    cartesianEdgeSquare_isPullback
      ((isCartesianTransformation_iff_cartesianEdges γ).1 hγCart (rightConeLeg k))
  have hRight (k : (nerve P) _⦋0⦌) : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ R k = f := by
    dsimp only [R]
    rw [cartesianEdgeSquare_right, ← Category.assoc, rightConeLeg_δ_zero, hγApex, hfEq]
  have hBase (k : (nerve P) _⦋0⦌) :
      SSet.ι₁ ≫ R k =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ cN := by
    dsimp only [R]
    rw [cartesianEdgeSquare_bottom, Category.assoc, hγTgt]
    change ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k)) ≫ cN = _
    exact Category.assoc _ _ _
  have hCompact (k : (nerve P) _⦋0⦌) :
      IsRelativelyKappaCompact.{u + 1, u, u} τ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ R k) := by
    dsimp only [R]
    rw [cartesianEdgeSquare_left]
    let A : P := nerveEquiv k
    let δA : simplicialRightCone (F.obj A).left ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      DiagramDecomposition.coneMap F A ≫
        simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F) ≫ Γ
    have hδACart : IsCartesianTransformation δA :=
      hΓCart.precomp (DiagramDecomposition.coneMap F A ≫
        simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F))
    have hδATgt : δA ≫ arrowEndpoint X 1 = DiagramDecomposition.coneMap F A ≫ r := by
      dsimp only [δA]
      rw [Category.assoc, Category.assoc, hΓTgt, hqDecomp_base]
    have hδATgtColim : IsColimitDiagram (δA ≫ arrowEndpoint X 1) := hδATgt.symm ▸ hStageColim A
    have hδASrcColim : IsColimitDiagram (δA ≫ arrowEndpoint X 0) := by
      let : FunctorToTypes.Small.{u} (F.obj A).left := hStageSmall A
      have hColimA : ∀ d : (F.obj A).left ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
        obtain ⟨c, hcb, hcc⟩ := hColim d
        exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcb⟩,
          by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
      exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColimA).1
        (hUniv (F.obj A).left) δA hδACart hδATgtColim
    have hδABase : simplicialRightConeDiagram.app (F.obj A).left ≫ δA =
        (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ ΓL := by
      dsimp only [δA, ΓL]
      rw [← Category.assoc, DiagramDecomposition.simplicialRightConeDiagram_coneMap F A,
        Category.assoc, ← simplicialRightConeDiagram.naturality_assoc]
      rfl
    have hAProp : HasCardinalLT (F.obj A).left.N τ := A.property
    have hδATgtApex : IsKappaCompactObject.{u + 1, u, u} τ
        (colimitConeApex (δA ≫ arrowEndpoint X 1)) := by
      refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hAProp
        (δA ≫ arrowEndpoint X 1) hδATgtColim fun l ↦ ?_
      have hVal : (simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 1).app
          (op ⦋0⦌) l =
          (simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l.val := by
        have hEq : simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 1 =
            (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1 := by
          rw [← Category.assoc, hδABase, Category.assoc, Category.assoc, hΓLTgt]
        exact congrArg (fun m : (F.obj A).left ⟶ X ↦ m.app (op ⦋0⦌) l) hEq
      rw [hVal]; exact hBaseTgt l.val
    have hδASrcApex : IsKappaCompactObject.{u + 1, u, u} τ
        (colimitConeApex (δA ≫ arrowEndpoint X 0)) := by
      refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hAProp
        (δA ≫ arrowEndpoint X 0) hδASrcColim fun l ↦ ?_
      have hVal : (simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 0).app
          (op ⦋0⦌) l =
          (simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l.val := by
        have hEq : simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 0 =
            (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0 := by
          rw [← Category.assoc, hδABase, Category.assoc, Category.assoc]
        exact congrArg (fun m : (F.obj A).left ⟶ X ↦ m.app (op ⦋0⦌) l) hEq
      rw [hVal]; exact hΓLSrcCompact l.val
    have hVertEq : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k ≫ γ) =
        colimitConeApex δA := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]
      have hNerve : (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) k =
          (DiagramDecomposition.coneMap F A).app (op ⦋0⦌)
            (simplicialRightConeVertex (F.obj A).left) := by
        rw [DiagramDecomposition.coneMap_vertex F A]
        exact congrArg ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl)
      have hRHS : colimitConeApex δA =
          Γ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌)
            ((DiagramDecomposition.coneMap F A).app (op ⦋0⦌)
              (simplicialRightConeVertex (F.obj A).left))) := by
        dsimp only [δA, colimitConeApex]
        rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_comp]
        rfl
      have hLHS : (simplicialRightConeDiagram.app (nerve P) ≫ γ).app (op ⦋0⦌) k =
          Γ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌)
            ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) k)) := by
        dsimp only [γ]
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality]
        rfl
      exact hLHS.trans ((congrArg (fun v ↦ Γ.app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) v)) hNerve).trans hRHS.symm)
    refine isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed hPull _ ?_ ?_
    · rw [arrowVertexEquiv_app_zero, hVertEq, ← colimitConeApex_comp_local]; exact hδASrcApex
    · rw [arrowVertexEquiv_app_zero, hVertEq, ← colimitConeApex_comp_local]; exact hδATgtApex
  exact isRelativelyKappaCompact_of_filteredConePullbacks hFiltP cN hcNColim f hfTgt
    R hR hRight hBase hCompact

set_option backward.isDefEq.respectTransparency false in
/-- **Relative compactness of a Cartesian small colimit with compact targets.**
Suppose `X` admits small colimits, small colimits are universal, `X^τ` is closed under pullbacks,
and `β : L▷ ⟶ Fun(Δ¹, X)` is a Cartesian transformation over a `u`-small colimit diagram whose
base arrows are relatively `τ`-compact and whose base targets are `τ`-compact. Then the apex
arrow of `β` is relatively `τ`-compact. -/
theorem isRelativelyKappaCompact_of_cartesianColimit_compactTargets
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hPull : IsPullbackClosedCompactObjects X τ)
    (β : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hβCart : IsCartesianTransformation β)
    (hβTgt : IsColimitDiagram (β ≫ arrowEndpoint X 1))
    (hBaseRel : ∀ l : L _⦋0⦌, IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X ((simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l)))
    (hBaseTgt : ∀ l : L _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l)) :
    IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex L))) := by
  obtain ⟨r, qDecomp, _, hqDecomp_base, hStageColim, hqDecomp_prefix, hcNColim⟩ :=
    exists_smallSubcomplexCone_of_colimit hColim hτ (β ≫ arrowEndpoint X 1) hβTgt
  have hqDecomp_apex : simplicialRightConePoint.app _ ≫ qDecomp =
      simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    rw [← simplicialRightConePoint_naturality (DiagramDecomposition.prefixInclusion
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))),
      Category.assoc, hqDecomp_prefix]
  obtain ⟨Γ, hΓCart, hΓTgt, hΓApex0⟩ := exists_isCartesianTransformation_of_apex (hUniv L).1 qDecomp
    (simplicialRightConePoint.app L ≫ β)
    (by
      change (simplicialRightConePoint.app L ≫ β) ≫ arrowEndpoint X 1 =
        simplicialRightConePoint.app _ ≫ qDecomp
      rw [hqDecomp_apex]; exact Category.assoc _ _ _)
  exact isRelativelyKappaCompact_of_decompositionCone hColim hUniv hτ hPull β hβCart
    hBaseRel hBaseTgt r qDecomp hqDecomp_base hStageColim hqDecomp_prefix hcNColim
    Γ hΓCart hΓTgt hΓApex0

set_option backward.isDefEq.respectTransparency false in
/-- Compact-source variant of `isRelativelyKappaCompact_of_decompositionCone`: when the apex
target is `τ`-compact, the apex source is `τ`-compact. No pullback stability of compact objects is
used; the apex source is a retract of a stage source
(`isKappaCompactObject_source_of_filteredConePullbacks`). -/
private theorem isKappaCompactObject_apexSource_of_decompositionCone
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (β : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hβCart : IsCartesianTransformation β)
    (hBaseRel : ∀ l : L _⦋0⦌, IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X ((simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l)))
    (hBaseTgt : ∀ l : L _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l))
    (r : DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)) ⟶ X)
    (qDecomp : simplicialRightCone (DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ⟶ X)
    (hqDecomp_base : simplicialRightConeDiagram.app _ ≫ qDecomp = r)
    (hStageColim : ∀ A : SmallSubcomplex L τ,
      IsColimitDiagram (DiagramDecomposition.coneMap
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)) A ≫ r))
    (hqDecomp_prefix : simplicialRightConeFunctor.map
      (DiagramDecomposition.prefixInclusion
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ≫ qDecomp =
      β ≫ arrowEndpoint X 1)
    (hcNColim : IsColimitDiagram (simplicialRightConeFunctor.map
      (DiagramDecomposition.nerveInclusion
        (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ≫ qDecomp))
    (Γ : simplicialRightCone (DiagramDecomposition.decompositionSSet
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hΓCart : IsCartesianTransformation Γ)
    (hΓTgt : Γ ≫ arrowEndpoint X 1 = qDecomp)
    (hΓApex : simplicialRightConePoint.app _ ≫ Γ = simplicialRightConePoint.app L ≫ β)
    (hApexTgt : IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 1).app (op ⦋0⦌) (β.app (op ⦋0⦌) (simplicialRightConeVertex L)))) :
    IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 0).app (op ⦋0⦌) (β.app (op ⦋0⦌) (simplicialRightConeVertex L))) := by
  let P := SmallSubcomplex L τ
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ)
  let : FunctorToTypes.Small.{u} (nerve P) := small_nerve_smallSubcomplex_local L τ
  have hFiltP : IsKappaFiltered (nerve P) τ := SmallSubcomplex.isKappaFiltered_nerve hτ
  have hStageSmall (A : P) : FunctorToTypes.Small.{u} (F.obj A).left := fun d ↦
    small_of_injective (β := L.obj d) (f := Subtype.val) Subtype.val_injective
  let cN : simplicialRightCone (nerve P) ⟶ X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ qDecomp
  let fPt : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConePoint.app L ≫ β
  let f : (Δ[1] : SSet.{u + 1}) ⟶ X :=
    arrowVertexEquiv X (β.app (op ⦋0⦌) (simplicialRightConeVertex L))
  have hfEq : arrowVertexEquiv X (SSet.yonedaEquiv fPt) = f := by
    dsimp only [fPt, f]; rw [SSet.yonedaEquiv_comp]; rfl
  have hqDecomp_apex : simplicialRightConePoint.app (DiagramDecomposition.decompositionSSet F) ≫
      qDecomp = simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    rw [← simplicialRightConePoint_naturality (DiagramDecomposition.prefixInclusion F),
      Category.assoc, hqDecomp_prefix]
  have hcN_apex : simplicialRightConePoint.app (nerve P) ≫ cN =
      simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    dsimp only [cN]
    rw [← Category.assoc, simplicialRightConePoint_naturality, hqDecomp_apex]
  have hfTgt : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialRightConePoint.app (nerve P) ≫ cN := by
    rw [hcN_apex]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, ← arrowVertexEdge_edge_eq, (arrowVertexEdge _).tgt_eq,
      SSet.yonedaEquiv_comp]
    rfl
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv L).1
  have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let γ : simplicialRightCone (nerve P) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F) ≫ Γ
  have hγCart : IsCartesianTransformation γ :=
    hΓCart.precomp (simplicialRightConeFunctor.map (DiagramDecomposition.nerveInclusion F))
  have hγTgt : γ ≫ arrowEndpoint X 1 = cN := by dsimp only [γ, cN]; rw [Category.assoc, hΓTgt]
  have hγApex : simplicialRightConePoint.app (nerve P) ≫ γ = fPt := by
    dsimp only [γ]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΓApex]
  let ΓL : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F) ≫ Γ
  have hΓLCart : IsCartesianTransformation ΓL :=
    hΓCart.precomp (simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F))
  have hΓLTgt : ΓL ≫ arrowEndpoint X 1 = β ≫ arrowEndpoint X 1 := by
    dsimp only [ΓL]; rw [Category.assoc, hΓTgt, hqDecomp_prefix]
  have hΓLApex : simplicialRightConePoint.app L ≫ ΓL = fPt := by
    dsimp only [ΓL]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΓApex]
  have hΓLSrcCompact (l : L _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l) := by
    have h1 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg l ≫ ΓL) :=
      (isCartesianTransformation_iff_cartesianEdges ΓL).1 hΓLCart (rightConeLeg l)
    have h2 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg l ≫ β) :=
      (isCartesianTransformation_iff_cartesianEdges β).1 hβCart (rightConeLeg l)
    have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg l ≫ ΓL =
        stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg l ≫ β := by
      rw [← Category.assoc, rightConeLeg_δ_zero, hΓLApex, ← Category.assoc, rightConeLeg_δ_zero]
    have hBaseEq : (rightConeLeg l ≫ ΓL) ≫ arrowEndpoint X 1 =
        (rightConeLeg l ≫ β) ≫ arrowEndpoint X 1 := by
      rw [Category.assoc, hΓLTgt, Category.assoc]
    obtain ⟨eArrow⟩ := nonempty_iso_source_of_two_cartesianEdges h1 h2 hTgtEq hBaseEq
    have hSrcIso := (mapHomotopyCategory (arrowEndpoint X 0)).mapIso eArrow
    have hSrcBeta : IsKappaCompactObject.{u + 1, u, u} τ
        ((arrowEndpoint X 0).app (op ⦋0⦌)
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ β))) := by
      have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ β) =
          (simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l := by
        rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
          SSet.yonedaEquiv_const]; rfl
      rw [hv, ← arrowVertexEquiv_app_zero]
      exact isKappaCompactObject_source_of_rel (hBaseRel l)
        (by rw [arrowVertexEquiv_app_zero]; exact hBaseTgt l)
    have hSrcGamma : (arrowEndpoint X 0).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg l ≫ ΓL)) =
        (simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    exact hSrcGamma ▸ hSrcBeta.of_iso hSrcIso.symm
  have hColτ : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ :=
    ⟨inferInstance, hτ, fun {_} _ _ d ↦ hColim d⟩
  let R (k : (nerve P) _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X :=
    cartesianEdgeSquare (rightConeLeg k ≫ γ)
  have hR (k : (nerve P) _⦋0⦌) : IsPullbackSquare (R k) :=
    cartesianEdgeSquare_isPullback
      ((isCartesianTransformation_iff_cartesianEdges γ).1 hγCart (rightConeLeg k))
  have hRight (k : (nerve P) _⦋0⦌) : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 1}) ≫ R k = f := by
    dsimp only [R]
    rw [cartesianEdgeSquare_right, ← Category.assoc, rightConeLeg_δ_zero, hγApex, hfEq]
  have hBase (k : (nerve P) _⦋0⦌) :
      SSet.ι₁ ≫ R k =
        (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ cN := by
    dsimp only [R]
    rw [cartesianEdgeSquare_bottom, Category.assoc, hγTgt]
    change ((simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k)) ≫ cN = _
    exact Category.assoc _ _ _
  have hStage (k : (nerve P) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((SSet.ι₀ ≫ R k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have hc : (SSet.ι₀ ≫ R k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1}) ≫ R k).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) := by
      change (R k).app (op ⦋0⦌) ((SSet.ι₀ : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) =
        (R k).app (op ⦋0⦌) ((leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 1})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
      rw [ι₀_app_zero_coord, leftCylinderEndpoint_app_zero_coord]
    rw [hc]
    dsimp only [R]
    rw [cartesianEdgeSquare_left]
    let A : P := nerveEquiv k
    let δA : simplicialRightCone (F.obj A).left ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      DiagramDecomposition.coneMap F A ≫
        simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F) ≫ Γ
    have hδACart : IsCartesianTransformation δA :=
      hΓCart.precomp (DiagramDecomposition.coneMap F A ≫
        simplicialRightConeDiagram.app (DiagramDecomposition.decompositionSSet F))
    have hδATgt : δA ≫ arrowEndpoint X 1 = DiagramDecomposition.coneMap F A ≫ r := by
      dsimp only [δA]
      rw [Category.assoc, Category.assoc, hΓTgt, hqDecomp_base]
    have hδATgtColim : IsColimitDiagram (δA ≫ arrowEndpoint X 1) := hδATgt.symm ▸ hStageColim A
    have hδASrcColim : IsColimitDiagram (δA ≫ arrowEndpoint X 0) := by
      let : FunctorToTypes.Small.{u} (F.obj A).left := hStageSmall A
      have hColimA : ∀ d : (F.obj A).left ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
        obtain ⟨c, hcb, hcc⟩ := hColim d
        exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcb⟩,
          by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
      exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColimA).1
        (hUniv (F.obj A).left) δA hδACart hδATgtColim
    have hδABase : simplicialRightConeDiagram.app (F.obj A).left ≫ δA =
        (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ ΓL := by
      dsimp only [δA, ΓL]
      rw [← Category.assoc, DiagramDecomposition.simplicialRightConeDiagram_coneMap F A,
        Category.assoc, ← simplicialRightConeDiagram.naturality_assoc]
      rfl
    have hAProp : HasCardinalLT (F.obj A).left.N τ := A.property
    have hδATgtApex : IsKappaCompactObject.{u + 1, u, u} τ
        (colimitConeApex (δA ≫ arrowEndpoint X 1)) := by
      refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hAProp
        (δA ≫ arrowEndpoint X 1) hδATgtColim fun l ↦ ?_
      have hVal : (simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 1).app
          (op ⦋0⦌) l =
          (simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l.val := by
        have hEq : simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 1 =
            (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1 := by
          rw [← Category.assoc, hδABase, Category.assoc, Category.assoc, hΓLTgt]
        exact congrArg (fun m : (F.obj A).left ⟶ X ↦ m.app (op ⦋0⦌) l) hEq
      rw [hVal]; exact hBaseTgt l.val
    have hδASrcApex : IsKappaCompactObject.{u + 1, u, u} τ
        (colimitConeApex (δA ≫ arrowEndpoint X 0)) := by
      refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hAProp
        (δA ≫ arrowEndpoint X 0) hδASrcColim fun l ↦ ?_
      have hVal : (simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 0).app
          (op ⦋0⦌) l =
          (simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0).app (op ⦋0⦌) l.val := by
        have hEq : simplicialRightConeDiagram.app (F.obj A).left ≫ δA ≫ arrowEndpoint X 0 =
            (F.obj A).hom ≫ simplicialRightConeDiagram.app L ≫ ΓL ≫ arrowEndpoint X 0 := by
          rw [← Category.assoc, hδABase, Category.assoc, Category.assoc]
        exact congrArg (fun m : (F.obj A).left ⟶ X ↦ m.app (op ⦋0⦌) l) hEq
      rw [hVal]; exact hΓLSrcCompact l.val
    have hVertEq : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k ≫ γ) =
        colimitConeApex δA := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]
      have hNerve : (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) k =
          (DiagramDecomposition.coneMap F A).app (op ⦋0⦌)
            (simplicialRightConeVertex (F.obj A).left) := by
        rw [DiagramDecomposition.coneMap_vertex F A]
        exact congrArg ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl)
      have hRHS : colimitConeApex δA =
          Γ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌)
            ((DiagramDecomposition.coneMap F A).app (op ⦋0⦌)
              (simplicialRightConeVertex (F.obj A).left))) := by
        dsimp only [δA, colimitConeApex]
        rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_comp]
        rfl
      have hLHS : (simplicialRightConeDiagram.app (nerve P) ≫ γ).app (op ⦋0⦌) k =
          Γ.app (op ⦋0⦌) ((simplicialRightConeDiagram.app _).app (op ⦋0⦌)
            ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) k)) := by
        dsimp only [γ]
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality]
        rfl
      exact hLHS.trans ((congrArg (fun v ↦ Γ.app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) v)) hNerve).trans hRHS.symm)
    rw [arrowVertexEquiv_app_zero, hVertEq, ← colimitConeApex_comp_local]; exact hδASrcApex
  have hTarget : IsKappaCompactObject.{u + 1, u, u} τ
      (SSet.yonedaEquiv (simplicialRightConePoint.app (nerve P) ≫ cN)) := by
    rw [hcN_apex, SSet.yonedaEquiv_comp]
    exact hApexTgt
  have h := isKappaCompactObject_source_of_filteredConePullbacks hFiltP cN hcNColim f hfTgt
    R hR hRight hBase hTarget hStage
  rw [← hfEq, arrowVertexEquiv_app_zero] at h
  dsimp only [fPt] at h
  rw [SSet.yonedaEquiv_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- **Compact apex source of a Cartesian small colimit with compact targets.**
Suppose `X` admits small colimits, small colimits are universal, and `β : L▷ ⟶ Fun(Δ¹, X)` is a
Cartesian transformation over a `u`-small colimit diagram whose base arrows are relatively
`τ`-compact with `τ`-compact targets. If the apex target is `τ`-compact, so is the apex source.
No pullback stability of `τ`-compact objects is assumed. -/
theorem isKappaCompactObject_apexSource_of_cartesianColimit_compactTargets
    {X L : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} L]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (β : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hβCart : IsCartesianTransformation β)
    (hβTgt : IsColimitDiagram (β ≫ arrowEndpoint X 1))
    (hBaseRel : ∀ l : L _⦋0⦌, IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X ((simplicialRightConeDiagram.app L ≫ β).app (op ⦋0⦌) l)))
    (hBaseTgt : ∀ l : L _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app L ≫ β ≫ arrowEndpoint X 1).app (op ⦋0⦌) l))
    (hApexTgt : IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 1).app (op ⦋0⦌) (β.app (op ⦋0⦌) (simplicialRightConeVertex L)))) :
    IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 0).app (op ⦋0⦌) (β.app (op ⦋0⦌) (simplicialRightConeVertex L))) := by
  obtain ⟨r, qDecomp, _, hqDecomp_base, hStageColim, hqDecomp_prefix, hcNColim⟩ :=
    exists_smallSubcomplexCone_of_colimit hColim hτ (β ≫ arrowEndpoint X 1) hβTgt
  have hqDecomp_apex : simplicialRightConePoint.app _ ≫ qDecomp =
      simplicialRightConePoint.app L ≫ β ≫ arrowEndpoint X 1 := by
    rw [← simplicialRightConePoint_naturality (DiagramDecomposition.prefixInclusion
      (DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily L τ))),
      Category.assoc, hqDecomp_prefix]
  obtain ⟨Γ, hΓCart, hΓTgt, hΓApex0⟩ := exists_isCartesianTransformation_of_apex (hUniv L).1 qDecomp
    (simplicialRightConePoint.app L ≫ β)
    (by
      change (simplicialRightConePoint.app L ≫ β) ≫ arrowEndpoint X 1 =
        simplicialRightConePoint.app _ ≫ qDecomp
      rw [hqDecomp_apex]; exact Category.assoc _ _ _)
  exact isKappaCompactObject_apexSource_of_decompositionCone hColim hUniv hτ β hβCart
    hBaseRel hBaseTgt r qDecomp hqDecomp_base hStageColim hqDecomp_prefix hcNColim
    Γ hΓCart hΓTgt hΓApex0 hApexTgt

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- **Compact apex source of a Cartesian small coproduct.** In a `κ`-accessible quasicategory
`X` with small colimits and universal small colimits, let `τ ≥ κ` be regular and let `α` be a
Cartesian transformation over a small coproduct diagram of targets whose components are
relatively `τ`-compact. If the coproduct of the targets is `τ`-compact, then so is the coproduct
of the sources. No pullback stability of `τ`-compact objects is assumed. -/
private theorem isKappaCompactObject_apexSource_of_discreteCartesianCone {X : SSet.{u + 1}}
    [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ) (I : Type (u + 1)) [Small.{u} I]
    (α : simplicialRightCone (nerve (Discrete I)) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hαCart : IsCartesianTransformation α) (h₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hRel : ∀ i : I, IsRelativelyKappaCompact.{u + 1, u, u} τ (arrowVertexEquiv X
      ((simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) (nerveVertex (Discrete.mk i)))))
    (hApexTgt : IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 1).app (op ⦋0⦌) (α.app (op ⦋0⦌) (simplicialRightConeVertex _)))) :
    IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 0).app (op ⦋0⦌) (α.app (op ⦋0⦌) (simplicialRightConeVertex _))) := by
  let D := nerve (Discrete I)
  let : Small.{u} (Discrete I) := small_of_injective (f := Discrete.as) (fun _ _ h ↦ Discrete.ext h)
  let : FunctorToTypes.Small.{u} D := fun ⟨d⟩ ↦ by
    induction d using SimplexCategory.rec with
    | _ n =>
      change Small.{u} (ComposableArrows (Discrete I) n)
      refine small_of_injective (f := fun (x : ComposableArrows (Discrete I) n) (j : Fin (n + 1)) ↦
        (x.obj j).as) ?_
      intro x y h
      exact ComposableArrows.ext (fun j ↦ Discrete.ext (congrFun h j))
        (fun _ _ ↦ Subsingleton.elim _ _)
  -- Step 2: Refine each target `Y_i` by a `u`-small colimit of `κ`-compact (hence `τ`-compact) objects.
  obtain ⟨_, B, _, _, gGen, _, hCompGen, hGen⟩ := hAcc
  let q : simplicialRightCone D ⟶ X := α ≫ arrowEndpoint X 1
  let Yi (i : I) : X _⦋0⦌ :=
    (simplicialRightConeDiagram.app D ≫ q).app (op ⦋0⦌) (nerveVertex ⟨i⟩)
  choose K hKSmall _ dK pBar hpBarBase hpBarColim hpBarIso using fun i : I ↦ hGen (Yi i)
  let : ∀ i : I, FunctorToTypes.Small.{u} (K i) := hKSmall
  let p (i : I) : K i ⟶ X := dK i ≫ gGen
  have hCyl (i : I) : ∃ Hi : SSet.coherentIso.{u + 1} ⟶ X,
      (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ Hi =
        SSet.const (Yi i) ∧
      (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ SSet.coherentIso.{u + 1}) ≫ Hi =
        SSet.const (rightConePoint (pBar i)) := by
    obtain ⟨eI⟩ := hpBarIso i
    exact exists_coherentIso_of_iso eI.symm
  choose Hi hHi0 hHi1 using hCyl
  let J := SSet.coherentIso.{u + 1}
  let eCoprod : (∐ fun _ : I ↦ (Δ[0] : SSet.{u + 1})) ⊗ J ≅
      ∐ fun _ : I ↦ ((Δ[0] : SSet.{u + 1}) ⊗ J) :=
    PreservesCoproduct.iso (MonoidalCategory.tensorRight J) (fun _ : I ↦ (Δ[0] : SSet.{u + 1}))
  let H : D ⊗ J ⟶ X :=
    ((discreteNerveIsoCoproduct I).hom ▷ J) ≫ eCoprod.hom ≫
      Sigma.desc (fun i : I ↦ CartesianMonoidalCategory.snd (Δ[0] : SSet.{u + 1}) J ≫ Hi i)
  have hIn (i : I) : (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ▷ J) ≫ eCoprod.hom =
      Sigma.ι (fun _ : I ↦ ((Δ[0] : SSet.{u + 1}) ⊗ J)) i := by
    let F := MonoidalCategory.tensorRight J
    change F.map (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i) ≫
      (PreservesCoproduct.iso F (fun _ : I ↦ (Δ[0] : SSet.{u + 1}))).hom =
      Sigma.ι (fun _ : I ↦ F.obj (Δ[0] : SSet.{u + 1})) i
    rw [← cancel_mono (PreservesCoproduct.iso F (fun _ : I ↦ (Δ[0] : SSet.{u + 1}))).inv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, PreservesCoproduct.inv_hom]
    simp
  have hComm (i : I) (xJ : J _⦋0⦌) :
      discreteNerveVertex I i ≫
        CartesianMonoidalCategory.lift (𝟙 D) (SSet.const xJ) ≫
        ((discreteNerveIsoCoproduct I).hom ▷ J) =
      CartesianMonoidalCategory.lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const xJ) ≫
        (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ▷ J) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp,
        Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp,
        discreteNerveVertex_comp_hom]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, lift_snd, Category.assoc,
        whiskerRight_snd, lift_snd, SSet.comp_const]
  have hH0 : CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₀) ≫ H =
      simplicialRightConeDiagram.app D ≫ q := by
    apply (cancel_epi (discreteNerveIsoCoproduct I).inv).1
    apply Sigma.hom_ext; intro i
    have hι : Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ≫ (discreteNerveIsoCoproduct I).inv =
        discreteNerveVertex I i := discreteNerveIsoCoproduct_inv_comp_ι I i
    rw [← Category.assoc, ← Category.assoc, hι]
    dsimp only [H]
    rw [Category.assoc (discreteNerveVertex I i), ← Category.assoc (lift _ _),
      ← Category.assoc (discreteNerveVertex I i),
      hComm i SSet.coherentIso.x₀, Category.assoc, ← Category.assoc _ eCoprod.hom, hIn i,
      Sigma.ι_comp_desc, ← Category.assoc, lift_snd, hHi0 i,
      ← Category.assoc (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i), hι]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]; rfl
  have hH1 : CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫ H =
      discreteDiagram (fun i ↦ rightConePoint (pBar i)) := by
    apply (cancel_epi (discreteNerveIsoCoproduct I).inv).1
    apply Sigma.hom_ext; intro i
    have hι : Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i ≫ (discreteNerveIsoCoproduct I).inv =
        discreteNerveVertex I i := discreteNerveIsoCoproduct_inv_comp_ι I i
    rw [← Category.assoc, ← Category.assoc, hι]
    dsimp only [H]
    rw [Category.assoc (discreteNerveVertex I i), ← Category.assoc (lift _ _),
      ← Category.assoc (discreteNerveVertex I i),
      hComm i SSet.coherentIso.x₁, Category.assoc, ← Category.assoc _ eCoprod.hom, hIn i,
      Sigma.ι_comp_desc, ← Category.assoc, lift_snd, hHi1 i,
      ← Category.assoc (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u + 1})) i), hι,
      discreteNerveVertex_comp_discreteDiagram]
    exact (SSet.yonedaEquiv_symm_zero _).symm
  -- Extend `H` to a `coherentIso`-cylinder `qH : D▷ ⊗ J ⟶ X` starting at `q`.
  let : Mono (simplicialRightConeDiagram.app D) := mono_rightConeInclusion D
  have hTermX : SSet.categoricalFibrations (terminal.from X) :=
    (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  obtain ⟨qH, hqH0, hqHBase, _⟩ := exists_coherentCylinder_lift_over
    (simplicialRightConeDiagram.app D) (terminal.from X) hTermX q H hH0.symm
    (terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let q' : simplicialRightCone D ⟶ X :=
    CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone D)) (SSet.const SSet.coherentIso.x₁) ≫ qH
  have hq'Hom : AreHomotopic q q' :=
    (areHomotopic_iff_functionSpaceIsoClass_eq q q').2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder qH hqH0 rfl)
  let : X.op.Quasicategory := quasicategory_op
  have hq'Colim : IsColimitDiagram q' := (isLimitDiagram_iff_of_areHomotopic (K := D.op)
    (by
      have h1 := hq'Hom.op
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
          (h1.comp_left (oppositeUnderJoinSimplexIso D ⦋0⦌).inv)))).1
    ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 h₁) |>
      (isColimitDiagram_iff_isLimitDiagram_opposite q').2
  have hq'Base : simplicialRightConeDiagram.app D ≫ q' =
      discreteDiagram (fun i ↦ rightConePoint (pBar i)) := by
    dsimp only [q']
    have hLift : simplicialRightConeDiagram.app D ≫
        CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone D)) (SSet.const SSet.coherentIso.x₁) =
        CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫
          (simplicialRightConeDiagram.app D ▷ J) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, whiskerRight_fst]
        change simplicialRightConeDiagram.app D =
          CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫
            CartesianMonoidalCategory.fst D J ≫ simplicialRightConeDiagram.app D
        rw [lift_fst_assoc, Category.id_comp]
      · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd]
        change simplicialRightConeDiagram.app D ≫ SSet.const SSet.coherentIso.x₁ =
          CartesianMonoidalCategory.lift (𝟙 D) (SSet.const SSet.coherentIso.x₁) ≫
            CartesianMonoidalCategory.snd D J
        rw [lift_snd, SSet.comp_const]
    rw [← Category.assoc, hLift, Category.assoc, hqHBase, hH1]
  -- Lift `qH` along the categorical fibration `arrowEndpoint X 1` starting at `α`.
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv D).1
  have hpCat : SSet.categoricalFibrations (arrowEndpoint X 1) := hp.categoricalFibrations
  obtain ⟨αH, hαH0, hαHTgt⟩ := exists_coherentCylinder_lift_total (arrowEndpoint X 1) hpCat
    α qH hqH0
  let α' : simplicialRightCone D ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    CartesianMonoidalCategory.lift (𝟙 (simplicialRightCone D)) (SSet.const SSet.coherentIso.x₁) ≫ αH
  have hα'Hom : AreHomotopic α α' :=
    (areHomotopic_iff_functionSpaceIsoClass_eq α α').2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder αH hαH0 rfl)
  have hα'Cart : IsCartesianTransformation α' :=
    LocalMorphismClasses.isCartesianTransformation_of_areHomotopic hα'Hom hαCart
  have hα'Tgt : α' ≫ arrowEndpoint X 1 = q' := by
    dsimp only [α', q']; rw [Category.assoc, hαHTgt]
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hα'VertIso (v : (simplicialRightCone D) _⦋0⦌) :
      Nonempty (HomotopyCategory.mk (α.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk (α'.app (op ⦋0⦌) v)) := by
    have hpt := LocalMorphismClasses.homotopyCategoryIso_of_areHomotopic_point
      (hα'Hom.comp_left (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ simplicialRightCone D))
    simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using hpt
  -- Reduce relative `τ`-compactness of the apex of `α` to the apex of `α'`.
  obtain ⟨eApex⟩ := hα'VertIso (simplicialRightConeVertex D)
  have hApexTgt' : IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 1).app (op ⦋0⦌) (α'.app (op ⦋0⦌) (simplicialRightConeVertex D))) :=
    hApexTgt.of_iso ((mapHomotopyCategory (arrowEndpoint X 1)).mapIso eApex)
  suffices hSuff : IsKappaCompactObject.{u + 1, u, u} τ
      ((arrowEndpoint X 0).app (op ⦋0⦌) (α'.app (op ⦋0⦌) (simplicialRightConeVertex D))) from
    hSuff.of_iso ((mapHomotopyCategory (arrowEndpoint X 0)).mapIso eApex).symm
  -- Step 3: Lift `q'` through HTT Proposition 4.4.1.1 (`coproductColimitRightMap pBar`).
  let cQ' : (simplicialUndercategory (discreteDiagram (fun i ↦ rightConePoint (pBar i)))) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv _).symm ⟨q', hq'Base⟩
  have hcQ'Coprod : IsCoproduct (fun i ↦ rightConePoint (pBar i)) cQ' :=
    (isInfinityColimit_iff_isColimitDiagram _ cQ').2 (by simpa only [cQ', Equiv.apply_symm_apply])
  obtain ⟨cSpan, hcSpan⟩ := trivialKanFibrations_surjective_app
    (trivialKanFibrations_coproductColimitRightMap pBar) (op ⦋0⦌) cQ'
  have hcSpanL : IsInfinityColimit (Sigma.desc p)
      ((coproductColimitLeftMap p pBar hpBarBase).app (op ⦋0⦌) cSpan) :=
    (isInfinityColimit_coproductColimitSpan_iff p pBar hpBarBase hpBarColim cSpan).2
      (hcSpan.symm ▸ hcQ'Coprod)
  let M : SSet.{u + 1} := ∐ fun i : I ↦ simplicialJoin (K i) (Δ[0] : SSet.{u + 1})
  let Q : simplicialRightCone M ⟶ X :=
    (simplicialUndercategoryVertexEquiv (Sigma.desc pBar) cSpan).val
  have hQRight : simplicialRightConeFunctor.map
      ((discreteNerveIsoCoproduct I).hom ≫
        Limits.Sigma.map (fun i : I ↦ simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}))) ≫ Q = q' := by
    have h1 := congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv _ v).val) hcSpan
    rw [coproductColimitRightMap, simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
    dsimp only [cQ'] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  let L : SSet.{u + 1} := ∐ fun i : I ↦ K i
  let cL : simplicialRightCone L ⟶ X :=
    simplicialRightConeFunctor.map
      (Limits.Sigma.map (fun i : I ↦ simplicialJoinInl (K i) (Δ[0] : SSet.{u + 1}))) ≫ Q
  have hcLColim : IsColimitDiagram cL := by
    have h1 : (simplicialUndercategoryVertexEquiv (Sigma.desc p)
        ((coproductColimitLeftMap p pBar hpBarBase).app (op ⦋0⦌) cSpan)).val = cL := by
      rw [coproductColimitLeftMap, simplicialUndercategoryVertexEquiv_change, Category.comp_id]; rfl
    rw [← h1]
    exact (isInfinityColimit_iff_isColimitDiagram _ _).1 hcSpanL
  have hQApex : simplicialRightConePoint.app M ≫ Q = simplicialRightConePoint.app D ≫ q' := by
    rw [← simplicialRightConePoint_naturality
      ((discreteNerveIsoCoproduct I).hom ≫
        Limits.Sigma.map (fun i : I ↦ simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}))),
      Category.assoc, hQRight]
  -- Pull `α'(apex)` back ONCE along `Q`.
  let fPt' : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConePoint.app D ≫ α'
  obtain ⟨Θ, hΘCart, hΘTgt, hΘApex0⟩ := exists_isCartesianTransformation_of_apex hp Q fPt'
    (by
      change fPt' ≫ arrowEndpoint X 1 = simplicialRightConePoint.app M ≫ Q
      rw [hQApex, ← hα'Tgt]; exact Category.assoc _ _ _)
  have hΘApex : simplicialRightConePoint.app M ≫ Θ = fPt' := hΘApex0
  -- Restrict `Θ` to `L = ∐_i K i`.
  let βL : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map
      (Limits.Sigma.map (fun i : I ↦ simplicialJoinInl (K i) (Δ[0] : SSet.{u + 1}))) ≫ Θ
  have hβLCart : IsCartesianTransformation βL := hΘCart.precomp _
  have hβLTgt : βL ≫ arrowEndpoint X 1 = cL := by
    dsimp only [βL, cL]; rw [Category.assoc, hΘTgt]
  have hβLApex : βL.app (op ⦋0⦌) (simplicialRightConeVertex L) =
      α'.app (op ⦋0⦌) (simplicialRightConeVertex D) := by
    have h1 : simplicialRightConePoint.app L ≫ βL = fPt' := by
      dsimp only [βL]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΘApex]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h2
    exact h2
  -- Show `FunctorToTypes.Small.{u} L` and vertex surjectivity via `coproductDegreeIso`.
  have hLSmall : FunctorToTypes.Small.{u} L := fun d ↦
    small_of_injective (coproductDegreeIso K d).toEquiv.injective
  have hVertexCases (l : L _⦋0⦌) :
      ∃ (i : I) (k : (K i) _⦋0⦌), (Sigma.ι K i).app (op ⦋0⦌) k = l := by
    let eCop := (coproductDegreeIso K (op ⦋0⦌)).toEquiv
    refine ⟨(eCop l).1, (eCop l).2, eCop.injective ?_⟩
    exact coproductDegreeIso_ι K (op ⦋0⦌) (eCop l).1 (eCop l).2
  -- Also restrict `Θ` to `D` to compare `Θ(nerveVertex i)` with `α'(i)`.
  let ΘD : simplicialRightCone D ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    simplicialRightConeFunctor.map
      ((discreteNerveIsoCoproduct I).hom ≫
        Limits.Sigma.map (fun i : I ↦ simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}))) ≫ Θ
  have hΘDCart : IsCartesianTransformation ΘD := hΘCart.precomp _
  have hΘDTgt : ΘD ≫ arrowEndpoint X 1 = q' := by
    dsimp only [ΘD]; rw [Category.assoc, hΘTgt, hQRight]
  have hΘDApex : simplicialRightConePoint.app D ≫ ΘD = fPt' := by
    dsimp only [ΘD]; rw [← Category.assoc, simplicialRightConePoint_naturality, hΘApex]
  have hΘDRel (i : I) : IsRelativelyKappaCompact.{u + 1, u, u} τ
      (arrowVertexEquiv X
        ((simplicialRightConeDiagram.app D ≫ ΘD).app (op ⦋0⦌) (nerveVertex ⟨i⟩))) := by
    have : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    have h1 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD) :=
      (isCartesianTransformation_iff_cartesianEdges ΘD).1 hΘDCart _
    have h2 : IsCartesianEdge (arrowEndpoint X 1) (rightConeLeg (nerveVertex ⟨i⟩) ≫ α') :=
      (isCartesianTransformation_iff_cartesianEdges α').1 hα'Cart _
    have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD =
        stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ α' := by
      rw [← Category.assoc, rightConeLeg_δ_zero, hΘDApex, ← Category.assoc, rightConeLeg_δ_zero]
    have hBaseEq : (rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD) ≫ arrowEndpoint X 1 =
        (rightConeLeg (nerveVertex ⟨i⟩) ≫ α') ≫ arrowEndpoint X 1 := by
      rw [Category.assoc, hΘDTgt, Category.assoc, hα'Tgt]
    obtain ⟨e1⟩ := nonempty_iso_source_of_two_cartesianEdges h1 h2 hTgtEq hBaseEq
    obtain ⟨e2⟩ := hα'VertIso ((simplicialRightConeDiagram.app D).app (op ⦋0⦌) (nerveVertex ⟨i⟩))
    have hSrc1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ ΘD) =
        (simplicialRightConeDiagram.app D ≫ ΘD).app (op ⦋0⦌) (nerveVertex ⟨i⟩) := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    have hSrc2 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg (nerveVertex ⟨i⟩) ≫ α') =
        (simplicialRightConeDiagram.app D ≫ α').app (op ⦋0⦌) (nerveVertex ⟨i⟩) := by
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    rw [hSrc1, hSrc2] at e1
    exact (LocalMorphismClasses.mem_iff_of_homotopyCategory_iso_of_pullbackStable
      (isPullbackStableArrowClass_relativelyKappaCompactArrows τ) (e2 ≪≫ e1.symm)).1 (hRel i)
  -- Apply Lemma 2a (`isRelativelyKappaCompact_of_cartesianColimit_compactTargets`) to `βL`!
  rw [← hβLApex]
  refine isKappaCompactObject_apexSource_of_cartesianColimit_compactTargets hColim hUniv hτ
    βL hβLCart (hβLTgt.symm ▸ hcLColim) ?_ ?_ (by rw [hβLApex]; exact hApexTgt')
  · intro l
    obtain ⟨i, k, rfl⟩ := hVertexCases l
    let eLeg : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      (rightConeLeg k ≫ Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
        simplicialRightConeDiagram.app M) ≫ Θ
    have heLegCart : IsCartesianEdge (arrowEndpoint X 1) eLeg :=
      (isCartesianTransformation_iff_cartesianEdges Θ).1 hΘCart _
    have heLeg0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eLeg) =
        (simplicialRightConeDiagram.app D ≫ ΘD).app (op ⦋0⦌) (nerveVertex ⟨i⟩) := by
      dsimp only [eLeg, ΘD]
      have hComp : simplicialJoinInr (K i) (Δ[0] : SSet.{u + 1}) ≫
          Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i =
          discreteNerveVertex I i ≫ (discreteNerveIsoCoproduct I).hom ≫
            Limits.Sigma.map (fun j : I ↦ simplicialJoinInr (K j) (Δ[0] : SSet.{u + 1})) := by
        rw [← Category.assoc, discreteNerveVertex_comp_hom, Limits.Sigma.ι_map]
      have hStep : stdSimplex.δ (0 : Fin 2) ≫
          (rightConeLeg k ≫ Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
            simplicialRightConeDiagram.app M) ≫ Θ =
          discreteNerveVertex I i ≫ simplicialRightConeDiagram.app D ≫
            simplicialRightConeFunctor.map
              ((discreteNerveIsoCoproduct I).hom ≫
                Limits.Sigma.map (fun j : I ↦ simplicialJoinInr (K j) (Δ[0] : SSet.{u + 1}))) ≫ Θ := by
        rw [← Category.assoc, ← Category.assoc, rightConeLeg_δ_zero]
        change ((simplicialJoinInr (K i) Δ[0] ≫
            Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i) ≫
          simplicialRightConeDiagram.app M) ≫ Θ = _
        rw [hComp, Category.assoc, Category.assoc, Category.assoc,
          ← simplicialRightConeDiagram.naturality_assoc]
        rfl
      rw [hStep, SSet.yonedaEquiv_comp]; rfl
    have heLeg1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eLeg) =
        (simplicialRightConeDiagram.app L ≫ βL).app (op ⦋0⦌) ((Sigma.ι K i).app (op ⦋0⦌) k) := by
      dsimp only [eLeg, βL]
      have hStep : stdSimplex.δ (1 : Fin 2) ≫
          (rightConeLeg k ≫ Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
            simplicialRightConeDiagram.app M) ≫ Θ =
          SSet.const ((Sigma.ι K i).app (op ⦋0⦌) k) ≫ simplicialRightConeDiagram.app L ≫
            simplicialRightConeFunctor.map
              (Limits.Sigma.map (fun j : I ↦ simplicialJoinInl (K j) (Δ[0] : SSet.{u + 1}))) ≫ Θ := by
        rw [← Category.assoc, ← Category.assoc, rightConeLeg_δ_one]
        change ((SSet.const k ≫ simplicialJoinInl (K i) Δ[0]) ≫
            Sigma.ι (fun j : I ↦ simplicialJoin (K j) (Δ[0] : SSet.{u + 1})) i ≫
            simplicialRightConeDiagram.app M) ≫ Θ = _
        rw [Category.assoc (SSet.const k), ← Category.assoc (simplicialJoinInl (K i) Δ[0]),
          ← Limits.Sigma.ι_map (fun j ↦ simplicialJoinInl (K j) (Δ[0] : SSet.{u + 1})) i,
          Category.assoc, Category.assoc, Category.assoc,
          ← simplicialRightConeDiagram.naturality_assoc, ← Category.assoc (SSet.const k),
          SSet.const_comp]
        rfl
      rw [hStep, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    have hPullStep := isPullbackStableArrowClass_relativelyKappaCompactArrows τ eLeg
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram eLeg).1 heLegCart)
      (heLeg0.symm ▸ hΘDRel i)
    rwa [heLeg1] at hPullStep
  · intro l
    obtain ⟨i, k, rfl⟩ := hVertexCases l
    have hVal : (simplicialRightConeDiagram.app L ≫ βL ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        ((Sigma.ι K i).app (op ⦋0⦌) k) =
        gGen.app (op ⦋0⦌) ((dK i).app (op ⦋0⦌) k) := by
      have hQBase : simplicialRightConeDiagram.app M ≫ Q = Sigma.desc pBar :=
        (simplicialUndercategoryVertexEquiv (Sigma.desc pBar) cSpan).property
      have hBaseL : simplicialRightConeDiagram.app L ≫ cL = Sigma.desc p := by
        dsimp only [cL]
        rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hQBase]
        apply Sigma.hom_ext; intro j
        change (Sigma.ι K j ≫ Limits.Sigma.map (fun j ↦ simplicialJoinInl (K j) (Δ[0] : SSet.{u + 1}))) ≫
            Sigma.desc (fun j ↦ (pBar j : simplicialJoin (K j) (Δ[0] : SSet.{u + 1}) ⟶ X)) =
          Sigma.ι K j ≫ Sigma.desc p
        rw [Limits.Sigma.ι_map, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
        exact hpBarBase j
      have h1 : (Sigma.ι K i ≫ simplicialRightConeDiagram.app L ≫ cL) = p i := by
        rw [hBaseL, Sigma.ι_comp_desc]
      rw [hβLTgt]
      exact congrArg (fun m : K i ⟶ X ↦ m.app (op ⦋0⦌) k) h1
    rw [hVal]
    exact (hCompGen ((dK i).app (op ⦋0⦌) k)).of_le hτ hκτ


set_option backward.isDefEq.respectTransparency false in
/-- **Small coproduct stability of `S_τ` (first clause of HTT Lemma 6.1.3.7(3) in HTT 6.1.6.7).**
In a presentable quasicategory `X` with universal small colimits that is `κ`-accessible, for every
regular cardinal `τ ≥ κ` and every local class `S`, the restricted class
`S_τ = S ∩ relativelyKappaCompactArrows X τ` is stable under `u`-small coproducts. No pullback
stability of `τ`-compact objects is assumed: a test map from a `τ`-compact object into the
coproduct of the targets is pulled back to a coproduct over that test object, whose source is
then `τ`-compact. -/
theorem isStableUnderSmallCoproducts_relativelyKappaCompactLocalClass {X : SSet.{u + 1}}
    [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    LocalMorphismClasses.IsStableUnderSmallCoproducts.{u + 1, u}
      (relativelyKappaCompactLocalClass X S τ) := by
  intro I _ α h₀ h₁ hMem
  let D := nerve (Discrete I)
  let : Small.{u} (Discrete I) := small_of_injective (f := Discrete.as) (fun _ _ h ↦ Discrete.ext h)
  let : FunctorToTypes.Small.{u} D := fun ⟨d⟩ ↦ by
    induction d using SimplexCategory.rec with
    | _ n =>
      change Small.{u} (ComposableArrows (Discrete I) n)
      refine small_of_injective (f := fun (x : ComposableArrows (Discrete I) n) (j : Fin (n + 1)) ↦
        (x.obj j).as) ?_
      intro x y h
      exact ComposableArrows.ext (fun j ↦ Discrete.ext (congrFun h j))
        (fun _ _ ↦ Subsingleton.elim _ _)
  have hBaseS (k : D _⦋0⦌) : arrowVertexEquiv X
      ((simplicialRightConeDiagram.app D ≫ α).app (op ⦋0⦌) k) ∈ S := by
    obtain ⟨⟨i⟩, rfl⟩ := nerveVertex_surjective k
    exact (hMem i).1
  obtain ⟨hαCart, hfS⟩ := hS.2 D α h₀ h₁
    (LocalMorphismClasses.isCartesianTransformation_of_discreteNerve _) hBaseS
  refine ⟨hfS, ?_⟩
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv D).1
  have hColimD : ∀ d : D ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨c, hcb, hcc⟩ := hColim d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcb⟩,
      by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
  refine RelativeCompactCartesianPushout.isRelativelyKappaCompact_apex_of_testPullbacks hp α
    hαCart ?_
  intro βZ γ hβZ hγ hγt hβZt hC hTgt
  have hZColim : IsColimitDiagram (βZ ≫ arrowEndpoint X 1) := by
    rw [hβZt]
    exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColimD).1 (hUniv D) γ hγ
      (hγt ▸ h₁)
  exact isKappaCompactObject_apexSource_of_discreteCartesianCone hColim hAcc hUniv hτ hκτ I βZ hβZ
    hZColim (fun i ↦ hC _ (isPullbackStableArrowClass_relativelyKappaCompactArrows τ) _ (hMem i).2)
    hTgt

/-! ### Section 3: Essential smallness of restricted slices -/

/-- A simplicial map into `C` lifts to `fullSubcategory C P` iff all of its vertices lie in `P`. -/
private def lift_fullSubcategory_of_vertices {A C : SSet.{u + 1}}
    (P : ObjectProperty C.HomotopyCategory) (g : A ⟶ C)
    (hg : ∀ a : A _⦋0⦌, P (HomotopyCategory.mk (g.app (op ⦋0⦌) a))) :
    A ⟶ (fullSubcategory C P).toSSet :=
  SSet.Subcomplex.lift g (by
    rintro ⟨d⟩ _ ⟨a, rfl⟩
    rw [mem_fullSubcategory_obj]
    intro v
    have hnat : C.map v.op (g.app (op d) a) = g.app (op ⦋0⦌) (A.map v.op a) :=
      (NatTrans.naturality_apply g v.op a).symm
    rw [hnat]
    exact hg (A.map v.op a))

/-- A full subcategory of a locally `u`-small quasicategory is locally `u`-small. -/
private theorem isLocallySmallQuasicategory_fullSubcategory {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u} C) (P : ObjectProperty C.HomotopyCategory) :
    IsLocallySmallQuasicategory.{u} (fullSubcategory C P).toSSet := by
  intro x y
  let f := (fullSubcategory C P).ι
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
  have hNat := rightMappingSpaceIso_naturality f x y
  have : IsIso (rightMappingSpaceMap f x y ≫ (rightMappingSpaceIso _ _).hom) :=
    hNat.symm ▸ IsIso.comp_isIso
  have : IsIso (rightMappingSpaceMap f x y) :=
    IsIso.of_isIso_comp_right (rightMappingSpaceMap f x y) (rightMappingSpaceIso _ _).hom
  obtain ⟨K, hKs, hKk, m, hm⟩ := hC x.val y.val
  exact ⟨K, hKs, hKk, m ≫ (asIso (rightMappingSpaceMap f x y)).inv,
    simplicialGeometricWeakEquivalences.comp_mem _ _ hm
      (simplicialGeometricWeakEquivalences.of_isIso (asIso (rightMappingSpaceMap f x y)).inv)⟩

/-- The set of simplicial maps between two degreewise `u`-small simplicial sets is `u`-small. -/
private theorem small_sset_hom_local {A B : SSet.{u + 1}}
    (hA : FunctorToTypes.Small.{u} A) (hB : FunctorToTypes.Small.{u} B) :
    Small.{u} (A ⟶ B) := by
  let (n : ℕ) : Small.{u} (A _⦋n⦌) := hA (op ⦋n⦌)
  let (n : ℕ) : Small.{u} (B _⦋n⦌) := hB (op ⦋n⦌)
  refine small_of_injective (β := ∀ n : ℕ, A _⦋n⦌ → B _⦋n⦌) (f := fun g n ↦ g.app (op ⦋n⦌)) ?_
  intro g₁ g₂ h
  ext d a
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n => exact congrFun (congrFun h n) a

/-- Internal hom between degreewise `u`-small simplicial sets is degreewise `u`-small. -/
private theorem small_ihom_local {A B : SSet.{u + 1}}
    (hA : FunctorToTypes.Small.{u} A) (hB : FunctorToTypes.Small.{u} B) :
    FunctorToTypes.Small.{u} ((ihom A).obj B) := by
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    have hTen : FunctorToTypes.Small.{u} (A ⊗ (Δ[n] : SSet.{u + 1})) := by
      intro m
      let : Small.{u} (A.obj m) := hA m
      let : Finite ((Δ[n] : SSet.{u + 1}).obj m) :=
        Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
      exact inferInstanceAs (Small.{u} (A.obj m × (Δ[n] : SSet.{u + 1}).obj m))
    have : Small.{u} (A ⊗ (Δ[n] : SSet.{u + 1}) ⟶ B) := small_sset_hom_local hTen hB
    exact small_of_injective
      (f := fun s : ((ihom A).obj B) _⦋n⦌ ↦ uncurry (SSet.yonedaEquiv.symm s))
      (fun a b h ↦ SSet.yonedaEquiv.symm.injective (uncurry_injective h))

/-- Two maps linked by a coherent-interval cylinder `K ⊗ coherentIso ⟶ C` are homotopic. -/
private theorem areHomotopic_of_coherentCylinder_local {K C : SSet.{u + 1}} [C.Quasicategory]
    {f g : K ⟶ C} (H : K ⊗ SSet.coherentIso.{u + 1} ⟶ C)
    (h₀ : lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H = g) :
    AreHomotopic f g :=
  (areHomotopic_iff_areLeftHomotopic f g).2 ⟨coherentIsoCylinder K, H, h₀, h₁⟩

/-- The 1-simplex of a constant map `const b₀ : Δ[1] ⟶ B` is the degenerate identity edge at `b₀`. -/
private theorem yonedaEquiv_const_one {B : SSet.{u + 1}} (b₀ : B _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const b₀ : (Δ[1] : SSet.{u + 1}) ⟶ B) = (Edge.id b₀).edge := by
  have h : (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 : ⦋1⦌ ⟶ ⦋0⦌) = SimplexCategory.σ 0 := by
    ext i; fin_cases i <;> rfl
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ B.map f.op b₀) h

/-- Two edges with the same underlying 1-simplex have equal homotopy-category morphisms up to
endpoint `eqToHom` coercions. -/
private theorem homMk_eq_of_edge_eq {B : SSet.{u + 1}} [B.Quasicategory]
    {x₁ y₁ x₂ y₂ : B _⦋0⦌} (e₁ : B.Edge x₁ y₁) (e₂ : B.Edge x₂ y₂)
    (he : e₁.edge = e₂.edge) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    HomotopyCategory.homMk e₁ =
      eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk e₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst hx; subst hy
  have : e₁ = e₂ := Edge.ext he
  subst this; simp

/-- A `π`-Cartesian edge lying strictly in the fiber over `b₀` that is an equivalence in the
ambient quasicategory `F` admits a left inverse in the strict fiber `pullback π (const b₀)`. -/
private theorem exists_left_inv_in_strictFiber {F B : SSet.{u + 1}}
    [F.Quasicategory] [B.Quasicategory] {π : F ⟶ B} (hp : IsCartesianFibration π)
    (b₀ : B _⦋0⦌) {a b : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)) _⦋0⦌}
    (eFib : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)).Edge a b)
    (hIso : IsIso (HomotopyCategory.homMk
      (eFib.map (pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B))))) :
    ∃ gFib : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)).Edge b a,
      HomotopyCategory.homMk gFib ≫ HomotopyCategory.homMk eFib = 𝟙 (HomotopyCategory.mk b) ∧
      IsIso (HomotopyCategory.homMk
        (gFib.map (pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)))) := by
  have : InnerFibration π := hp.innerFibration
  let fst := pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B))
  let eF : (Δ[1] : SSet.{u + 1}) ⟶ F := SSet.yonedaEquiv.symm (eFib.map fst).edge
  have heFCart : IsCartesianEdge π eF := by
    rw [isCartesianEdge_iff_shared]
    apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct π eF
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIso
    exact ⟨inv.ofEq (by simp [eF, fst])⟩
  have heFBase : eF ≫ π = SSet.const b₀ := by
    have h1 : eF = SSet.yonedaEquiv.symm eFib.edge ≫ fst := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [h1, Category.assoc, pullback.condition, ← Category.assoc]
    have hTerm : SSet.yonedaEquiv.symm eFib.edge ≫
        pullback.snd π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) =
        stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm]; rfl
  let bF : F _⦋0⦌ := fst.app (op ⦋0⦌) b
  have hbF : stdSimplex.δ (0 : Fin 2) ≫ eF = SSet.const bF := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact (eFib.map fst).tgt_eq
  have hidBase : (SSet.const bF : (Δ[1] : SSet.{u + 1}) ⟶ F) ≫ π = SSet.const b₀ := by
    rw [SSet.const_comp]
    congr 1
    have h := congrArg (fun m : pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) ⟶ B ↦
      m.app (op ⦋0⦌) b) pullback.condition
    simpa [fst, bF] using h
  obtain ⟨τ, hτ0, hτ1, hτBase⟩ := exists_triangle_of_isCartesianEdge π heFCart
    (e := SSet.const bF) (by rw [hbF, SSet.comp_const]) (by rw [heFBase, hidBase])
  have hτBase' : τ ≫ π = stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) := by
    rw [hτBase, hidBase, SSet.comp_const]; rfl
  let τFib : (Δ[2] : SSet.{u + 1}) ⟶ pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) :=
    pullback.lift τ (stdSimplex.isTerminalObj₀.from _) hτBase'
  have hτFib_fst : τFib ≫ fst = τ := pullback.lift_fst _ _ _
  have hLiftExt {n : ℕ} {u v : (Δ[n] : SSet.{u + 1}) ⟶ pullback π (SSet.const b₀)}
      (h : u ≫ fst = v ≫ fst) : u = v := by
    apply pullback.hom_ext h
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hτFib0 : stdSimplex.δ (0 : Fin 3) ≫ τFib = SSet.yonedaEquiv.symm eFib.edge := by
    apply hLiftExt
    rw [Category.assoc, hτFib_fst, hτ0]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  have hτFib1 : stdSimplex.δ (1 : Fin 3) ≫ τFib = SSet.const b := by
    apply hLiftExt
    rw [Category.assoc, hτFib_fst, hτ1, SSet.const_comp]
  let gEdge : (pullback π (SSet.const b₀)) _⦋1⦌ := SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τFib)
  have hgSrc : (pullback π (SSet.const b₀)).δ 1 gEdge = b := by
    dsimp only [gEdge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hδ : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 2) =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 1)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
    rw [hδ, Category.assoc, hτFib1, SSet.comp_const, SSet.yonedaEquiv_const]
  have hgTgt : (pullback π (SSet.const b₀)).δ 0 gEdge = a := by
    dsimp only [gEdge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 2) =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 0)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
    rw [hδ, Category.assoc, hτFib0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact eFib.src_eq
  let gFib : (pullback π (SSet.const b₀)).Edge b a := Edge.mk gEdge hgSrc hgTgt
  have hComp : HomotopyCategory.homMk gFib ≫ HomotopyCategory.homMk eFib =
      𝟙 (HomotopyCategory.mk b) := by
    have hd2 : (pullback π (SSet.const b₀)).δ (2 : Fin 3) (SSet.yonedaEquiv τFib) = gFib.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
    have hd0 : (pullback π (SSet.const b₀)).δ (0 : Fin 3) (SSet.yonedaEquiv τFib) = eFib.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hτFib0, Equiv.apply_symm_apply]
    have hd1 : (pullback π (SSet.const b₀)).δ (1 : Fin 3) (SSet.yonedaEquiv τFib) =
        (Edge.id b).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hτFib1, yonedaEquiv_const_one]
    exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv τFib) hd2 hd0 hd1)).trans
      (HomotopyCategory.homMk_id b)
  refine ⟨gFib, hComp, ?_⟩
  have hMapComp : HomotopyCategory.homMk (gFib.map fst) ≫ HomotopyCategory.homMk (eFib.map fst) =
      𝟙 (HomotopyCategory.mk (fst.app (op ⦋0⦌) b)) := by
    have h1 := congrArg (mapHomotopyCategory fst).map hComp
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1
    exact h1
  have hEq : HomotopyCategory.homMk (gFib.map fst) =
      inv (HomotopyCategory.homMk (eFib.map fst)) := by
    rw [← Category.comp_id (HomotopyCategory.homMk (gFib.map fst)),
      ← IsIso.hom_inv_id (HomotopyCategory.homMk (eFib.map fst)), ← Category.assoc, hMapComp,
      Category.id_comp]
  rw [hEq]; infer_instance

/-- For a Cartesian fibration `π : F ⟶ B` between quasicategories, an isomorphism in
`F.HomotopyCategory` between two vertices in the strict fiber over `b₀` whose projection to
`B.HomotopyCategory` is the identity induces an isomorphism in the strict fiber's homotopy
category. -/
private theorem exists_strictFiber_iso_of_proj_id {F B : SSet.{u + 1}}
    [F.Quasicategory] [B.Quasicategory] {π : F ⟶ B} (hp : IsCartesianFibration π)
    (b₀ : B _⦋0⦌) (a b : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)) _⦋0⦌)
    (u : HomotopyCategory.mk
        ((pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)).app (op ⦋0⦌) a) ≅
      HomotopyCategory.mk
        ((pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)).app (op ⦋0⦌) b))
    (hu : (mapHomotopyCategory π).map u.hom =
      eqToHom (congrArg HomotopyCategory.mk (by
        have ha := congrArg (fun m : pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) ⟶ B ↦
          m.app (op ⦋0⦌) a) pullback.condition
        have hb := congrArg (fun m : pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) ⟶ B ↦
          m.app (op ⦋0⦌) b) pullback.condition
        exact ha.trans hb.symm))) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  have : InnerFibration π := hp.innerFibration
  let fst := pullback.fst π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let : (pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B))
  let aF : F _⦋0⦌ := fst.app (op ⦋0⦌) a
  let bF : F _⦋0⦌ := fst.app (op ⦋0⦌) b
  have haπ : π.app (op ⦋0⦌) aF = b₀ := by
    have h := congrArg (fun m : pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) ⟶ B ↦
      m.app (op ⦋0⦌) a) pullback.condition
    simpa [fst, aF] using h
  have hbπ : π.app (op ⦋0⦌) bF = b₀ := by
    have h := congrArg (fun m : pullback π (SSet.const b₀ : (Δ[0] : SSet.{u + 1}) ⟶ B) ⟶ B ↦
      m.app (op ⦋0⦌) b) pullback.condition
    simpa [fst, bF] using h
  obtain ⟨e, he⟩ : ∃ e : F.Edge aF bF, HomotopyCategory.homMk e = u.hom :=
    exists_edge_of_homotopyCategory_hom u.hom
  let pe : B.Edge b₀ b₀ := Edge.mk ((e.map π).edge)
    ((e.map π).src_eq.trans haπ) ((e.map π).tgt_eq.trans hbπ)
  have hpeId : HomotopyCategory.homMk pe = 𝟙 (HomotopyCategory.mk b₀) := by
    have h1 : HomotopyCategory.homMk (e.map π) =
        eqToHom (congrArg HomotopyCategory.mk (haπ.trans hbπ.symm)) := by
      have hmap : HomotopyCategory.homMk (e.map π) = (mapHomotopyCategory π).map u.hom := by
        rw [← he]; rfl
      exact hmap.trans hu
    have h2 : HomotopyCategory.homMk pe =
        eqToHom (congrArg HomotopyCategory.mk haπ.symm) ≫
          HomotopyCategory.homMk (e.map π) ≫
            eqToHom (congrArg HomotopyCategory.mk hbπ) :=
      homMk_eq_of_edge_eq pe (e.map π) rfl haπ.symm hbπ.symm
    rw [h2, h1]; simp
  have hCompId : HomotopyCategory.homMk pe ≫ HomotopyCategory.homMk (Edge.id b₀) =
      HomotopyCategory.homMk (Edge.id b₀) := by
    rw [hpeId, Category.id_comp]
  obtain ⟨cs⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    hCompId
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ B := SSet.yonedaEquiv.symm cs.simplex
  have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e.edge ≫ π := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact cs.d₂
  have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.const b₀ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const_one]
    exact cs.d₀
  have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.const b₀ := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const_one]
    exact cs.d₁
  let eHat : (Δ[1] : SSet.{u + 1}) ⟶ F := SSet.yonedaEquiv.symm e.edge
  have hJoin : stdSimplex.δ (0 : Fin 2) ≫ eHat =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.const bF : (Δ[1] : SSet.{u + 1}) ⟶ F) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.comp_const,
      SSet.yonedaEquiv_const]
    exact e.tgt_eq
  let H : (Λ[2, (1 : Fin 3)] : SSet.{u + 1}) ⟶ F :=
    SSet.horn₂₁.isPushout.desc eHat (SSet.const bF) hJoin
  have hH₂ : SSet.horn₂₁.ι₀₁ ≫ H = eHat := SSet.horn₂₁.isPushout.inl_desc _ _ _
  have hH₀ : SSet.horn₂₁.ι₁₂ ≫ H = SSet.const bF := SSet.horn₂₁.isPushout.inr_desc _ _ _
  have hδ₂ : SSet.horn₂₁.ι₀₁.{u + 1} ≫ (SSet.horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by
    simp
  have hδ₀ : SSet.horn₂₁.ι₁₂.{u + 1} ≫ (SSet.horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by
    simp
  have sq : CommSq H (SSet.horn 2 (1 : Fin 3)).ι π σ := ⟨by
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, hH₂, ← Category.assoc, hδ₂, hσ2]
    · rw [← Category.assoc, hH₀, ← Category.assoc, hδ₀, hσ0, SSet.const_comp, hbπ]⟩
  have hl := mem_innerFibrations π (SSet.horn 2 (1 : Fin 3)).ι
    (innerHornInclusions.intro 1 (by decide) (by decide))
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  have hl₂ : stdSimplex.δ (2 : Fin 3) ≫ l.l = eHat := by
    rw [← hδ₂, Category.assoc, l.fac_left, hH₂]
  have hl₀ : stdSimplex.δ (0 : Fin 3) ≫ l.l = SSet.const bF := by
    rw [← hδ₀, Category.assoc, l.fac_left, hH₀]
  let e'Hat : (Δ[1] : SSet.{u + 1}) ⟶ F := stdSimplex.δ (1 : Fin 3) ≫ l.l
  have he'Base : e'Hat ≫ π = SSet.const b₀ := by
    dsimp only [e'Hat]; rw [Category.assoc, l.fac_right, hσ1]
  let eFibHat : (Δ[1] : SSet.{u + 1}) ⟶ pullback π (SSet.const b₀) :=
    pullback.lift e'Hat (stdSimplex.isTerminalObj₀.from _) (by
      rw [he'Base]; apply SSet.yonedaEquiv.injective; rfl)
  have hLiftExt {u v : (Δ[0] : SSet.{u + 1}) ⟶ pullback π (SSet.const b₀)}
      (h : u ≫ fst = v ≫ fst) : u = v := by
    apply pullback.hom_ext h
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have heFibSrc : (pullback π (SSet.const b₀)).δ 1 (SSet.yonedaEquiv eFibHat) = a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply hLiftExt
    rw [Category.assoc, pullback.lift_fst]
    dsimp only [e'Hat]
    rw [← Category.assoc]
    have hδ : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 1) =
        stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 2)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
    rw [hδ, Category.assoc, hl₂]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact e.src_eq
  have heFibTgt : (pullback π (SSet.const b₀)).δ 0 (SSet.yonedaEquiv eFibHat) = b := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply hLiftExt
    rw [Category.assoc, pullback.lift_fst]
    dsimp only [e'Hat]
    rw [← Category.assoc]
    have hδ : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 1) =
        stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 0)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
    rw [hδ, Category.assoc, hl₀]
    apply SSet.yonedaEquiv.injective
    rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let eFib : (pullback π (SSet.const b₀)).Edge a b :=
    Edge.mk (SSet.yonedaEquiv eFibHat) heFibSrc heFibTgt
  have heFibHom : HomotopyCategory.homMk (eFib.map fst) = u.hom := by
    have hd2 : F.δ (2 : Fin 3) (SSet.yonedaEquiv l.l) = e.edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hl₂, Equiv.apply_symm_apply]
    have hd0 : F.δ (0 : Fin 3) (SSet.yonedaEquiv l.l) = (Edge.id bF).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, hl₀, yonedaEquiv_const_one]
    have hd1 : F.δ (1 : Fin 3) (SSet.yonedaEquiv l.l) = (eFib.map fst).edge := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      change SSet.yonedaEquiv e'Hat = fst.app (op ⦋1⦌) (SSet.yonedaEquiv eFibHat)
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]
    have hEq := HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv l.l) hd2 hd0 hd1)
    rw [HomotopyCategory.homMk_id, Category.comp_id] at hEq
    exact hEq.symm.trans he
  have heFibIso : IsIso (HomotopyCategory.homMk (eFib.map fst)) := by
    rw [heFibHom]; infer_instance
  obtain ⟨gFib, hge, hgIso⟩ := exists_left_inv_in_strictFiber hp b₀ eFib heFibIso
  obtain ⟨hFib, hhg, _⟩ := exists_left_inv_in_strictFiber hp b₀ gFib hgIso
  have heg : HomotopyCategory.homMk eFib ≫ HomotopyCategory.homMk gFib =
      𝟙 (HomotopyCategory.mk a) := by
    have hEh : HomotopyCategory.homMk hFib = HomotopyCategory.homMk eFib := by
      calc HomotopyCategory.homMk hFib
          = HomotopyCategory.homMk hFib ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = HomotopyCategory.homMk hFib ≫ (HomotopyCategory.homMk gFib ≫
              HomotopyCategory.homMk eFib) := by rw [hge]
        _ = (HomotopyCategory.homMk hFib ≫ HomotopyCategory.homMk gFib) ≫
              HomotopyCategory.homMk eFib := (Category.assoc _ _ _).symm
        _ = 𝟙 _ ≫ HomotopyCategory.homMk eFib := by rw [hhg]
        _ = HomotopyCategory.homMk eFib := Category.id_comp _
    rwa [← hEh]
  exact ⟨⟨HomotopyCategory.homMk eFib, HomotopyCategory.homMk gFib, heg, hge⟩⟩

/-- Every object `x` of a `κ`-accessible quasicategory `X` is the STRICT apex of a `u`-small
colimit diagram whose base vertices are all `τ`-compact (for any regular `τ ≥ κ`). -/
private theorem exists_strictColimitCone_compactBase {X : SSet.{u + 1}} [X.Quasicategory]
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ) (x : X _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (q : simplicialRightCone K ⟶ X),
      IsColimitDiagram q ∧
      simplicialRightConePoint.app K ≫ q = SSet.const x ∧
      ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) := by
  obtain ⟨_, B, _, _, gGen, _, hCompGen, hGen⟩ := hAcc
  obtain ⟨K, hKs, _, dK, c, hcBase, hcColim, ⟨eX⟩⟩ := hGen x
  obtain ⟨Hpt, hHpt0, hHpt1⟩ := exists_coherentIso_of_iso eX
  have hHpt0' : lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₀) ≫
      (snd (Δ[0] : SSet.{u + 1}) SSet.coherentIso ≫ Hpt) =
      simplicialRightConePoint.app K ≫ c := by
    rw [← Category.assoc, lift_snd, hHpt0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]; rfl
  have : Mono (simplicialRightConePoint.app K) :=
    LeanFormalizations.Quasicategories.mono_inr K (Δ[0] : SSet.{u + 1})
  obtain ⟨L, hL0, hLPt, _⟩ := exists_coherentCylinder_lift_over
    (simplicialRightConePoint.app K) (terminal.from X)
    ((SSet.quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance)
    c (snd (Δ[0] : SSet.{u + 1}) SSet.coherentIso ≫ Hpt)
    hHpt0'.symm (terminal.from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  let q : simplicialRightCone K ⟶ X :=
    lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) ≫ L
  have hqApex : simplicialRightConePoint.app K ≫ q = SSet.const x := by
    dsimp only [q]
    have hComm : simplicialRightConePoint.app K ≫
        lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) =
        lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₁) ≫
          (simplicialRightConePoint.app K ▷ SSet.coherentIso) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    rw [← Category.assoc, hComm, Category.assoc, hLPt, ← Category.assoc, lift_snd, hHpt1]
  have hqColim : IsColimitDiagram q :=
    (isColimitDiagram_iff_of_areHomotopic (areHomotopic_of_coherentCylinder_local L hL0 rfl)).1
      hcColim
  refine ⟨K, hKs, q, hqColim, hqApex, fun k ↦ ?_⟩
  let hk : (Δ[0] : SSet.{u + 1}) ⟶ simplicialRightCone K :=
    SSet.const k ≫ simplicialRightConeDiagram.app K
  have hHom : AreHomotopic (hk ≫ c) (hk ≫ q) :=
    areHomotopic_of_coherentCylinder_local ((hk ▷ SSet.coherentIso) ≫ L)
      (by
        have hComm : lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₀) ≫
            (hk ▷ SSet.coherentIso) =
            hk ≫ lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₀) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hComm, Category.assoc, hL0])
      (by
        have hComm : lift (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const SSet.coherentIso.x₁) ≫
            (hk ▷ SSet.coherentIso) =
            hk ≫ lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [← Category.assoc, hComm, Category.assoc])
  obtain ⟨eK⟩ := hHom
  have hIsoK : HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) ≅
      HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) := by
    have h1 := (mapHomotopyCategory (evalZeroIso X).hom).mapIso eK
    have hSrc : (evalZeroIso X).hom.app (op ⦋0⦌)
        ((functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u + 1}) X).symm (hk ≫ c)) =
        (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k := by
      have : (evalZeroIso X).hom.app (op ⦋0⦌)
          ((functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u + 1}) X).symm (hk ≫ c)) =
          SSet.yonedaEquiv (hk ≫ c) := rfl
      rw [this, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    have hTgt : (evalZeroIso X).hom.app (op ⦋0⦌)
        ((functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u + 1}) X).symm (hk ≫ q)) =
        (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k := by
      have : (evalZeroIso X).hom.app (op ⦋0⦌)
          ((functorSimplicialSetVertexEquiv (Δ[0] : SSet.{u + 1}) X).symm (hk ≫ q)) =
          SSet.yonedaEquiv (hk ≫ q) := rfl
      rw [this, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    exact eqToIso (congrArg HomotopyCategory.mk hSrc.symm) ≪≫ h1 ≪≫
      eqToIso (congrArg HomotopyCategory.mk hTgt)
  have hBaseComp : IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
    rw [hcBase]
    exact (hCompGen (dK.app (op ⦋0⦌) k)).of_le hτ hκτ
  exact hBaseComp.of_iso hIsoK

/-- Naturality of `functorSimplicialSetVertexEquiv` under postcomposition. -/
private theorem functorSimplicialSetVertexEquiv_postcomp {K X Y : SSet.{u + 1}} (f : X ⟶ Y)
    (v : ((ihom K).obj X) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K Y (((ihom K).map f).app (op ⦋0⦌) v) =
      functorSimplicialSetVertexEquiv K X v ≫ f := by
  change lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
      uncurry (SSet.yonedaEquiv.symm (((ihom K).map f).app (op ⦋0⦌) v)) =
    (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (SSet.yonedaEquiv.symm v)) ≫ f
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, Category.assoc]

private theorem lift_uncurry_const {K Y : SSet.{u + 1}} (v : ((ihom K).obj Y) _⦋0⦌) :
    lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (SSet.const v) =
      functorSimplicialSetVertexEquiv K Y v := by
  have h : (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj Y) = SSet.yonedaEquiv.symm v :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
  rw [h]; rfl

private theorem lift_uncurry_const_arrow {X : SSet.{u + 1}}
    (v : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.const v) = arrowVertexEquiv X v := by
  rw [lift_uncurry_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Helper: two colimit cones `α₁', α₂ : K▷ ⟶ Fun(Δ[1], X)` with the EXACT same base diagram
`α₁'|_K = α₂|_K` and the same target colimit cone `q : K▷ ⟶ X` (with apex `x`) have isomorphic
apex arrows in `fixedTargetArrowFiber (SSet.const x)`. -/
private theorem exists_strictFiber_iso_of_strict_same_base {X K : SSet.{u + 1}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) {x : X _⦋0⦌}
    (q : simplicialRightCone K ⟶ X) (hqColim : IsColimitDiagram q)
    (α₁' α₂ : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hα₁'Colim : IsColimitDiagram α₁') (hα₂Colim : IsColimitDiagram α₂)
    (hα₁'Base : simplicialRightConeDiagram.app K ≫ α₁' =
      simplicialRightConeDiagram.app K ≫ α₂)
    (hα₁'Tgt : α₁' ≫ arrowEndpoint X 1 = q) (hα₂Tgt : α₂ ≫ arrowEndpoint X 1 = q)
    (v₁' v₂ : (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (hα₁'Apex : (pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₁' =
      colimitConeApex α₁')
    (hα₂Apex : simplicialRightConePoint.app K ≫ α₂ =
      SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₂)) :
    Nonempty (HomotopyCategory.mk v₁' ≅ HomotopyCategory.mk v₂) := by
  let Fib := fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : Fib.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  let d := simplicialRightConeDiagram.app K ≫ α₂
  let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let c₁' : (simplicialUndercategory d) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv d).symm ⟨α₁', hα₁'Base⟩
  let c₂ : (simplicialUndercategory d) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv d).symm ⟨α₂, rfl⟩
  have hc₁'Init : LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory d) c₁' :=
    (isInfinityColimit_iff_isColimitDiagram d c₁').2 (by
      simpa only [c₁', Equiv.apply_symm_apply] using hα₁'Colim)
  have hInitC₁' := (SimplicialMap.isHInitial_of_isInitial hc₁'Init).isInitial_homotopyCategory.some
  obtain ⟨eUnder, _⟩ := exists_edge_of_homotopyCategory_hom (hInitC₁'.to (HomotopyCategory.mk c₂))
  let φCone : simplicialJoin K (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (simplicialUndercategoryHomEquiv d Δ[1] (SSet.yonedaEquiv.symm eUnder.edge)).val
  have hφCone0 : joinIntervalConeInclusion K 0 ≫ φCone = α₁' := by
    have h := coneVertex_joinInterval (SSet.yonedaEquiv.symm eUnder.edge) 0
    have hSrc : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2).rev ≫ SSet.yonedaEquiv.symm eUnder.edge) =
        c₁' := by
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm eUnder.edge) = c₁'
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact eUnder.src_eq
    rw [hSrc] at h
    have hVal : (simplicialUndercategoryVertexEquiv d c₁').val = α₁' :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv d) _)
    exact h.symm.trans hVal
  have hφCone1 : joinIntervalConeInclusion K 1 ≫ φCone = α₂ := by
    have h := coneVertex_joinInterval (SSet.yonedaEquiv.symm eUnder.edge) 1
    have hTgt : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2).rev ≫ SSet.yonedaEquiv.symm eUnder.edge) =
        c₂ := by
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eUnder.edge) = c₂
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact eUnder.tgt_eq
    rw [hTgt] at h
    have hVal : (simplicialUndercategoryVertexEquiv d c₂).val = α₂ :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv d) _)
    exact h.symm.trans hVal
  have hApexIso : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ φCone)))) :=
    apexEquivalence_of_colimitCones φCone (hφCone0.symm ▸ hα₁'Colim) (hφCone1.symm ▸ hα₂Colim)
  let eApex : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Edge
      ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₁')
      ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₂) :=
    Edge.mk (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ φCone))
      (by
        rw [hα₁'Apex, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h1 : (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1})) =
            simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 0 :=
          (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (1 : Fin 2))).symm
        rw [h1, Category.assoc, hφCone0]; rfl)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
        have h1 : (stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K (Δ[1] : SSet.{u + 1})) =
            simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 1 :=
          (simplicialJoinInr_naturality (𝟙 K) (stdSimplex.δ (0 : Fin 2))).symm
        rw [h1, Category.assoc, hφCone1, hα₂Apex, SSet.yonedaEquiv_const])
  have : IsIso (HomotopyCategory.homMk (Edge.mk' eApex.edge)) := hApexIso
  have heApexIso : IsIso (HomotopyCategory.homMk eApex) := by
    have hEq := homMk_eq_of_edge_eq eApex (Edge.mk' eApex.edge) rfl eApex.src_eq.symm eApex.tgt_eq.symm
    rw [hEq]; exact IsIso.comp_isIso
  let dBase := simplicialRightConeDiagram.app K ≫ q
  let : (simplicialUndercategory dBase).Quasicategory := quasicategory_simplicialUndercategory dBase
  have hφBaseInl : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ φCone ≫ arrowEndpoint X 1 =
      dBase := by
    dsimp only [φCone]
    rw [← Category.assoc]
    have hProp := (simplicialUndercategoryHomEquiv d Δ[1]
      (SSet.yonedaEquiv.symm eUnder.edge)).property
    change (simplicialJoinInl ((𝟭 SSet).obj K) (Δ[1] : SSet.{u + 1}) ≫ _) ≫ arrowEndpoint X 1 =
      dBase
    rw [hProp]
    dsimp only [d, dBase]; rw [Category.assoc, hα₂Tgt]
  let zBase : (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory dBase :=
    (simplicialUndercategoryHomEquiv dBase Δ[1]).symm ⟨φCone ≫ arrowEndpoint X 1, hφBaseInl⟩
  let qUnder : (simplicialUndercategory dBase) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv dBase).symm ⟨q, rfl⟩
  have hqUnderInit : LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory dBase) qUnder :=
    (isInfinityColimit_iff_isColimitDiagram dBase qUnder).2 (by
      simpa only [qUnder, Equiv.apply_symm_apply] using hqColim)
  have hInitQ := (SimplicialMap.isHInitial_of_isInitial hqUnderInit).isInitial_homotopyCategory.some
  have hzSrc : (simplicialUndercategory dBase).δ 1 (SSet.yonedaEquiv zBase) = qUnder := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (simplicialUndercategoryVertexEquiv dBase).injective
    apply Subtype.ext
    have h0 : (simplicialUndercategoryVertexEquiv dBase
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ zBase))).val =
        joinIntervalConeInclusion K 0 ≫ (simplicialUndercategoryHomEquiv dBase Δ[1] zBase).val :=
      coneVertex_joinInterval zBase 0
    rw [h0]
    have hZ : (simplicialUndercategoryHomEquiv dBase Δ[1] zBase).val = φCone ≫ arrowEndpoint X 1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv dBase Δ[1]) _)
    have hQ : (simplicialUndercategoryVertexEquiv dBase qUnder).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv dBase) _)
    rw [hZ, hQ, ← Category.assoc, hφCone0, hα₁'Tgt]
  have hzTgt : (simplicialUndercategory dBase).δ 0 (SSet.yonedaEquiv zBase) = qUnder := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply (simplicialUndercategoryVertexEquiv dBase).injective
    apply Subtype.ext
    have h1 : (simplicialUndercategoryVertexEquiv dBase
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ zBase))).val =
        joinIntervalConeInclusion K 1 ≫ (simplicialUndercategoryHomEquiv dBase Δ[1] zBase).val :=
      coneVertex_joinInterval zBase 1
    rw [h1]
    have hZ : (simplicialUndercategoryHomEquiv dBase Δ[1] zBase).val = φCone ≫ arrowEndpoint X 1 :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv dBase Δ[1]) _)
    have hQ : (simplicialUndercategoryVertexEquiv dBase qUnder).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv dBase) _)
    rw [hZ, hQ, ← Category.assoc, hφCone1, hα₂Tgt]
  let eBaseUnder : (simplicialUndercategory dBase).Edge qUnder qUnder :=
    Edge.mk (SSet.yonedaEquiv zBase) hzSrc hzTgt
  have heBaseUnderId : HomotopyCategory.homMk eBaseUnder = 𝟙 (HomotopyCategory.mk qUnder) :=
    hInitQ.hom_ext _ _
  have heApexProj : (mapHomotopyCategory (arrowEndpoint X 1)).map (HomotopyCategory.homMk eApex) =
      eqToHom (congrArg HomotopyCategory.mk (by
        have ha := congrArg (fun m : Fib ⟶ X ↦ m.app (op ⦋0⦌) v₁') pullback.condition
        have hb := congrArg (fun m : Fib ⟶ X ↦ m.app (op ⦋0⦌) v₂) pullback.condition
        exact ha.trans hb.symm)) := by
    have hProj := simplicialUndercategoryProjection_homEquiv dBase zBase
    rw [Equiv.apply_symm_apply] at hProj
    have hEdgeEq : (eBaseUnder.map (simplicialUndercategoryProjection dBase)).edge =
        (eApex.map (arrowEndpoint X 1)).edge := by
      change (simplicialUndercategoryProjection dBase).app (op ⦋1⦌) (SSet.yonedaEquiv zBase) =
        (arrowEndpoint X 1).app (op ⦋1⦌)
          (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ φCone))
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hProj, Category.assoc]
      rfl
    have hMapId : HomotopyCategory.homMk
        (eBaseUnder.map (simplicialUndercategoryProjection dBase)) =
        𝟙 (HomotopyCategory.mk ((simplicialUndercategoryProjection dBase).app (op ⦋0⦌) qUnder)) := by
      have h := congrArg (mapHomotopyCategory (simplicialUndercategoryProjection dBase)).map
        heBaseUnderId
      rw [CategoryTheory.Functor.map_id] at h; exact h
    have hsrc : (arrowEndpoint X 1).app (op ⦋0⦌)
        ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₁') =
        (simplicialUndercategoryProjection dBase).app (op ⦋0⦌) qUnder :=
      ((eApex.map (arrowEndpoint X 1)).src_eq.symm.trans
        (congrArg (X.δ 1) hEdgeEq.symm)).trans
        (eBaseUnder.map (simplicialUndercategoryProjection dBase)).src_eq
    have htgt : (arrowEndpoint X 1).app (op ⦋0⦌)
        ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₂) =
        (simplicialUndercategoryProjection dBase).app (op ⦋0⦌) qUnder :=
      ((eApex.map (arrowEndpoint X 1)).tgt_eq.symm.trans
        (congrArg (X.δ 0) hEdgeEq.symm)).trans
        (eBaseUnder.map (simplicialUndercategoryProjection dBase)).tgt_eq
    have h1 := homMk_eq_of_edge_eq (eApex.map (arrowEndpoint X 1))
      (eBaseUnder.map (simplicialUndercategoryProjection dBase)) hEdgeEq.symm hsrc htgt
    change HomotopyCategory.homMk (eApex.map (arrowEndpoint X 1)) = _
    rw [h1, hMapId, Category.id_comp, eqToHom_trans]
  exact exists_strictFiber_iso_of_proj_id hp x v₁' v₂
    (asIso (HomotopyCategory.homMk eApex)) heApexProj

set_option backward.isDefEq.respectTransparency false in
/-- Helper: two colimit cones `α₁, α₂ : K▷ ⟶ Fun(Δ[1], X)` over the same target colimit cone
`q : K▷ ⟶ X` (with apex `x`) whose base restrictions `α₁|_K, α₂|_K` are isomorphic in the strict
fiber of `Fun(K, Fun(Δ[1], X)) ⟶ Fun(K, X)` over `q|_K` have isomorphic apex arrows in
`fixedTargetArrowFiber (SSet.const x)`. -/
private theorem exists_strictFiber_iso_of_same_coneBase {X K : SSet.{u + 1}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) {x : X _⦋0⦌}
    (q : simplicialRightCone K ⟶ X) (hqColim : IsColimitDiagram q)
    (hqApex : simplicialRightConePoint.app K ≫ q = SSet.const x)
    (α₁ α₂ : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hα₁Colim : IsColimitDiagram α₁) (hα₂Colim : IsColimitDiagram α₂)
    (hα₁Tgt : α₁ ≫ arrowEndpoint X 1 = q) (hα₂Tgt : α₂ ≫ arrowEndpoint X 1 = q)
    (v₁ v₂ : (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (hα₁Apex : simplicialRightConePoint.app K ≫ α₁ =
      SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₁))
    (hα₂Apex : simplicialRightConePoint.app K ≫ α₂ =
      SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₂))
    (a₁Fib a₂Fib :
      (pullback ((ihom K).map (arrowEndpoint X 1))
        (SSet.const ((functorSimplicialSetVertexEquiv K X).symm
          (simplicialRightConeDiagram.app K ≫ q)) :
          (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)) _⦋0⦌)
    (ha₁ : (pullback.fst ((ihom K).map (arrowEndpoint X 1))
        (SSet.const ((functorSimplicialSetVertexEquiv K X).symm
          (simplicialRightConeDiagram.app K ≫ q)) :
          (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app (op ⦋0⦌) a₁Fib =
      (functorSimplicialSetVertexEquiv K _).symm (simplicialRightConeDiagram.app K ≫ α₁))
    (ha₂ : (pullback.fst ((ihom K).map (arrowEndpoint X 1))
        (SSet.const ((functorSimplicialSetVertexEquiv K X).symm
          (simplicialRightConeDiagram.app K ≫ q)) :
          (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app (op ⦋0⦌) a₂Fib =
      (functorSimplicialSetVertexEquiv K _).symm (simplicialRightConeDiagram.app K ≫ α₂))
    (uFib : HomotopyCategory.mk a₁Fib ≅ HomotopyCategory.mk a₂Fib) :
    Nonempty (HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂) := by
  let Fib := fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : Fib.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  let πX : (ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) ⟶ (ihom K).obj X :=
    (ihom K).map (arrowEndpoint X 1)
  have hπXCart : IsCartesianFibration πX := isCartesianFibration_ihom_map hp K
  let : InnerFibration πX := hπXCart.innerFibration
  let qV : ((ihom K).obj X) _⦋0⦌ :=
    (functorSimplicialSetVertexEquiv K X).symm (simplicialRightConeDiagram.app K ≫ q)
  let BaseFib := pullback πX (SSet.const qV : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)
  let : BaseFib.Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd πX (SSet.const qV : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X))
  obtain ⟨H0, hH0_0, hH0_1⟩ := exists_coherentIso_of_iso uFib
  let H : K ⊗ SSet.coherentIso.{u + 1} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    uncurry (H0 ≫ pullback.fst πX (SSet.const qV : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X))
  have hH_end (c : SSet.coherentIso.{u + 1} _⦋0⦌)
      (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (aF : BaseFib _⦋0⦌)
      (hFst : (pullback.fst πX (SSet.const qV : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app
        (op ⦋0⦌) aF =
        (functorSimplicialSetVertexEquiv K _).symm (simplicialRightConeDiagram.app K ≫ α))
      (hc : (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ H0 = SSet.const aF) :
      lift (𝟙 K) (SSet.const c) ≫ H = simplicialRightConeDiagram.app K ≫ α := by
    have hLift : lift (𝟙 K) (SSet.const c) =
        lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ SSet.const c) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    dsimp only [H]
    rw [hLift, Category.assoc, ← uncurry_natural_left, ← Category.assoc, hc,
      SSet.const_comp, hFst, lift_uncurry_const]
    exact Equiv.apply_symm_apply (functorSimplicialSetVertexEquiv K _) _
  have hH_0 : lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H =
      simplicialRightConeDiagram.app K ≫ α₁ := hH_end _ α₁ a₁Fib ha₁ hH0_0
  have hH_1 : lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H =
      simplicialRightConeDiagram.app K ≫ α₂ := hH_end _ α₂ a₂Fib ha₂ hH0_1
  have hH_tgt : H ≫ arrowEndpoint X 1 =
      fst K SSet.coherentIso ≫ simplicialRightConeDiagram.app K ≫ q := by
    dsimp only [H]
    rw [← uncurry_natural_right, Category.assoc, pullback.condition]
    apply curry_injective
    rw [curry_uncurry]
    have h1 : curry (fst K SSet.coherentIso ≫ simplicialRightConeDiagram.app K ≫ q) =
        stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ SSet.const qV := by
      apply uncurry_injective
      rw [uncurry_curry, uncurry_natural_left]
      have hConst : uncurry (SSet.const qV) =
          fst K (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConeDiagram.app K ≫ q := by
        have hInvHom : fst K (Δ[0] : SSet.{u + 1}) ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) =
            𝟙 (K ⊗ (Δ[0] : SSet.{u + 1})) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        calc uncurry (SSet.const qV)
            = (fst K (Δ[0] : SSet.{u + 1}) ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K)) ≫
                uncurry (SSet.const qV) := by rw [hInvHom, Category.id_comp]
          _ = fst K (Δ[0] : SSet.{u + 1}) ≫
                (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (SSet.const qV)) :=
              Category.assoc _ _ _
          _ = fst K (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConeDiagram.app K ≫ q := by
              rw [lift_uncurry_const, Equiv.apply_symm_apply]
      rw [hConst, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc, Category.assoc]
    rw [h1, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl K (Δ[0] : SSet.{u + 1})
  obtain ⟨L, hL0, hLBase, hLTgt⟩ := exists_coherentCylinder_lift_over
    (simplicialRightConeDiagram.app K) (arrowEndpoint X 1) hp.categoricalFibrations
    α₁ H hH_0.symm
    (fst (simplicialRightCone K) SSet.coherentIso ≫ q)
    (by rw [← Category.assoc, lift_fst, Category.id_comp, hα₁Tgt])
    (by
      rw [hH_tgt, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]
      rfl)
  let α₁' : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) ≫ L
  have hα₁'Base : simplicialRightConeDiagram.app K ≫ α₁' =
      simplicialRightConeDiagram.app K ≫ α₂ := by
    dsimp only [α₁']
    have hComm : simplicialRightConeDiagram.app K ≫
        lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) =
        lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫
          (simplicialRightConeDiagram.app K ▷ SSet.coherentIso) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hComm, Category.assoc, hLBase, hH_1]
  have hα₁'Tgt : α₁' ≫ arrowEndpoint X 1 = q := by
    dsimp only [α₁']
    rw [Category.assoc, hLTgt, ← Category.assoc, lift_fst, Category.id_comp]
  have hα₁'Colim : IsColimitDiagram α₁' :=
    (isColimitDiagram_iff_of_areHomotopic (areHomotopic_of_coherentCylinder_local L hL0 rfl)).1
      hα₁Colim
  let v₁'Arr : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌ := colimitConeApex α₁'
  have hv₁'Tgt : (arrowEndpoint X 1).app (op ⦋0⦌) v₁'Arr = x := by
    rw [← colimitConeApex_comp_local, hα₁'Tgt]
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q) = x
    rw [hqApex, SSet.yonedaEquiv_const]
  let v₁'Fib : Fib _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const v₁'Arr)
    (𝟙 (Δ[0] : SSet.{u + 1})) (by rw [Category.id_comp, SSet.const_comp, hv₁'Tgt]))
  have hv₁'Fib_fst : (pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₁'Fib =
      v₁'Arr := by
    dsimp only [v₁'Fib]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  let Lpt : SSet.coherentIso.{u + 1} ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    lift (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K) (𝟙 _) ≫ L
  have hLptTgt : Lpt ≫ arrowEndpoint X 1 =
      stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ SSet.const x := by
    dsimp only [Lpt]
    rw [Category.assoc, hLTgt, ← Category.assoc, lift_fst, Category.assoc, hqApex]
  let LptFib : SSet.coherentIso.{u + 1} ⟶ Fib :=
    pullback.lift Lpt (stdSimplex.isTerminalObj₀.from _) hLptTgt
  have hLptFib_0 : LptFib.app (op ⦋0⦌) SSet.coherentIso.x₀ = v₁ := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · have hSymm : SSet.yonedaEquiv.symm (LptFib.app (op ⦋0⦌) SSet.coherentIso.x₀) =
          SSet.const SSet.coherentIso.x₀ ≫ LptFib :=
        SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
      rw [hSymm, Category.assoc, pullback.lift_fst]
      have hLift : SSet.const SSet.coherentIso.x₀ ≫
          lift (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K) (𝟙 _) =
          simplicialRightConePoint.app K ≫
            lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, ← Category.assoc,
            stdSimplex.isTerminalObj₀.hom_ext
              ((SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
                stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
          rw [Category.assoc, lift_fst]
          change 𝟙 (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConePoint.app K =
            simplicialRightConePoint.app K ≫ 𝟙 (simplicialRightCone K)
          rw [Category.id_comp, Category.comp_id]
        · simp
      change SSet.const SSet.coherentIso.x₀ ≫ Lpt = _
      dsimp only [Lpt]
      rw [← Category.assoc, hLift, Category.assoc, hL0, hα₁Apex]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hLptFib_1 : LptFib.app (op ⦋0⦌) SSet.coherentIso.x₁ = v₁'Fib := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · have hSymm : SSet.yonedaEquiv.symm (LptFib.app (op ⦋0⦌) SSet.coherentIso.x₁) =
          SSet.const SSet.coherentIso.x₁ ≫ LptFib :=
        SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
      rw [hSymm, Category.assoc, pullback.lift_fst]
      have hLift : SSet.const SSet.coherentIso.x₁ ≫
          lift (stdSimplex.isTerminalObj₀.from _ ≫ simplicialRightConePoint.app K) (𝟙 _) =
          simplicialRightConePoint.app K ≫
            lift (𝟙 (simplicialRightCone K)) (SSet.const SSet.coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, ← Category.assoc,
            stdSimplex.isTerminalObj₀.hom_ext
              ((SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
                stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
          rw [Category.assoc, lift_fst]
          change 𝟙 (Δ[0] : SSet.{u + 1}) ≫ simplicialRightConePoint.app K =
            simplicialRightConePoint.app K ≫ 𝟙 (simplicialRightCone K)
          rw [Category.id_comp, Category.comp_id]
        · simp
      change SSet.const SSet.coherentIso.x₁ ≫ Lpt = _
      dsimp only [Lpt]
      rw [← Category.assoc, hLift, Category.assoc]
      apply SSet.yonedaEquiv.injective
      have hRHS : SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm v₁'Fib ≫ pullback.fst (arrowEndpoint X 1) (SSet.const x)) =
          v₁'Arr := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hv₁'Fib_fst]
      exact hRHS.symm ▸ rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let eCoh : HomotopyCategory.mk SSet.coherentIso.x₀.{u + 1} ≅
      HomotopyCategory.mk SSet.coherentIso.x₁.{u + 1} :=
    ⟨HomotopyCategory.homMk SSet.coherentIso.hom, HomotopyCategory.homMk SSet.coherentIso.inv,
      (HomotopyCategory.homMk_comp_homMk SSet.coherentIso.homInvId).trans
        (HomotopyCategory.homMk_id _),
      (HomotopyCategory.homMk_comp_homMk SSet.coherentIso.invHomId).trans
        (HomotopyCategory.homMk_id _)⟩
  let iso1 : HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₁'Fib :=
    eqToIso (congrArg HomotopyCategory.mk hLptFib_0.symm) ≪≫
      (mapHomotopyCategory LptFib).mapIso eCoh ≪≫
      eqToIso (congrArg HomotopyCategory.mk hLptFib_1)
  obtain ⟨iso2⟩ := exists_strictFiber_iso_of_strict_same_base hp q hqColim α₁' α₂
    hα₁'Colim hα₂Colim hα₁'Base hα₁'Tgt hα₂Tgt v₁'Fib v₂ hv₁'Fib_fst hα₂Apex
  exact ⟨iso1 ≪≫ iso2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Helper: pulling a relatively `τ`-compact arrow over `x` back along a small colimit cone
`q : K▷ ⟶ X` with `τ`-compact base produces a Cartesian colimit cone `α` whose base factors
through `(ihom Δ[1]).obj (kappaCompactObjects X τ)`. -/
private theorem exists_compactBase_cone_of_rel {X K : SSet.{u + 1}} [X.Quasicategory]
    [FunctorToTypes.Small.{u} K]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {τ : Cardinal.{u}} {x : X _⦋0⦌}
    (q : simplicialRightCone K ⟶ X) (hqColim : IsColimitDiagram q)
    (hqApex : simplicialRightConePoint.app K ≫ q = SSet.const x)
    (hqBaseComp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))
    (q₀ : K ⟶ (kappaCompactObjects.{u + 1, u, u} X τ).toSSet)
    (hq₀ : q₀ ≫ (kappaCompactObjects.{u + 1, u, u} X τ).ι =
      simplicialRightConeDiagram.app K ≫ q)
    (v : (arrowClassFixedTargetSlice (relativelyKappaCompactArrows X τ)
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (α₀ : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (kappaCompactObjects.{u + 1, u, u} X τ).toSSet),
      IsColimitDiagram α ∧
      α ≫ arrowEndpoint X 1 = q ∧
      simplicialRightConePoint.app K ≫ α =
        SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v.val) ∧
      α₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι =
        simplicialRightConeDiagram.app K ≫ α ∧
      α₀ ≫ arrowEndpoint (kappaCompactObjects.{u + 1, u, u} X τ).toSSet 1 = q₀ := by
  let hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (Δ[0] : SSet.{u + 1})).1
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let Fib := fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Cτ := (kappaCompactObjects.{u + 1, u, u} X τ).toSSet
  let vArr : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌ :=
    (pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v.val
  have hvTgt : (SSet.const vArr : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ arrowEndpoint X 1 =
      simplicialRightConePoint.app K ≫ q := by
    rw [hqApex, SSet.const_comp]
    congr 1
    have h := congrArg (fun m : Fib ⟶ X ↦ m.app (op ⦋0⦌) v.val) pullback.condition
    simpa [Fib, vArr] using h
  obtain ⟨α, hαCart, hαTgt, hαApex⟩ :=
    exists_isCartesianTransformation_of_apex hp q (SSet.const vArr) hvTgt
  have hαSrcColim : IsColimitDiagram (α ≫ arrowEndpoint X 0) := by
    have hColimK : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
      obtain ⟨c, hcb, hcc⟩ := hColim d
      exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hcb⟩,
        by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
    exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColimK).1
      (hUniv K) α hαCart (hαTgt.symm ▸ hqColim)
  have hαColim : IsColimitDiagram α :=
    (LocalMorphismClasses.isColimitDiagram_arrow_iff hColim α).2 ⟨hαSrcColim, hαTgt.symm ▸ hqColim⟩
  have hvRel : IsRelativelyKappaCompact.{u + 1, u, u} τ (arrowVertexEquiv X vArr) :=
    (mem_fullSubcategory_obj_zero _ _).1
      (by simpa only [arrowClassFixedTargetSlice_eq_fullSubcategory] using v.property)
  have hBaseSrcComp (k : K _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint X 0).app (op ⦋0⦌) k) := by
    let eLeg : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
      rightConeLeg k ≫ α
    have heCart : IsCartesianEdge (arrowEndpoint X 1) eLeg :=
      (isCartesianTransformation_iff_cartesianEdges α).1 hαCart (rightConeLeg k)
    have he0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ eLeg)) =
        arrowVertexEquiv X vArr := by
      dsimp only [eLeg]
      rw [← Category.assoc, rightConeLeg_δ_zero]
      exact congrArg (arrowVertexEquiv X)
        ((congrArg SSet.yonedaEquiv hαApex).trans (SSet.yonedaEquiv_const vArr))
    have he1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eLeg)) =
        arrowVertexEquiv X ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k) := by
      dsimp only [eLeg]
      rw [← Category.assoc, rightConeLeg_δ_one, Category.assoc, SSet.const_comp,
        SSet.yonedaEquiv_const]; rfl
    have hRelK : IsRelativelyKappaCompact.{u + 1, u, u} τ
        (arrowVertexEquiv X ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k)) := by
      have h := isPullbackStableArrowClass_relativelyKappaCompactArrows τ eLeg
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram eLeg).1 heCart)
        (he0.symm ▸ hvRel)
      rwa [he1] at h
    have hTgtK : IsKappaCompactObject.{u + 1, u, u} τ
        ((arrowVertexEquiv X ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k)).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [arrowVertexEquiv_app_zero]
      have hEq : (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint X 1).app (op ⦋0⦌) k =
          (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k := by rw [hαTgt]
      exact hEq.symm ▸ hqBaseComp k
    have hSrcK := isKappaCompactObject_source_of_rel hRelK hTgtK
    rwa [arrowVertexEquiv_app_zero] at hSrcK
  let uα : (Δ[1] : SSet.{u + 1}) ⊗ K ⟶ Cτ :=
    lift_fullSubcategory_of_vertices _ (uncurry (simplicialRightConeDiagram.app K ≫ α))
      (fun ⟨i, k⟩ ↦ by
        have hEval : (uncurry (simplicialRightConeDiagram.app K ≫ α)).app (op ⦋0⦌) (i, k) =
            ((simplicialRightConeDiagram.app K ≫ α) ≫
              arrowEndpoint X (stdSimplex.obj₀Equiv i)).app (op ⦋0⦌) k := by
          have hPair : (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u + 1}) ⊗ K)).symm (i, k) =
              lift (SSet.const i) (SSet.const k) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_fst, SSet.yonedaEquiv_const]
              rfl
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_snd, SSet.yonedaEquiv_const]
              rfl
          have h1 : (uncurry (simplicialRightConeDiagram.app K ≫ α)).app (op ⦋0⦌) (i, k) =
              SSet.yonedaEquiv (lift (SSet.const i) (SSet.const k) ≫
                uncurry (simplicialRightConeDiagram.app K ≫ α)) := by
            rw [← hPair, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
          have h2 : lift (SSet.const i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
                (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) ≫
              uncurry (simplicialRightConeDiagram.app K ≫ α) =
              SSet.const k ≫ (simplicialRightConeDiagram.app K ≫ α) ≫
                arrowEndpoint X (stdSimplex.obj₀Equiv i) := by
            let vK := (simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k
            have hL : lift (SSet.const i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])
                  (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ K) =
                (SSet.const i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
                  lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const k) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp
            have hArr : lift (𝟙 (Δ[1] : SSet.{u + 1}))
                  (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const k) ≫
                uncurry (simplicialRightConeDiagram.app K ≫ α) = arrowVertexEquiv X vK := by
              have hLift : lift (𝟙 (Δ[1] : SSet.{u + 1}))
                    (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const k) =
                  lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
                    ((Δ[1] : SSet.{u + 1}) ◁ SSet.const k) := by
                apply CartesianMonoidalCategory.hom_ext <;> simp
              rw [hLift, Category.assoc, ← uncurry_natural_left, SSet.const_comp]
              exact lift_uncurry_const_arrow vK
            rw [hL, Category.assoc, hArr]
            apply SSet.yonedaEquiv.injective
            rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
              SSet.yonedaEquiv_const]
            have hI : i = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv i) :=
              (Equiv.symm_apply_apply _ i).symm
            conv_lhs => rw [hI]
            exact arrowVertexEquiv_app_zero vK (stdSimplex.obj₀Equiv i)
          rw [h1, h2, SSet.const_comp, SSet.yonedaEquiv_const]; rfl
        change IsKappaCompactObject.{u + 1, u, u} τ
          ((uncurry (simplicialRightConeDiagram.app K ≫ α)).app (op ⦋0⦌) (i, k))
        rw [hEval]
        generalize stdSimplex.obj₀Equiv i = j
        fin_cases j
        · rw [Category.assoc]; exact hBaseSrcComp k
        · have hEq : ((simplicialRightConeDiagram.app K ≫ α) ≫ arrowEndpoint X 1).app (op ⦋0⦌) k =
              (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k := by
            rw [Category.assoc, hαTgt]
          exact hEq.symm ▸ hqBaseComp k)
  let α₀ : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Cτ := curry uα
  have hα₀ : α₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι =
      simplicialRightConeDiagram.app K ≫ α := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    exact SSet.Subcomplex.lift_ι _ _
  have hα₀Tgt : α₀ ≫ arrowEndpoint Cτ 1 = q₀ := by
    apply (cancel_mono (kappaCompactObjects.{u + 1, u, u} X τ).ι).1
    rw [Category.assoc, hq₀]
    have hNat : arrowEndpoint Cτ 1 ≫ (kappaCompactObjects.{u + 1, u, u} X τ).ι =
        (ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι ≫
          arrowEndpoint X 1 :=
      (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 1
        (kappaCompactObjects.{u + 1, u, u} X τ).ι).symm
    rw [hNat, ← Category.assoc, hα₀, Category.assoc, hαTgt]
  exact ⟨α, α₀, hαColim, hαTgt, hαApex, hα₀, hα₀Tgt⟩

/-- Helper: hom-sets in the homotopy category of a quasicategory receiving a categorical
equivalence from a degreewise `u`-small quasicategory are `u`-small. -/
private theorem small_hom_of_categoricalEquivalences_small {B₀ B : SSet.{u + 1}}
    [B₀.Quasicategory] [B.Quasicategory] (hB₀ : FunctorToTypes.Small.{u} B₀)
    {Φ₀ : B₀ ⟶ B} (hΦ₀ : categoricalEquivalences Φ₀) (x y : HomotopyCategory B) :
    Small.{u} (x ⟶ y) := by
  have hEss₀ := ((SimplicialMap.isGeometricEquivalence_iff Φ₀).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hΦ₀)).2
  obtain ⟨ff₀⟩ := ((SimplicialMap.isGeometricEquivalence_iff Φ₀).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hΦ₀)).1.ordinary
  obtain ⟨u_x, ⟨ix⟩⟩ := hEss₀.mem_essImage x
  obtain ⟨u_x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective u_x
  obtain ⟨u_y, ⟨iy⟩⟩ := hEss₀.mem_essImage y
  obtain ⟨u_y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective u_y
  have hSmallB0 : Small.{u} (HomotopyCategory.mk u_x ⟶ HomotopyCategory.mk u_y) := by
    let : Small.{u} (B₀ _⦋1⦌) := hB₀ (op ⦋1⦌)
    refine small_of_surjective (α := {e : B₀ _⦋1⦌ // B₀.δ 1 e = u_x ∧ B₀.δ 0 e = u_y})
      (f := fun e ↦ HomotopyCategory.homMk (Edge.mk e.val e.property.1 e.property.2)) ?_
    intro g
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    exact ⟨⟨e.edge, e.src_eq, e.tgt_eq⟩, rfl⟩
  let eqv : (HomotopyCategory.mk u_x ⟶ HomotopyCategory.mk u_y) ≃ (x ⟶ y) :=
    (ff₀.homEquiv).trans
      { toFun := fun g ↦ ix.inv ≫ g ≫ iy.hom
        invFun := fun g ↦ ix.hom ≫ g ≫ iy.inv
        left_inv := fun g ↦ by
          dsimp only
          rw [← Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        right_inv := fun g ↦ by
          dsimp only
          rw [← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id] }
  exact small_of_surjective eqv.surjective

/-- Pure categorical helper: if two objects `b₁, b₂` are isomorphic to `f a₁, f a₂` and have the
same index and projected morphism to `q`, then there is an isomorphism `φ : b₁ ≅ b₂` projecting
to the identity at `q`. -/
private lemma exists_iso_proj_eqToHom_of_sigma_eq
    {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {I : Type*} (f : I → C) {a₁ a₂ : I} {b₁ b₂ : C} {q : D}
    (i₁ : f a₁ ≅ b₁) (i₂ : f a₂ ≅ b₂)
    (h₁ : F.obj b₁ = q) (h₂ : F.obj b₂ = q)
    (hEq : (⟨a₁, F.map i₁.hom ≫ eqToHom h₁⟩ : Σ a : I, F.obj (f a) ⟶ q) =
      ⟨a₂, F.map i₂.hom ≫ eqToHom h₂⟩) :
    ∃ φ : b₁ ≅ b₂, F.map φ.hom = eqToHom (h₁.trans h₂.symm) := by
  have ha : a₁ = a₂ := congrArg Sigma.fst hEq
  subst ha
  have hψ : F.map i₁.hom ≫ eqToHom h₁ = F.map i₂.hom ≫ eqToHom h₂ :=
    eq_of_heq (Sigma.mk.inj hEq).2
  refine ⟨i₁.symm ≪≫ i₂, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp]
  have h₂' : F.map i₂.hom = F.map i₁.hom ≫ eqToHom (h₁.trans h₂.symm) := by
    calc F.map i₂.hom
        = (F.map i₂.hom ≫ eqToHom h₂) ≫ eqToHom h₂.symm := by simp
      _ = (F.map i₁.hom ≫ eqToHom h₁) ≫ eqToHom h₂.symm := by rw [← hψ]
      _ = F.map i₁.hom ≫ eqToHom (h₁.trans h₂.symm) := by simp
  rw [h₂', ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Helper: given two relatively `τ`-compact arrows over `x` whose compact-base colimit cones
`α₁, α₂` over `q` have isomorphic compact-base lifts `α₀₁, α₀₂` projecting to the identity over
`q₀`, the two arrows are isomorphic in `arrowClassFixedTargetSlice`. -/
private theorem nonempty_iso_arrowClassFixedTargetSlice_of_baseIso
    {X K : SSet.{u + 1}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1)) {τ : Cardinal.{u}} {x : X _⦋0⦌}
    (q : simplicialRightCone K ⟶ X) (hqColim : IsColimitDiagram q)
    (hqApex : simplicialRightConePoint.app K ≫ q = SSet.const x)
    (v₁ v₂ : (arrowClassFixedTargetSlice (relativelyKappaCompactArrows X τ)
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) : SSet.{u + 1}) _⦋0⦌)
    (α₁ α₂ : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (α₀₁ α₀₂ : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (kappaCompactObjects.{u + 1, u, u} X τ).toSSet)
    (hα₁Colim : IsColimitDiagram α₁) (hα₂Colim : IsColimitDiagram α₂)
    (hα₁Tgt : α₁ ≫ arrowEndpoint X 1 = q) (hα₂Tgt : α₂ ≫ arrowEndpoint X 1 = q)
    (hα₁Apex : simplicialRightConePoint.app K ≫ α₁ =
      SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₁.val))
    (hα₂Apex : simplicialRightConePoint.app K ≫ α₂ =
      SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v₂.val))
    (hα₀₁ : α₀₁ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι =
      simplicialRightConeDiagram.app K ≫ α₁)
    (hα₀₂ : α₀₂ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι =
      simplicialRightConeDiagram.app K ≫ α₂)
    (φ : HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀₁) ≅
      HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀₂))
    (hEqBase :
      (mapHomotopyCategory ((ihom K).map
        (arrowEndpoint (kappaCompactObjects.{u + 1, u, u} X τ).toSSet 1))).obj
          (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀₁)) =
      (mapHomotopyCategory ((ihom K).map
        (arrowEndpoint (kappaCompactObjects.{u + 1, u, u} X τ).toSSet 1))).obj
          (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀₂)))
    (hφProj :
      (mapHomotopyCategory ((ihom K).map
        (arrowEndpoint (kappaCompactObjects.{u + 1, u, u} X τ).toSSet 1))).map φ.hom =
      eqToHom hEqBase) :
    let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
    let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let : (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
    Nonempty (HomotopyCategory.mk v₁ ≅ HomotopyCategory.mk v₂) := by
  let Fib := fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Cτ := (kappaCompactObjects.{u + 1, u, u} X τ).toSSet
  let : Cτ.Quasicategory := fullSubcategory_quasicategory _
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : Fib.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  let ιK : (ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj Cτ) ⟶
      (ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    (ihom K).map ((ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι)
  let πCτ : (ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj Cτ) ⟶ (ihom K).obj Cτ :=
    (ihom K).map (arrowEndpoint Cτ 1)
  let πX : (ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) ⟶ (ihom K).obj X :=
    (ihom K).map (arrowEndpoint X 1)
  have hπXCart : IsCartesianFibration πX := isCartesianFibration_ihom_map hp K
  let : InnerFibration πX := hπXCart.innerFibration
  let : ((ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let qV : ((ihom K).obj X) _⦋0⦌ :=
    (functorSimplicialSetVertexEquiv K X).symm (simplicialRightConeDiagram.app K ≫ q)
  let BaseFib := pullback πX (SSet.const qV : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)
  let : BaseFib.Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd πX (SSet.const qV : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X))
  have hιK_eq (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (α₀ : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Cτ)
      (h : α₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι =
        simplicialRightConeDiagram.app K ≫ α) :
      ιK.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv K _).symm α₀) =
        (functorSimplicialSetVertexEquiv K _).symm (simplicialRightConeDiagram.app K ≫ α) := by
    apply (functorSimplicialSetVertexEquiv K _).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [ιK]
    rw [functorSimplicialSetVertexEquiv_postcomp, Equiv.apply_symm_apply]
    exact h
  have hπX_eq (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (hTgt : α ≫ arrowEndpoint X 1 = q) :
      πX.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv K _).symm
        (simplicialRightConeDiagram.app K ≫ α)) = qV := by
    apply (functorSimplicialSetVertexEquiv K X).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [πX]
    rw [functorSimplicialSetVertexEquiv_postcomp, Equiv.apply_symm_apply, Category.assoc, hTgt]
  let mkF (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (hTgt : α ≫ arrowEndpoint X 1 = q) : BaseFib _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.const ((functorSimplicialSetVertexEquiv K _).symm
        (simplicialRightConeDiagram.app K ≫ α)))
      (𝟙 (Δ[0] : SSet.{u + 1}))
      (by rw [Category.id_comp, SSet.const_comp, hπX_eq α hTgt]))
  have hmkF_fst (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (hTgt : α ≫ arrowEndpoint X 1 = q) :
      (pullback.fst πX (SSet.const qV : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app (op ⦋0⦌)
        (mkF α hTgt) =
        (functorSimplicialSetVertexEquiv K _).symm (simplicialRightConeDiagram.app K ≫ α) := by
    dsimp only [mkF]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  let a₁Fib := mkF α₁ hα₁Tgt
  let a₂Fib := mkF α₂ hα₂Tgt
  have huX1 : HomotopyCategory.mk ((pullback.fst πX (SSet.const qV :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app (op ⦋0⦌) a₁Fib) =
      (mapHomotopyCategory ιK).obj
        (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀₁)) :=
    congrArg HomotopyCategory.mk ((hmkF_fst α₁ hα₁Tgt).trans (hιK_eq α₁ α₀₁ hα₀₁).symm)
  have huX2 : (mapHomotopyCategory ιK).obj
        (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀₂)) =
      HomotopyCategory.mk ((pullback.fst πX (SSet.const qV :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app (op ⦋0⦌) a₂Fib) :=
    congrArg HomotopyCategory.mk ((hιK_eq α₂ α₀₂ hα₀₂).trans (hmkF_fst α₂ hα₂Tgt).symm)
  let uX : HomotopyCategory.mk ((pullback.fst πX (SSet.const qV :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app (op ⦋0⦌) a₁Fib) ≅
      HomotopyCategory.mk ((pullback.fst πX (SSet.const qV :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj X)).app (op ⦋0⦌) a₂Fib) :=
    eqToIso huX1 ≪≫ (mapHomotopyCategory ιK).mapIso φ ≪≫ eqToIso huX2
  have hιK_πX : ιK ≫ πX = πCτ ≫ (ihom K).map (kappaCompactObjects.{u + 1, u, u} X τ).ι := by
    dsimp only [ιK, πX, πCτ]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (ihom K).map (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 1
      (kappaCompactObjects.{u + 1, u, u} X τ).ι)
  have huXProj : (mapHomotopyCategory πX).map uX.hom =
      eqToHom (congrArg HomotopyCategory.mk (by
        have ha := congrArg (fun m : BaseFib ⟶ (ihom K).obj X ↦ m.app (op ⦋0⦌) a₁Fib)
          pullback.condition
        have hb := congrArg (fun m : BaseFib ⟶ (ihom K).obj X ↦ m.app (op ⦋0⦌) a₂Fib)
          pullback.condition
        exact ha.trans hb.symm)) := by
    have hFun : mapHomotopyCategory ιK ⋙ mapHomotopyCategory πX =
        mapHomotopyCategory πCτ ⋙
          mapHomotopyCategory ((ihom K).map (kappaCompactObjects.{u + 1, u, u} X τ).ι) := by
      rw [← mapHomotopyCategory_comp, hιK_πX, mapHomotopyCategory_comp]
    have hStep : (mapHomotopyCategory πX).map ((mapHomotopyCategory ιK).map φ.hom) =
        eqToHom (Functor.congr_obj hFun _) ≫
          (mapHomotopyCategory ((ihom K).map (kappaCompactObjects.{u + 1, u, u} X τ).ι)).map
            ((mapHomotopyCategory πCτ).map φ.hom) ≫
          eqToHom (Functor.congr_obj hFun _).symm :=
      Functor.congr_hom hFun φ.hom
    change (mapHomotopyCategory πX).map
      (eqToHom huX1 ≫ (mapHomotopyCategory ιK).map φ.hom ≫ eqToHom huX2) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hStep, hφProj,
      eqToHom_map, eqToHom_map, eqToHom_map]
    simp only [eqToHom_trans]
  obtain ⟨uFib⟩ := exists_strictFiber_iso_of_proj_id hπXCart qV a₁Fib a₂Fib uX huXProj
  obtain ⟨isoFib⟩ := exists_strictFiber_iso_of_same_coneBase hp q hqColim hqApex
    α₁ α₂ hα₁Colim hα₂Colim hα₁Tgt hα₂Tgt v₁.val v₂.val hα₁Apex hα₂Apex a₁Fib a₂Fib
    (hmkF_fst α₁ hα₁Tgt) (hmkF_fst α₂ hα₂Tgt) uFib
  have hSubEq := arrowClassFixedTargetSlice_eq_fullSubcategory (relativelyKappaCompactArrows X τ)
    (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hff : SimplicialMap.IsFullyFaithful
      (arrowClassFixedTargetSlice (relativelyKappaCompactArrows X τ)
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).ι := by
    rw [hSubEq]
    exact isFullyFaithful_fullSubcategory_ι (C := Fib) _
  have : (arrowClassFixedTargetSlice (relativelyKappaCompactArrows X τ)
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) : SSet.{u + 1}).Quasicategory := by
    rw [hSubEq]; exact fullSubcategory_quasicategory _
  obtain ⟨ffSub⟩ := hff.ordinary
  exact ⟨ffSub.preimageIso isoFib⟩

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphism classes of relatively `τ`-compact arrows over any fixed target `x` form a
`u`-small set. -/
private theorem small_isomorphismClasses_arrowClassFixedTargetSlice_relativelyKappaCompact
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ) (x : X _⦋0⦌) :
    Small.{u} ((hoFunctor ⋙ isomorphismClasses).obj
      (arrowClassFixedTargetSlice (relativelyKappaCompactArrows X τ)
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) : SSet.{u + 1})) := by
  let R := relativelyKappaCompactArrows X τ
  let Fib := fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Sub := arrowClassFixedTargetSlice R (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (Δ[0] : SSet.{u + 1})).1
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : Fib.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  let : Sub.toSSet.Quasicategory := by
    dsimp only [Sub]; rw [arrowClassFixedTargetSlice_eq_fullSubcategory]
    exact fullSubcategory_quasicategory _
  obtain ⟨K, hKs, q, hqColim, hqApex, hqBaseComp⟩ :=
    exists_strictColimitCone_compactBase hAcc hτ hκτ x
  let Cτ := (kappaCompactObjects.{u + 1, u, u} X τ).toSSet
  let : Cτ.Quasicategory := fullSubcategory_quasicategory _
  let hAccAll : IsAccessibleQuasicategory.{u} X := ⟨hLoc, κ, hAcc⟩
  obtain ⟨M, hMq, eM, heM⟩ := hAccAll.exists_smallModel_kappaCompactObjects τ
  let uM := (SSet.uliftFunctor.{u + 1, u}).obj M
  let : uM.Quasicategory := (quasicategory_ulift_iff M).2 hMq
  have huMSmall : FunctorToTypes.Small.{u} uM := fun _ ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  let D := (ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj uM)
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let E := (ihom K).obj ((ihom (Δ[1] : SSet.{u + 1})).obj Cτ)
  let : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  let B0 := (ihom K).obj uM
  let : B0.Quasicategory := functorSimplicialSet_quasicategory _ _
  let BCτ := (ihom K).obj Cτ
  let : BCτ.Quasicategory := functorSimplicialSet_quasicategory _ _
  let Φ : D ⟶ E := (ihom K).map ((ihom (Δ[1] : SSet.{u + 1})).map eM)
  have hΦ : categoricalEquivalences Φ := (heM.ihom_map _).ihom_map K
  let Φ₀ : B0 ⟶ BCτ := (ihom K).map eM
  have hΦ₀ : categoricalEquivalences Φ₀ := heM.ihom_map K
  let πCτ : E ⟶ BCτ := (ihom K).map (arrowEndpoint Cτ 1)
  let q₀ : K ⟶ Cτ := lift_fullSubcategory_of_vertices _ (simplicialRightConeDiagram.app K ≫ q)
    hqBaseComp
  have hq₀ : q₀ ≫ (kappaCompactObjects.{u + 1, u, u} X τ).ι =
      simplicialRightConeDiagram.app K ≫ q := SSet.Subcomplex.lift_ι _ _
  let q₀V : BCτ _⦋0⦌ := (functorSimplicialSetVertexEquiv K Cτ).symm q₀
  have hD0Small : Small.{u} (D _⦋0⦌) :=
    (small_ihom_local hKs (small_ihom_local (fun d ↦ by
      rcases d with ⟨d⟩
      let : Finite ((Δ[1] : SSet.{u + 1}).obj (op d)) :=
        Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
      infer_instance) huMSmall)) (op ⦋0⦌)
  have hB0Small : FunctorToTypes.Small.{u} B0 := small_ihom_local hKs huMSmall
  let fObj : D _⦋0⦌ → HomotopyCategory E := fun a ↦ HomotopyCategory.mk (Φ.app (op ⦋0⦌) a)
  have hHomSmall (a : D _⦋0⦌) :
      Small.{u} ((mapHomotopyCategory πCτ).obj (fObj a) ⟶ HomotopyCategory.mk q₀V) :=
    small_hom_of_categoricalEquivalences_small hB0Small hΦ₀ _ _
  let Idx := Σ a : D _⦋0⦌, (mapHomotopyCategory πCτ).obj (fObj a) ⟶ HomotopyCategory.mk q₀V
  have hIdxSmall : Small.{u} Idx := inferInstance
  have hEssΦ := ((SimplicialMap.isGeometricEquivalence_iff Φ).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hΦ)).2
  -- For each vertex `v` of `Sub`, pull `v` back along `q` to a Cartesian colimit cone `α`
  -- whose base lands in `Cτ`, then choose a representative `⟨a_v, ψ_v⟩ : Idx`.
  have hConeData (v : Sub.toSSet _⦋0⦌) :
      ∃ (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
        (α₀ : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Cτ)
        (a : D _⦋0⦌)
        (φ : fObj a ≅
          HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀)),
        IsColimitDiagram α ∧
        α ≫ arrowEndpoint X 1 = q ∧
        simplicialRightConePoint.app K ≫ α =
          SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌) v.val) ∧
        α₀ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (kappaCompactObjects.{u + 1, u, u} X τ).ι =
          simplicialRightConeDiagram.app K ≫ α ∧
        α₀ ≫ arrowEndpoint Cτ 1 = q₀ := by
    obtain ⟨α, α₀, hαColim, hαTgt, hαApex, hα₀, hα₀Tgt⟩ :=
      exists_compactBase_cone_of_rel hColim hUniv q hqColim hqApex hqBaseComp q₀ hq₀ v
    obtain ⟨aObj, ⟨φ⟩⟩ := hEssΦ.mem_essImage
      (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm α₀))
    obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective aObj
    exact ⟨α, α₀, a, φ, hαColim, hαTgt, hαApex, hα₀, hα₀Tgt⟩
  -- Build the map from isomorphism classes of `Sub` into `Idx` by choosing one vertex per class.
  let chooseV (c : (hoFunctor ⋙ isomorphismClasses).obj Sub.toSSet) : Sub.toSSet _⦋0⦌ :=
    HomotopyCategory.objEquiv (Quotient.out c)
  let coneOf : Sub.toSSet _⦋0⦌ → (simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :=
    fun v ↦ (hConeData v).choose
  let baseOf : Sub.toSSet _⦋0⦌ → (K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Cτ) :=
    fun v ↦ (hConeData v).choose_spec.choose
  let repOf : Sub.toSSet _⦋0⦌ → D _⦋0⦌ :=
    fun v ↦ (hConeData v).choose_spec.choose_spec.choose
  let isoOf : ∀ v : Sub.toSSet _⦋0⦌,
      fObj (repOf v) ≅
        HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm (baseOf v)) :=
    fun v ↦ (hConeData v).choose_spec.choose_spec.choose_spec.choose
  have hSpec (v : Sub.toSSet _⦋0⦌) := (hConeData v).choose_spec.choose_spec.choose_spec.choose_spec
  have hπw (v : Sub.toSSet _⦋0⦌) :
      (mapHomotopyCategory πCτ).obj
        (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv K _).symm (baseOf v))) =
      HomotopyCategory.mk q₀V := by
    apply HomotopyCategory.objEquiv.injective
    change πCτ.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv K _).symm (baseOf v)) = q₀V
    apply (functorSimplicialSetVertexEquiv K Cτ).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [πCτ]
    rw [functorSimplicialSetVertexEquiv_postcomp, Equiv.apply_symm_apply]
    exact (hSpec v).2.2.2.2
  let toIdx (v : Sub.toSSet _⦋0⦌) : Idx :=
    ⟨repOf v, (mapHomotopyCategory πCτ).map (isoOf v).hom ≫ eqToHom (hπw v)⟩
  refine small_of_injective (f := fun c ↦ toIdx (chooseV c)) ?_
  intro c₁ c₂ hEq
  let v₁ := chooseV c₁
  let v₂ := chooseV c₂
  have hv₁ : Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk v₁) = c₁ := by
    change Quotient.mk _ (HomotopyCategory.objEquiv.symm (HomotopyCategory.objEquiv (Quotient.out c₁))) = c₁
    rw [Equiv.symm_apply_apply, Quotient.out_eq]
  have hv₂ : Quotient.mk (isIsomorphicSetoid _) (HomotopyCategory.mk v₂) = c₂ := by
    change Quotient.mk _ (HomotopyCategory.objEquiv.symm (HomotopyCategory.objEquiv (Quotient.out c₂))) = c₂
    rw [Equiv.symm_apply_apply, Quotient.out_eq]
  rw [← hv₁, ← hv₂]
  apply Quotient.sound
  obtain ⟨φ, hφProj⟩ := exists_iso_proj_eqToHom_of_sigma_eq (mapHomotopyCategory πCτ) fObj
    (isoOf v₁) (isoOf v₂) (hπw v₁) (hπw v₂) hEq
  exact nonempty_iso_arrowClassFixedTargetSlice_of_baseIso hp q hqColim hqApex
    v₁ v₂ (coneOf v₁) (coneOf v₂) (baseOf v₁) (baseOf v₂)
    (hSpec v₁).1 (hSpec v₂).1 (hSpec v₁).2.1 (hSpec v₂).2.1
    (hSpec v₁).2.2.1 (hSpec v₂).2.2.1 (hSpec v₁).2.2.2.1 (hSpec v₂).2.2.2.1
    φ ((hπw v₁).trans (hπw v₂).symm) hφProj

/-- **Essential smallness of restricted strict arrow fibers `arrowClassFixedTargetSlice S' b`**:
in any locally small `κ`-accessible quasicategory `X` with small universal colimits, for every
regular cardinal `τ ≥ κ`, every class `S' ⊆ relativelyKappaCompactArrows X τ`, and every
point `b : Δ[0] ⟶ X`, the full subcategory `arrowClassFixedTargetSlice S' b` of the strict target
fiber `fixedTargetArrowFiber b` is essentially `u`-small. -/
theorem isEssentiallySmallQuasicategory_arrowClassFixedTargetSlice_relativelyKappaCompact
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ)
    {S' : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS' : S' ⊆ relativelyKappaCompactArrows X τ) (b : (Δ[0] : SSet.{u + 1}) ⟶ X) :
    IsEssentiallySmallQuasicategory.{u} (arrowClassFixedTargetSlice S' b : SSet.{u + 1}) := by
  obtain ⟨x, rfl⟩ : ∃ x : X _⦋0⦌, b = SSet.const x :=
    ⟨SSet.yonedaEquiv b, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
  let hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (Δ[0] : SSet.{u + 1})).1
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let FibX := fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : FibX.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  let OverX := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : OverX.Quasicategory := quasicategory_simplicialOvercategory _
  rw [arrowClassFixedTargetSlice_eq_fullSubcategory]
  refine IsEssentiallySmallQuasicategory.fullSubcategory_mono
    (Q := fun v ↦ arrowVertexEquiv X
      ((pullback.fst (arrowEndpoint X 1) (SSet.const x)).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv v)) ∈ relativelyKappaCompactArrows X τ)
    (fun _ hv ↦ hS' hv) ?_
  rw [isEssentiallySmallQuasicategory_iff_small_isomorphismClasses]
  refine ⟨?_, isLocallySmallQuasicategory_fullSubcategory ?_ _⟩
  · have hEq := arrowClassFixedTargetSlice_eq_fullSubcategory (relativelyKappaCompactArrows X τ)
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
    rw [← hEq]
    exact small_isomorphismClasses_arrowClassFixedTargetSlice_relativelyKappaCompact
      hLoc hAcc hColim hUniv hτ hκτ x
  -- `FibX` is locally `u`-small since `overcategoryToFixedTargetArrowFiber` is a categorical
  -- equivalence from the locally `u`-small quasicategory `OverX`.
  let e := overcategoryToFixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have he : categoricalEquivalences e :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const x)
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hg : categoricalEquivalences g := (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, h₂, h₁⟩
  have hOverLoc := isLocallySmallQuasicategory_simplicialOvercategory hLoc (SSet.const x)
  intro y z
  have hg' := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).1 hg).2 y z
  let : (rightMappingSpace y z).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (g.app (op ⦋0⦌) y) (g.app (op ⦋0⦌) z)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨r, hr₁, hr₂⟩ := (rightMappingInverse_iff_shared g y z).2 hg'
  obtain ⟨K, hKs, hKk, m, hm⟩ := hOverLoc (g.app (op ⦋0⦌) y) (g.app (op ⦋0⦌) z)
  exact ⟨K, hKs, hKk, m ≫ r, simplicialGeometricWeakEquivalences.comp_mem _ _ hm
    ((geometricEquivalence_iff_homotopyInverse r).2 ⟨rightMappingSpaceMap g y z, hr₂, hr₁⟩)⟩

/-- **Essential smallness of restricted slices `X_{/x}^{S'}`** (used in HTT Proposition 6.1.6.7):
in any locally small `κ`-accessible quasicategory `X` with small universal colimits, for every
regular cardinal `τ ≥ κ`, every class `S' ⊆ relativelyKappaCompactArrows X τ`, and every
object `x : X _⦋0⦌`, the full subcategory `arrowClassSlice S' x ⊆ X_{/x}` is essentially
`u`-small. -/
theorem isEssentiallySmallQuasicategory_arrowClassSlice_relativelyKappaCompact
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ)
    {S' : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS' : S' ⊆ relativelyKappaCompactArrows X τ) (x : X _⦋0⦌) :
    IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S' x : SSet.{u + 1}) := by
  have hFib : IsEssentiallySmallQuasicategory.{u}
      (arrowClassFixedTargetSlice S' (SSet.yonedaEquiv.symm x) : SSet.{u + 1}) :=
    isEssentiallySmallQuasicategory_arrowClassFixedTargetSlice_relativelyKappaCompact
      hLoc hAcc hColim hUniv hτ hκτ hS' (SSet.yonedaEquiv.symm x)
  let : (simplicialOvercategory (SSet.yonedaEquiv.symm x)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (arrowClassSlice S' x : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (Δ[0] : SSet.{u + 1})).1
  let : InnerFibration (arrowEndpoint X 1) := hp.innerFibration
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (fixedTargetArrowFiber (SSet.yonedaEquiv.symm x)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  have : (arrowClassFixedTargetSlice S' (SSet.yonedaEquiv.symm x) : SSet.{u + 1}).Quasicategory := by
    rw [arrowClassFixedTargetSlice_eq_fullSubcategory]
    exact fullSubcategory_quasicategory _
  obtain ⟨f, _, hf⟩ := exists_categoricalEquivalence_arrowClassSlice_fixedTarget S' x
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  obtain ⟨K, hKs, hKq, m, hm⟩ := hFib
  exact ⟨K, hKs, hKq, m ≫ g, categoricalEquivalences.comp_mem _ _ hm hg⟩

/-! ### Section 4: Assembly of HTT Proposition 6.1.6.7 -/

/-- A square `σ : Δ[1] ⊗ Δ[1] ⟶ Fun(Δ¹, X)` whose four boundary edges are Cartesian for
`arrowEndpoint X 1` is a Cartesian transformation. -/
private theorem isCartesianTransformation_square_of_boundary {X : SSet.{u + 1}}
    [X.Quasicategory] (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hNorth : IsCartesianEdge (arrowEndpoint X 1) (LocalMorphismClasses.squareHorizontal 0 ≫ σ))
    (hSouth : IsCartesianEdge (arrowEndpoint X 1) (LocalMorphismClasses.squareHorizontal 1 ≫ σ))
    (hWest : IsCartesianEdge (arrowEndpoint X 1) (LocalMorphismClasses.squareVertical 0 ≫ σ))
    (hEast : IsCartesianEdge (arrowEndpoint X 1) (LocalMorphismClasses.squareVertical 1 ≫ σ)) :
    IsCartesianTransformation σ := by
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have hDiag : IsCartesianEdge (arrowEndpoint X 1)
      (lift (𝟙 (Δ[1] : SSet.{u + 1})) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ σ) := by
    let tri : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] :=
      lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ tri = LocalMorphismClasses.squareVertical 0 := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective;
          ext i; fin_cases i <;> rfl)
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ tri = LocalMorphismClasses.squareHorizontal 1 := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective;
          ext i; fin_cases i <;> rfl)
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ tri =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (𝟙 (Δ[1] : SSet.{u + 1})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        (apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective;
          ext i; fin_cases i <;> rfl)
    have hFirst : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (2 : Fin 3) ≫ tri ≫ σ) := by
      rw [← Category.assoc, hd2]; exact hWest
    have hLast : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ tri ≫ σ) := by
      rw [← Category.assoc, hd0]; exact hSouth
    simpa only [← Category.assoc, hd1] using
      (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint X 1)
        (tri ≫ σ) hLast).1 hFirst
  rw [isCartesianTransformation_iff_cartesianEdges]
  intro e
  rcases LocalMorphismClasses.square_edge_cases e with ⟨v, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [SSet.const_comp]
    exact isPCartesianEdge_const (arrowEndpoint X 1) (σ.app (op ⦋0⦌) v)
  · exact hNorth
  · exact hSouth
  · exact hWest
  · exact hEast
  · exact hDiag

/-- Stability of `S_τ` under Cartesian arrow pushouts (`IsStableUnderCartesianArrowPushouts`),
from locality of `S` and HTT Lemma 6.1.6.6 (`RelativeCompactCartesianPushoutHypothesis`). -/
theorem isStableUnderCartesianArrowPushouts_relativelyKappaCompactLocalClass
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S)
    {τ : Cardinal.{u}} (h6166 : RelativeCompactCartesianPushoutHypothesis X τ) :
    LocalMorphismClasses.IsStableUnderCartesianArrowPushouts
      (relativelyKappaCompactLocalClass X S τ) := by
  intro σ hPush hNorth hWest h00 h10 h01
  obtain ⟨hSouth, hEast, h11S⟩ :=
    (hS.coproductAndPushoutDescent hColim).2 σ hPush hNorth hWest h00.1 h10.1 h01.1
  have hCart : IsCartesianTransformation σ :=
    isCartesianTransformation_square_of_boundary σ hNorth hSouth hWest hEast
  have hPushEnds : IsPushoutSquare (σ ≫ arrowEndpoint X 0) ∧
      IsPushoutSquare (σ ≫ arrowEndpoint X 1) := by
    have hEnds := (LocalMorphismClasses.isColimitDiagram_arrow_iff hColim
      (horn20RightConeIsoSquare.hom ≫ σ)).1 hPush
    exact ⟨by rw [IsPushoutSquare, ← Category.assoc]; exact hEnds.1,
      by rw [IsPushoutSquare, ← Category.assoc]; exact hEnds.2⟩
  exact ⟨hSouth, hEast, h11S, h6166 σ hCart hPushEnds h00.2 h10.2 h01.2⟩

/-- **Locality of `S_τ`** (first half of HTT Proposition 6.1.6.7): in a presentable quasicategory
`X` with universal small colimits and a local class `S`, for every regular cardinal `τ > κ` such
that `X` is `κ`-accessible and HTT Lemma 6.1.6.6 holds at rank `τ`, the class
`S_τ = S ∩ relativelyKappaCompactArrows X τ` is local. -/
theorem isLocalMorphismClass_relativelyKappaCompactLocalClass
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S)
    (h6166 : RelativeCompactCartesianPushoutHypothesis X τ) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (relativelyKappaCompactLocalClass X S τ) := by
  have hPb : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (Δ[0] : SSet.{u + 1})).1
  exact (LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent
    hPb hColim hUniv (relativelyKappaCompactLocalClass X S τ)).2
    ⟨isPullbackStableArrowClass_relativelyKappaCompactLocalClass hS.1 τ,
      isStableUnderSmallCoproducts_relativelyKappaCompactLocalClass
        hColim hAcc hUniv hτ hκτ.le hS,
      isStableUnderCartesianArrowPushouts_relativelyKappaCompactLocalClass hColim hS h6166⟩

/-- **HTT Proposition 6.1.6.7 (fixed rank `τ`).**
Let `X` be a locally small `κ`-accessible quasicategory admitting small universal colimits,
`S` a local class of morphisms in `X`, and `τ > κ` a regular cardinal. (Despite the name, no
pullback closure of `X^τ` is needed.) Given HTT Lemma 6.1.6.6 at rank `τ`
(`RelativeCompactCartesianPushoutHypothesis`)
and the limit-preservation clause of HTT Lemma 6.1.3.7 for `S_τ`
(`ArrowClassLocalityPreservesLimits`), the class `S_τ` is local, every restricted slice
`arrowClassSlice S_τ x` is essentially small, and `S_τ` admits a classifying object (via
`exists_classifyingObject_iff_local_and_essentiallySmall`). -/
theorem exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u} X)
    (hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : κ < τ)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S)
    (h6166 : RelativeCompactCartesianPushoutHypothesis X τ)
    (h6137 : ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X S τ)) :
    LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
        (relativelyKappaCompactLocalClass X S τ) ∧
      (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
        (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y := by
  have hLocSτ : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (relativelyKappaCompactLocalClass X S τ) :=
    isLocalMorphismClass_relativelyKappaCompactLocalClass
      hColim hUniv hAcc hτ hκτ hS h6166
  have hEss : ∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
      (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1}) := fun x ↦
    isEssentiallySmallQuasicategory_arrowClassSlice_relativelyKappaCompact
      hLoc hAcc hColim hUniv hτ hκτ.le (Set.inter_subset_right (s := S)) x
  have hPres : IsPresentableQuasicategory.{u, u + 1} X := ⟨⟨hLoc, κ, hAcc⟩, hColim⟩
  exact ⟨hLocSτ, hEss,
    (exists_classifyingObject_iff_local_and_essentiallySmall hPres hUniv hLocSτ.1 h6137).2
      ⟨hLocSτ, hEss⟩⟩

/-- **HTT Proposition 6.1.6.7 (cofinal existence above any cardinal cutoff `κ₀`).**
Let `X` be a presentable quasicategory in which small colimits are universal and let `S` be a
local class of morphisms in `X`. Above every cardinal cutoff `κ₀`, there exist regular cardinals
`κ < τ` with `κ₀ ≤ τ` and `ℵ₀ < τ` such that:
1. `X` is `κ`-accessible and `τ`-accessible, and `X^τ` is closed under pullbacks (unconditional);
2. `S_τ` is pullback-stable and stable under small coproducts (this needs only `κ ≤ τ`, not
   pullback closure);
3. every restricted slice `arrowClassSlice S_τ x` is essentially small (unconditional);
4. under HTT Lemma 6.1.6.6 at rank `τ`, `S_τ` is local;
5. under HTT Lemma 6.1.6.6 at rank `τ` and HTT Lemma 6.1.3.7 `(2) ↔ (3)` for `S_τ`
   (`ArrowClassLocalityPreservesLimits`), `S_τ` has a classifying object (via HTT Prop 6.1.6.3). -/
theorem exists_classifyingObject_relativelyKappaCompactLocalClass_above
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S)
    (κ₀ : Cardinal.{u}) :
    ∃ (κ τ : Cardinal.{u}), κ.IsRegular ∧ τ.IsRegular ∧ κ₀ ≤ τ ∧ κ < τ ∧
      Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      IsPullbackClosedCompactObjects X τ ∧
      IsPullbackStableArrowClass (relativelyKappaCompactLocalClass X S τ) ∧
      LocalMorphismClasses.IsStableUnderSmallCoproducts.{u + 1, u}
        (relativelyKappaCompactLocalClass X S τ) ∧
      (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
        (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
      (RelativeCompactCartesianPushoutHypothesis X τ →
        LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
          (relativelyKappaCompactLocalClass X S τ)) ∧
      (RelativeCompactCartesianPushoutHypothesis X τ →
        ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X S τ) →
        ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y) := by
  obtain ⟨κ, τ, hκReg, hτReg, hκ₀τ, hκτ, hτ₀, hAcc, hAccτ, hPull⟩ :=
    exists_regular_pullbackClosed_above hPres κ₀
  have hLoc : IsLocallySmallQuasicategory.{u} X := hPres.1.1
  have hColim : PresheafUniversalProperty.AdmitsSmallColimits.{u} X := hPres.2
  refine ⟨κ, τ, hκReg, hτReg, hκ₀τ, hκτ, hτ₀, hAcc, hAccτ, hPull,
    isPullbackStableArrowClass_relativelyKappaCompactLocalClass hS.1 τ,
    isStableUnderSmallCoproducts_relativelyKappaCompactLocalClass
      hColim hAcc hUniv hτReg hκτ.le hS,
    fun x ↦ isEssentiallySmallQuasicategory_arrowClassSlice_relativelyKappaCompact
      hLoc hAcc hColim hUniv hτReg hκτ.le (Set.inter_subset_right (s := S)) x,
    fun h6166 ↦ isLocalMorphismClass_relativelyKappaCompactLocalClass
      hColim hUniv hAcc hτReg hκτ hS h6166,
    fun h6166 h6137 ↦
      (exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed
        hLoc hColim hUniv hAcc hτReg hκτ hS h6166 h6137).2.2⟩

/-- **HTT Proposition 6.1.6.7 (threshold form for all sufficiently large regular `τ ≫ κ`).**
In any presentable quasicategory `X` with universal small colimits and any local class `S`, there
exist a regular accessibility rank `κ` of `X` and a cutoff `σ` such that for **every** uncountable
regular cardinal `τ ≥ σ` sharply above `κ` (`HasSharpCardinalBound κ τ`), `κ < τ`, `X^τ` is
pullback-closed, `S_τ` is pullback-stable, coproduct-stable, and has essentially small restricted
slices unconditionally, and `S_τ` is local and admits a classifying object given HTT Lemma 6.1.6.6
at rank `τ` and HTT Lemma 6.1.3.7 `(2) ↔ (3)` (`ArrowClassLocalityPreservesLimits`) for `S_τ`. -/
theorem exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S) :
    ∃ (κ σ : Cardinal.{u}), κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ ∧
      ∀ {τ : Cardinal.{u}}, τ.IsRegular → Cardinal.aleph0 < τ → σ ≤ τ →
        HasSharpCardinalBound κ τ →
        κ < τ ∧
        IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
        IsPullbackClosedCompactObjects X τ ∧
        IsPullbackStableArrowClass (relativelyKappaCompactLocalClass X S τ) ∧
        LocalMorphismClasses.IsStableUnderSmallCoproducts.{u + 1, u}
          (relativelyKappaCompactLocalClass X S τ) ∧
        (∀ x : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u}
          (arrowClassSlice (relativelyKappaCompactLocalClass X S τ) x : SSet.{u + 1})) ∧
        (RelativeCompactCartesianPushoutHypothesis X τ →
          LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
            (relativelyKappaCompactLocalClass X S τ)) ∧
        (RelativeCompactCartesianPushoutHypothesis X τ →
          ArrowClassLocalityPreservesLimits (relativelyKappaCompactLocalClass X S τ) →
          ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactLocalClass X S τ) y) := by
  obtain ⟨⟨hLoc, κ, hAcc⟩, hColim⟩ := hPres
  have hAcc' := hAcc
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc'
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  obtain ⟨σB, _, _, hBsmall⟩ := exists_isKappaSmall_of_small B
  refine ⟨κ, max (Order.succ κ) σB, hCol.isRegular, hAcc, fun {τ} hτReg hτ₀ hστ hSharp ↦ ?_⟩
  have hκτ : κ < τ := lt_of_lt_of_le (Order.lt_succ κ) (le_trans (le_max_left _ _) hστ)
  have hBτ : IsKappaSmall B τ :=
    lt_of_lt_of_le hBsmall (Cardinal.lift_le.2 (le_trans (le_max_right _ _) hστ))
  have hPull : IsPullbackClosedCompactObjects X τ :=
    isPullbackClosedCompactObjects_of_sharp hCol hτReg hτ₀ hSharp hBτ f hf hComp hGen
  refine ⟨hκτ, hAcc.of_hasSharpCardinalBound hτReg hSharp, hPull,
    isPullbackStableArrowClass_relativelyKappaCompactLocalClass hS.1 τ,
    isStableUnderSmallCoproducts_relativelyKappaCompactLocalClass
      hColim hAcc hUniv hτReg hκτ.le hS,
    fun x ↦ isEssentiallySmallQuasicategory_arrowClassSlice_relativelyKappaCompact
      hLoc hAcc hColim hUniv hτReg hκτ.le (Set.inter_subset_right (s := S)) x,
    fun h6166 ↦ isLocalMorphismClass_relativelyKappaCompactLocalClass
      hColim hUniv hAcc hτReg hκτ hS h6166,
    fun h6166 h6137 ↦
      (exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed
        hLoc hColim hUniv hAcc hτReg hκτ hS h6166 h6137).2.2⟩

end

end HigherToposTheory
