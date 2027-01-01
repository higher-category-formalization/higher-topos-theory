module

public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.CompactSubobjectStability
public import HigherToposTheory.Chapter6.SmallColimitDescent

import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Deriving Cartesian colimit legs from sufficiently compact classifiers (reverse HTT 6.1.6.8)

Direct backward descent receiver for **HTT Proposition 6.1.6.8**
([April 9, 2017 edition, printed p. 570 / PDF p. 588](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=588)),
supplying small-colimit descent and `HasCartesianArrowPushouts X` directly from presentability,
universal small colimits, and classifying objects for relatively `κ`-compact morphisms at all
sufficiently large regular cardinals `κ ≥ κ₀`, without assuming an ambient `∞`-topos or general
local-class classifier existence.

## Main results

1. **Pullback stability and common sharp compactness rank
   (`relativelyKappaCompactArrows`, `isPullbackStableArrowClass_relativelyKappaCompactArrows`,
   `isRelativelyKappaCompact_of_compactEndpoints`,
   `exists_common_relativelyKappaCompact_rank`)**:
   - In any quasicategory `X`, the class `{f | IsRelativelyKappaCompact κ f}` is stable under
     pullback (`IsPullbackStableArrowClass`) by extending adjacent pullback squares across
     `Δ[2] ⊗ Δ[1]` and applying `isPullbackSquare_left_iff_outer_of_right`.
   - Given `IsPresentableQuasicategoryAtSuccessor.{u} X`, a cutoff `κ₀ : Cardinal.{u}`, and any
     `u`-small arrow diagram `d : K ⟶ Fun(Δ¹, X)`, choosing `τ = Order.succ (2 ^ μ)` above `ℵ₀`,
     `κ₀`, the accessibility rank, the generator size, and the endpoint compactness ranks of all
     vertices of `K` produces a single regular cardinal `τ ≥ κ₀` at which every arrow `d(k)` lies
     in `relativelyKappaCompactArrows X τ` (via `IsKappaCompactObject.of_isLimitDiagram_finite` on
     `horn22LeftConeIsoSquare.hom ≫ P`).
2. **Classifier-to-Cartesian-cone receiver (`exists_cartesianRightCone_of_classifyingObject`,
   `isCartesianTransformation_of_classifyingObject`)**:
   - For any pullback-stable arrow class `S` admitting a classifying object `y`, any diagram
     `d : K ⟶ Fun(Δ¹, X)` of arrows in `S` with Cartesian edges lifts strictly to
     `arrowClassPullbackSubcategory S` and extends to a right cone `c` whose apex is final
     (`SimplicialMap.IsHFinal`) and whose projected edges in `Fun(Δ¹, X)` are all Cartesian.
   - Comparing any colimit cone `α` of `d` against `c` via `exists_joinInterval_of_isColimitDiagram`
     and `SmallColimitDescent.detectsCartesianOnLegs_of_universal` makes the apex comparison edge
     Cartesian, and cancelling the two Cartesian faces of the vertex-interval triangle via
     `isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last` proves every leg of `α` is
     Cartesian (`IsCartesianTransformation α`).
3. **Cartesian colimit legs, small-colimit descent, and `HasCartesianArrowPushouts`
   (`isCartesianTransformation_of_sufficientlyCompactClassifiers`,
   `isColimitDiagram_iff_isCartesianTransformation_of_sufficientlyCompactClassifiers`,
   `hasCartesianArrowPushouts_of_sufficientlyCompactClassifiers`)**:
   - Combining the common rank bound with the generic classifier receiver proves that every small
     colimit cone of arrows with Cartesian base is Cartesian, deducing both small-colimit descent
     and `HasCartesianArrowPushouts X` via
     `SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_descent`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### 1. Pullback stability of `IsRelativelyKappaCompact` -/

/-- The class of relatively `κ`-compact morphisms in `X : SSet.{u + 1}` (HTT Definition 6.1.6.4). -/
abbrev relativelyKappaCompactArrows (X : SSet.{u + 1}) (κ : Cardinal.{u}) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ X) :=
  Set.ofPred fun f ↦ IsRelativelyKappaCompact.{u + 1, u, u} κ f

private theorem arrowClassEdge_eq_zero {X : SSet.{w}}
    (F : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      SSet.ι₁ ≫ uncurry F := by
  let point : (𝟙_ SSet.{w}) ⟶ (Δ[0] : SSet.{w}) := stdSimplex.isTerminalObj₀.from _
  have hp : point.app (op ⦋0⦌) PUnit.unit = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{w})) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h : (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      point ≫ stdSimplex.δ (0 : Fin 2) ≫ F := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (stdSimplex.δ (0 : Fin 2) ≫ F).app (op ⦋0⦌) (point.app (op ⦋0⦌) PUnit.unit)
    rw [hp, ← SSet.yonedaEquiv_comp, Category.id_comp]
  change uncurry' ((SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F))) = _
  rw [h, uncurry', uncurry_natural_left, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem horizontalArrowDiagram_target {X : SSet.{w}} (P : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      horizontalArrowDiagram P)) =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{w}) ≫ P := by
  rw [arrowClassEdge_eq_zero]
  have hEq : uncurry (horizontalArrowDiagram P) = (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ P :=
    (SymmetricCategory.symmetry_assoc (Δ[1] : SSet.{w}) Δ[1] _).symm.trans
      (congrArg ((β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ ·) (uncurry_horizontalArrowDiagram P))
  rw [hEq, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]

private theorem outerSquare_rightSide :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{w}) ≫ outerSquareInclusion =
      leftCylinderEndpoint 1 (Δ[1] : SSet.{w}) ≫ rightSquareInclusion := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [outerSquareInclusion, rightSquareInclusion, leftCylinderEndpoint]
  congr 1

private theorem leftSquare_bottomLeft_eq_outer :
    stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ ≫ leftSquareInclusion) =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₁ ≫ outerSquareInclusion.{w}) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftSquareInclusion, outerSquareInclusion, SSet.ι₁]
  exact (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)).symm

private theorem leftSquare_topLeft_eq_outer :
    stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ ≫ leftSquareInclusion) =
      stdSimplex.δ (1 : Fin 2) ≫ (SSet.ι₀ ≫ outerSquareInclusion.{w}) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftSquareInclusion, outerSquareInclusion, SSet.ι₀]
  exact (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 1)).symm

/-- For any quasicategory `X` and cardinal `κ`, the class of arrows satisfying
`IsRelativelyKappaCompact.{w, u, v} κ` is stable under pullback (`IsPullbackStableArrowClass`). -/
theorem isPullbackStableArrowClass_isRelativelyKappaCompact {X : SSet.{w}} [X.Quasicategory]
    (κ : Cardinal.{u}) :
    IsPullbackStableArrowClass
      (Set.ofPred fun f : (Δ[1] : SSet.{w}) ⟶ X ↦ IsRelativelyKappaCompact.{w, u, v} κ f) := by
  let : ((ihom (Δ[1] : SSet.{w})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro F hFLim h0 Q hQRight hQPull hQZ
  let R : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X := (β_ (Δ[1] : SSet.{w}) Δ[1]).hom ≫ uncurry F
  have hRDiag : horizontalArrowDiagram R = F := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[1] : SSet.{w}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram R
  have hRPull : IsPullbackSquare R := by
    rw [← isCartesianEdge_horizontalArrowDiagram_iff, hRDiag,
      isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    exact hFLim
  let g := horizontalArrowDiagram Q
  have hgTarget : stdSimplex.δ (0 : Fin 2) ≫ g = stdSimplex.δ (1 : Fin 2) ≫ F := by
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv X).injective
    rw [horizontalArrowDiagram_target, hQRight]
  let a := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)
  let b := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)
  let c := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)
  let eg : ((ihom (Δ[1] : SSet.{w})).obj X).Edge a b :=
    SSet.Edge.mk (SSet.yonedaEquiv g)
      (stdSimplex.yonedaEquiv_δ_comp g 1).symm
      ((stdSimplex.yonedaEquiv_δ_comp g 0).symm.trans (congrArg SSet.yonedaEquiv hgTarget))
  let eF : ((ihom (Δ[1] : SSet.{w})).obj X).Edge b c :=
    SSet.Edge.mk (SSet.yonedaEquiv F)
      (stdSimplex.yonedaEquiv_δ_comp F 1).symm
      (stdSimplex.yonedaEquiv_δ_comp F 0).symm
  obtain ⟨ec, hec⟩ := exists_edge_of_homotopyCategory_hom
    (HomotopyCategory.homMk eg ≫ HomotopyCategory.homMk eF)
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hec.symm
  let U : (Δ[2] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X := SSet.yonedaEquiv.symm cs.simplex
  have hU₂ : stdSimplex.δ (2 : Fin 3) ≫ U = g := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₂]
    rfl
  have hU₀ : stdSimplex.δ (0 : Fin 3) ≫ U = F := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, cs.d₀]
    rfl
  let P : (Δ[2] : SSet.{w}) ⊗ Δ[1] ⟶ X := (β_ (Δ[2] : SSet.{w}) Δ[1]).hom ≫ uncurry U
  have hPDiag : horizontalArrowDiagram P = U := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[2] : SSet.{w}) Δ[1]).hom).1
    exact uncurry_horizontalArrowDiagram P
  have hLeft : leftSquareInclusion ≫ P = Q := by
    have he : horizontalArrowDiagram (leftSquareInclusion ≫ P) = horizontalArrowDiagram Q := by
      change horizontalArrowDiagram ((stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{w})) ≫ P) = _
      rw [horizontalArrowDiagram_comp, hPDiag, hU₂]
    rw [← uncurry_horizontalArrowDiagram (leftSquareInclusion ≫ P), he,
      uncurry_horizontalArrowDiagram]
  have hRight : rightSquareInclusion ≫ P = R := by
    have he : horizontalArrowDiagram (rightSquareInclusion ≫ P) = horizontalArrowDiagram R := by
      change horizontalArrowDiagram ((stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{w})) ≫ P) = _
      rw [horizontalArrowDiagram_comp, hPDiag, hU₀, hRDiag]
    rw [← uncurry_horizontalArrowDiagram (rightSquareInclusion ≫ P), he,
      uncurry_horizontalArrowDiagram]
  let O : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X := outerSquareInclusion ≫ P
  have hOPull : IsPullbackSquare O :=
    (isPullbackSquare_left_iff_outer_of_right P (hRight.symm ▸ hRPull)).1 (hLeft.symm ▸ hQPull)
  have hORight : leftCylinderEndpoint 1 (Δ[1] : SSet.{w}) ≫ O =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) := by
    dsimp only [O]
    rw [← Category.assoc, outerSquare_rightSide, Category.assoc, hRight,
      ← horizontalArrowDiagram_target, hRDiag]
  have atZero {m₁ m₂ : (Δ[1] : SSet.{w}) ⟶ X}
      (h : stdSimplex.δ (1 : Fin 2) ≫ m₁ = stdSimplex.δ (1 : Fin 2) ≫ m₂) :
      m₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        m₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    have he := congrArg SSet.yonedaEquiv h
    simpa only [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] using he
  have hBottom : (SSet.ι₁ ≫ Q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (SSet.ι₁ ≫ O).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    apply atZero
    rw [← hLeft]
    dsimp only [O]
    simp only [← Category.assoc]
    exact congrArg (· ≫ P) (by simpa only [Category.assoc] using leftSquare_bottomLeft_eq_outer.{w})
  have hTop : (SSet.ι₀ ≫ Q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (SSet.ι₀ ≫ O).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    apply atZero
    rw [← hLeft]
    dsimp only [O]
    simp only [← Category.assoc]
    exact congrArg (· ≫ P) (by simpa only [Category.assoc] using leftSquare_topLeft_eq_outer.{w})
  rw [hTop]
  exact h0 O hORight hOPull (hBottom ▸ hQZ)

/-- Specialization of `isPullbackStableArrowClass_isRelativelyKappaCompact` to
`relativelyKappaCompactArrows X κ`. -/
theorem isPullbackStableArrowClass_relativelyKappaCompactArrows {X : SSet.{u + 1}}
    [X.Quasicategory] (κ : Cardinal.{u}) :
    IsPullbackStableArrowClass (relativelyKappaCompactArrows X κ) :=
  isPullbackStableArrowClass_isRelativelyKappaCompact κ

/-! ### 2. Common sharp rank bound for small diagrams of arrows -/

private theorem simplicialJoinInl_ne_inr {A B : SSet.{w}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (simplicialJoinInl A B).app (op ⦋0⦌) a ≠ (simplicialJoinInr A B).app (op ⦋0⦌) b := by
  let tA := stdSimplex.isTerminalObj₀.from A
  let tB := stdSimplex.isTerminalObj₀.from B
  let π : simplicialJoin A B ⟶ (Δ[1] : SSet.{w}) :=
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
    rw [hx]
    rfl
  have hR : stdSimplex.obj₀Equiv (π.app (op ⦋0⦌) ((simplicialJoinInr A B).app (op ⦋0⦌) b)) = 1 := by
    change stdSimplex.obj₀Equiv (((simplicialJoinInr A B ≫
      simplicialJoinBifunctor.map (tA ×ₘ tB) ≫ (simplicialJoinStdIso 0 0).hom).app (op ⦋0⦌)) b) = 1
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, simplicialJoinStdIso_inr]
    have hy : tB.app (op ⦋0⦌) b = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change stdSimplex.obj₀Equiv ((stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)).app
      (op ⦋0⦌) (tB.app (op ⦋0⦌) b)) = 1
    rw [hy]
    rfl
  exact absurd (hL.symm.trans (hπ.trans hR)) (by decide)

private def horn22Vertex (k : Fin 3) : (Λ[2, 2] : SSet.{w}) _⦋0⦌ :=
  match k with
  | 0 => SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  | 1 => SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  | 2 => SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)

private theorem horn22_vertex_cases (v : (Λ[2, 2] : SSet.{w}) _⦋0⦌) :
    ∃ k : Fin 3, v = horn22Vertex k := by
  obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective v.val
  refine ⟨k, Subtype.ext (hk.symm.trans ?_)⟩
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  fin_cases k <;> rfl

private theorem yonedaEquiv_zero_app {X : SSet.{w}} (f : (Δ[0] : SSet.{w}) ⟶ X)
    (x : (Δ[0] : SSet.{w}) _⦋0⦌) :
    SSet.yonedaEquiv f = f.app (op ⦋0⦌) x := by
  have h : SSet.const x ≫ f = f := by
    rw [show (SSet.const x : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.{w}.hom_ext (SSet.const x) (𝟙 _), Category.id_comp]
  exact (congrArg SSet.yonedaEquiv h.symm).trans (by rw [SSet.const_comp, SSet.yonedaEquiv_const])

private theorem const_app_zero {X Y : SSet.{w}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  let cx : (Δ[0] : SSet.{w}) ⟶ X := SSet.const x
  let cy : X ⟶ Y := SSet.const y
  have h := yonedaEquiv_zero_app (cx ≫ cy) (stdSimplex.obj₀Equiv.symm 0)
  have hL : SSet.yonedaEquiv (cx ≫ cy) = y := by
    dsimp only [cx, cy]
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  have hR : (cx ≫ cy).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = cy.app (op ⦋0⦌) x := by
    change cy.app (op ⦋0⦌) (cx.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [← yonedaEquiv_zero_app cx (stdSimplex.obj₀Equiv.symm 0)]
    dsimp only [cx]
    rw [SSet.yonedaEquiv_const]
  exact hR.symm.trans (h.symm.trans hL)

private theorem leftCylinderEndpoint_app_zero (i j : Fin 2) :
    (leftCylinderEndpoint i (Δ[1] : SSet.{w})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex i j :=
  Prod.ext (const_app_zero (stdSimplex.obj₀Equiv.symm i) (stdSimplex.obj₀Equiv.symm j)) rfl

private theorem ι₀_app_zero (j : Fin 2) :
    (SSet.ι₀ : (Δ[1] : SSet.{w}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex j 0 :=
  Prod.ext rfl (const_app_zero (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm j))

private theorem ι₁_app_zero (j : Fin 2) :
    (SSet.ι₁ : (Δ[1] : SSet.{w}) ⟶ Δ[1] ⊗ Δ[1]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      squareShapeVertex j 1 :=
  Prod.ext rfl (const_app_zero (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm j))

private theorem horn22LeftConeIsoSquare_inr_comp :
    simplicialJoinInr (Δ[0] : SSet.{w}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom =
      productSquareCospan ≫ (β_ (Δ[1] : SSet.{w}) Δ[1]).hom :=
  (congrArg (simplicialJoinInr (Δ[0] : SSet.{w}) Λ[2, 2] ≫ ·)
    horn22LeftConeIsoSquare_hom_eq).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (β_ (Δ[1] : SSet.{w}) Δ[1]).hom) productSquareCospan_eq))

private theorem horn22LeftConeIsoSquare_inr_vertex (k : Fin 3) :
    (simplicialJoinInr (Δ[0] : SSet.{w}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)
      (horn22Vertex k) =
      match k with
      | 0 => squareShapeVertex 1 0
      | 1 => squareShapeVertex 0 1
      | 2 => squareShapeVertex 1 1 := by
  fin_cases k
  · change ((SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{w}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [horn22LeftConeIsoSquare_inr_comp, ← Category.assoc, productSquareCospan_first,
      ι₁_braiding_eq_leftCylinderEndpoint]
    exact leftCylinderEndpoint_app_zero 1 0
  · change ((SSet.horn₂₂.ι₁₂ ≫ simplicialJoinInr (Δ[0] : SSet.{w}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [horn22LeftConeIsoSquare_inr_comp, ← Category.assoc, productSquareCospan_second]
    have hLift : CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{w}) ⟶ Δ[1]) (𝟙 Δ[1]) ≫
        (β_ (Δ[1] : SSet.{w}) Δ[1]).hom = SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [hLift]
    exact ι₁_app_zero 0
  · change ((SSet.horn₂₂.ι₀₂ ≫ simplicialJoinInr (Δ[0] : SSet.{w}) Λ[2, 2] ≫
      horn22LeftConeIsoSquare.hom).app (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 1) = _
    rw [horn22LeftConeIsoSquare_inr_comp, ← Category.assoc, productSquareCospan_first,
      ι₁_braiding_eq_leftCylinderEndpoint]
    exact leftCylinderEndpoint_app_zero 1 1

private theorem horn22LeftConeIsoSquare_apex_vertex :
    horn22LeftConeIsoSquare.{w}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2]) =
      squareShapeVertex 0 0 := by
  have hApexEq : simplicialLeftConeVertex (Λ[2, 2] : SSet.{w}) =
      (simplicialJoinInl (Δ[0] : SSet.{w}) Λ[2, 2]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) :=
    yonedaEquiv_zero_app (simplicialJoinInl (Δ[0] : SSet.{w}) Λ[2, 2])
      (stdSimplex.obj₀Equiv.symm 0)
  let w₀ := horn22LeftConeIsoSquare.{w}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2])
  obtain ⟨ia, ha⟩ := stdSimplex.obj₀Equiv.symm.surjective w₀.1
  obtain ⟨ib, hb⟩ := stdSimplex.obj₀Equiv.symm.surjective w₀.2
  have hw₀ : w₀ = squareShapeVertex ia ib := Prod.ext ha.symm hb.symm
  have hInj : Function.Injective (horn22LeftConeIsoSquare.{w}.hom.app (op ⦋0⦌)) :=
    (ConcreteCategory.bijective_of_isIso (horn22LeftConeIsoSquare.{w}.hom.app (op ⦋0⦌))).1
  fin_cases ia <;> fin_cases ib
  · exact hw₀
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex.{w} 1).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr _ _ hEq
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex.{w} 0).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr _ _ hEq
  · exfalso
    have hEq := hInj (hw₀.trans (horn22LeftConeIsoSquare_inr_vertex.{w} 2).symm)
    rw [hApexEq] at hEq
    exact simplicialJoinInl_ne_inr _ _ hEq

/-- Under a sharp compact-generator presentation at an uncountable regular cardinal `τ`, any arrow
`f : Δ[1] ⟶ X` whose source and target are `τ`-compact is relatively `τ`-compact
(`IsRelativelyKappaCompact.{u + 1, u, u} τ f`). -/
theorem isRelativelyKappaCompact_of_compactEndpoints {X B : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    {ρ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X ρ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hρτ : HasSharpCardinalBound ρ τ)
    (hBsmall : IsKappaSmall B τ) (g : B ⟶ X) (hg : SimplicialMap.IsFullyFaithful g)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} ρ (g.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (_ : IsKappaFiltered J ρ) (d : J ⟶ B) (c : simplicialRightCone J ⟶ X),
      simplicialRightConeDiagram.app J ≫ c = d ≫ g ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
        SSet.HomotopyCategory.mk x))
    (f : (Δ[1] : SSet.{u + 1}) ⟶ X)
    (hSrc : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hTgt : IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsRelativelyKappaCompact.{u + 1, u, u} τ f := by
  intro P hPRight hPPull hPLow
  let c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ X := horn22LeftConeIsoSquare.hom ≫ P
  have hBase (v : (Λ[2, 2] : SSet.{u + 1}) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialLeftConeDiagram.app Λ[2, 2] ≫ c).app (op ⦋0⦌) v) := by
    obtain ⟨k, rfl⟩ := horn22_vertex_cases v
    have hVal : ((simplicialLeftConeDiagram.app Λ[2, 2] ≫ c).app (op ⦋0⦌) (horn22Vertex k)) =
        P.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) Λ[2, 2] ≫
            horn22LeftConeIsoSquare.hom).app (op ⦋0⦌) (horn22Vertex k)) := rfl
    rw [hVal, horn22LeftConeIsoSquare_inr_vertex]
    fin_cases k
    · have h10 : P.app (op ⦋0⦌) (squareShapeVertex 1 0) =
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← hPRight, ← leftCylinderEndpoint_app_zero 1 0]
        rfl
      rwa [h10]
    · have h01 : P.app (op ⦋0⦌) (squareShapeVertex 0 1) =
          (SSet.ι₁ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        rw [← ι₁_app_zero 0]
        rfl
      rwa [h01]
    · have h11 : P.app (op ⦋0⦌) (squareShapeVertex 1 1) =
          f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        rw [← hPRight, ← leftCylinderEndpoint_app_zero 1 1]
        rfl
      rwa [h11]
  have hApexComp : IsKappaCompactObject.{u + 1, u, u} τ
      (c.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2])) :=
    IsKappaCompactObject.of_isLimitDiagram_finite
      hCol hτ hτ₀ hρτ hBsmall g hg hComp hGen c hPPull hBase
  have hApexEq : c.app (op ⦋0⦌) (simplicialLeftConeVertex Λ[2, 2]) =
      (SSet.ι₀ ≫ P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    change P.app (op ⦋0⦌) (horn22LeftConeIsoSquare.hom.app (op ⦋0⦌)
      (simplicialLeftConeVertex Λ[2, 2])) = _
    rw [horn22LeftConeIsoSquare_apex_vertex, ← ι₀_app_zero 0]
    rfl
  rwa [← hApexEq]

/-- In a `κ`-accessible quasicategory `X : SSet.{u + 1}`, for every cutoff `σ` and every `u`-small
diagram `d : K ⟶ Fun(Δ¹, X)`, there is an uncountable regular cardinal `τ ≥ σ`, sharply larger
than `κ`, at which every arrow of `d` is relatively `τ`-compact. -/
theorem exists_sharp_relativelyKappaCompact_rank {X K : SSet.{u + 1}}
    [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (σ : Cardinal.{u}) (d : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧ σ ≤ τ ∧
      HasSharpCardinalBound κ τ ∧
      ∀ k : K _⦋0⦌, arrowVertexEquiv X (d.app (op ⦋0⦌) k) ∈ relativelyKappaCompactArrows X τ := by
  have hAcc' := hAcc
  obtain ⟨hCol, B, hBq, hSmallB, g, hg, hComp, hGen⟩ := hAcc'
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  let : Small.{u} (K _⦋0⦌) := inferInstanceAs (Small.{u} (K.obj (op ⦋0⦌)))
  obtain ⟨σB, _, _, hBsmall⟩ := exists_isKappaSmall_of_small B
  let fk (k : K _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ X := arrowVertexEquiv X (d.app (op ⦋0⦌) k)
  have hSrcRank (k : K _⦋0⦌) :=
    hAcc.exists_compact_rank ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hTgtRank (k : K _⦋0⦌) :=
    hAcc.exists_compact_rank ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  let rSrc (k : K _⦋0⦌) : Cardinal.{u} := (hSrcRank k).choose
  let rTgt (k : K _⦋0⦌) : Cardinal.{u} := (hTgtRank k).choose
  let supK : Cardinal.{u} :=
    ⨆ s : Shrink.{u} (K _⦋0⦌),
      max (rSrc ((equivShrink.{u} (K _⦋0⦌)).symm s))
        (rTgt ((equivShrink.{u} (K _⦋0⦌)).symm s))
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max σ (max κ (max σB supK)))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hμτ : μ ≤ τ := le_trans (Cardinal.cantor μ).le (Order.le_succ _)
  have hτReg : τ.IsRegular :=
    Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hτ₀ : Cardinal.aleph0 < τ :=
    lt_of_le_of_lt (le_trans hμ₀ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hστ : σ ≤ τ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hμτ
  have hκμ : κ ≤ μ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hκτ : HasSharpCardinalBound κ τ := hasSharpCardinalBound_succ_two_pow hκμ hμ₀
  have hσBτ : σB ≤ τ :=
    le_trans
      (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hμτ
  have hBτ : IsKappaSmall B τ := lt_of_lt_of_le hBsmall (Cardinal.lift_le.2 hσBτ)
  have hsupKτ : supK ≤ τ :=
    le_trans
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hμτ
  refine ⟨τ, hτReg, hτ₀, hστ, hκτ, fun k ↦ ?_⟩
  have hkEq : k = (equivShrink.{u} (K _⦋0⦌)).symm (equivShrink.{u} (K _⦋0⦌) k) :=
    ((equivShrink.{u} (K _⦋0⦌)).symm_apply_apply k).symm
  have hMaxLe : max (rSrc k) (rTgt k) ≤ supK := by
    conv_lhs => rw [hkEq]
    exact le_ciSup Cardinal.bddAbove_of_small (equivShrink.{u} (K _⦋0⦌) k)
  have hSrcτ : IsKappaCompactObject.{u + 1, u, u} τ
      ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    (hSrcRank k).choose_spec.2.2.of_le hτReg
      (le_trans (le_trans (le_max_left _ _) hMaxLe) hsupKτ)
  have hTgtτ : IsKappaCompactObject.{u + 1, u, u} τ
      ((fk k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
    (hTgtRank k).choose_spec.2.2.of_le hτReg
      (le_trans (le_trans (le_max_right _ _) hMaxLe) hsupKτ)
  exact isRelativelyKappaCompact_of_compactEndpoints
    hCol hτReg hτ₀ hκτ hBτ g hg hComp hGen (fk k) hSrcτ hTgtτ

/-- **Simultaneous relative-compactness rank for any small arrow diagram**: in a presentable
quasicategory `X : SSet.{u + 1}`, given any cutoff `κ₀ : Cardinal.{u}` and any `u`-small diagram
`d : K ⟶ Fun(Δ¹, X)`, there exists a single uncountable regular cardinal `τ ≥ κ₀` at which `X` is
`τ`-accessible and every vertex arrow of `d` lies in `relativelyKappaCompactArrows X τ`. -/
theorem exists_common_relativelyKappaCompact_rank {X K : SSet.{u + 1}}
    [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (κ₀ : Cardinal.{u}) (d : K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ₀ ≤ τ ∧ Cardinal.aleph0 < τ ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      ∀ k : K _⦋0⦌, arrowVertexEquiv X (d.app (op ⦋0⦌) k) ∈ relativelyKappaCompactArrows X τ := by
  obtain ⟨_, ρ, hAcc⟩ := hPres
  obtain ⟨τ, hτReg, hτ₀, hκ₀τ, hρτ, hdτ⟩ :=
    exists_sharp_relativelyKappaCompact_rank hAcc κ₀ d
  exact ⟨τ, hτReg, hκ₀τ, hτ₀, hAcc.of_hasSharpCardinalBound hτReg hρτ, hdτ⟩

/-! ### 3. Classifier-to-Cartesian-cone receiver and apex-edge cancellation -/

private theorem coneVertex_joinInterval_eq {K C : SSet.{w}} {d : K ⟶ C}
    (z : (Δ[1] : SSet.{w}) ⟶ simplicialUndercategory d) (i : Fin 2) :
    (simplicialUndercategoryVertexEquiv d
      (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z))).val =
      joinIntervalConeInclusion K i ≫ (simplicialUndercategoryHomEquiv d Δ[1] z).val := by
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
  exact simplicialUndercategoryHomEquiv_naturality d (stdSimplex.δ i.rev) z

private theorem exists_joinInterval_of_colimitCone {K C : SSet.{w}} {d : K ⟶ C}
    (q₀ q₁ : simplicialRightCone K ⟶ C)
    (h₀ : simplicialJoinInl K Δ[0] ≫ q₀ = d) (h₁ : simplicialJoinInl K Δ[0] ≫ q₁ = d)
    (hq₀ : IsColimitDiagram q₀) :
    ∃ q : simplicialJoin K (Δ[1] : SSet.{w}) ⟶ C,
      joinIntervalConeInclusion K 0 ≫ q = q₀ ∧ joinIntervalConeInclusion K 1 ≫ q = q₁ := by
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨q₀, h₀⟩
  let y := (simplicialUndercategoryVertexEquiv d).symm ⟨q₁, h₁⟩
  have hx := (isInfinityColimit_iff_isColimitDiagram d x).2 (by simpa [x] using hq₀)
  obtain ⟨e, he₀, he₁⟩ := IsInitial.exists_hom hx y
  let z : (Δ[1] : SSet.{w}) ⟶ simplicialUndercategory d := SSet.yonedaEquiv.symm e
  refine ⟨(simplicialUndercategoryHomEquiv d Δ[1] z).val, ?_, ?_⟩
  · rw [← coneVertex_joinInterval_eq]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₀, x]
  · rw [← coneVertex_joinInterval_eq]
    simp [z, stdSimplex.yonedaEquiv_δ_comp, he₁, y]

private theorem mixedEdge_eq {K L : SSet.{w}} (x : K _⦋0⦌) (y : L _⦋0⦌) :
    CartesianEdgeColimits.mixedEdge x y =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const x ×ₘ SSet.const y) := by
  let x₀ : (Δ[0] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hId₀ : (SSet.const x₀ : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.{w}.hom_ext _ _
  have hUnit : CartesianEdgeColimits.mixedEdge x₀ x₀ = (simplicialJoinStdIso.{w} 0 0).inv := by
    apply (cancel_mono (simplicialJoinStdIso.{w} 0 0).hom).1
    rw [Iso.inv_hom_id]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    · have h1 : stdSimplex.δ (1 : Fin 2) ≫ CartesianEdgeColimits.mixedEdge x₀ x₀ ≫
          (simplicialJoinStdIso.{w} 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
        rw [← Category.assoc, CartesianEdgeColimits.mixedEdge_source, hId₀, Category.id_comp,
          simplicialJoinStdIso_inl]
        change stdSimplex.map _ = stdSimplex.map _
        congr 1
        decide
      have h1' := congrArg (fun g : (Δ[0] : SSet.{w}) ⟶ Δ[0 + 0 + 1] ↦ (SSet.yonedaEquiv g) 0) h1
      rw [stdSimplex.yonedaEquiv_δ_comp] at h1'
      exact h1'
    · have h0 : stdSimplex.δ (0 : Fin 2) ≫ CartesianEdgeColimits.mixedEdge x₀ x₀ ≫
          (simplicialJoinStdIso.{w} 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
        rw [← Category.assoc, CartesianEdgeColimits.mixedEdge_target, hId₀, Category.id_comp,
          simplicialJoinStdIso_inr]
        change stdSimplex.map _ = stdSimplex.map _
        congr 1
        decide
      have h0' := congrArg (fun g : (Δ[0] : SSet.{w}) ⟶ Δ[0 + 0 + 1] ↦ (SSet.yonedaEquiv g) 0) h0
      rw [stdSimplex.yonedaEquiv_δ_comp] at h0'
      exact h0'
  have hMap := CartesianEdgeColimits.mixedEdge_map
    (SSet.const x : (Δ[0] : SSet.{w}) ⟶ K) (SSet.const y : (Δ[0] : SSet.{w}) ⟶ L) x₀ x₀
  rw [const_app_zero x x₀, const_app_zero y x₀, hUnit] at hMap
  exact hMap.symm

private theorem δ_succ_comp_simplicialJoinStdIso_zero_one_inv (i : Fin 2) :
    stdSimplex.δ i.succ ≫ (simplicialJoinStdIso.{w} 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.δ i) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  have h := simplicialJoinStdIso_naturality.{w} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id] at h
  refine Eq.trans ?_ h.symm
  change _ ≫ stdSimplex.map _ = _
  congr 2
  fin_cases i <;> decide

private theorem δ_zero_comp_simplicialJoinStdIso_zero_one_inv :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{w} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{w}) Δ[1] := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
  change stdSimplex.map _ = _
  congr 1
  decide

private theorem vertexIntervalTriangle_succ {K : SSet.{w}} (x : K _⦋0⦌) (i : Fin 2) :
    stdSimplex.δ i.rev.succ ≫
      ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 (Δ[1] : SSet.{w}))) =
      CartesianEdgeColimits.coneLeg x ≫ joinIntervalConeInclusion K i := by
  rw [← Category.assoc, δ_succ_comp_simplicialJoinStdIso_zero_one_inv, Category.assoc,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id,
    CartesianEdgeColimits.coneLeg, joinIntervalConeInclusion,
    mixedEdge_eq, Category.assoc, ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.comp_id]
  have hConst : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫
      (stdSimplex.δ i.rev : (Δ[0] : SSet.{w}) ⟶ Δ[1]) = stdSimplex.δ i.rev := by
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.{w}.hom_ext _ _, Category.id_comp]
  rw [hConst]

private theorem vertexIntervalTriangle_zero {K : SSet.{w}} (x : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 3) ≫
      ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 (Δ[1] : SSet.{w}))) =
      simplicialJoinInr K (Δ[1] : SSet.{w}) := by
  rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_zero_one_inv,
    simplicialJoinInr_naturality, Category.id_comp]

/-- Given a pullback-stable arrow class `S` admitting a classifying object `y`, any diagram
`d : K ⟶ Fun(Δ¹, X)` of arrows in `S` with Cartesian edges lifts strictly to
`arrowClassPullbackSubcategory S` and extends to a right cone `c` whose apex is final in
`arrowClassPullbackSubcategory S` and whose projection `c ≫ i` into `Fun(Δ¹, X)` is a Cartesian
transformation restricting literally to `d`. -/
theorem exists_cartesianRightCone_of_classifyingObject {X K : SSet.{w}} [X.Quasicategory]
    (hPull : ∀ p : (Λ[2, 2] : SSet.{w}) ⟶ X, ∃ c, IsInfinityLimit p c)
    {S : Set ((Δ[1] : SSet.{w}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    {y : X _⦋0⦌} (hy : IsClassifyingObject S y)
    (d : K ⟶ (ihom (Δ[1] : SSet.{w})).obj X)
    (hdS : ∀ k : K _⦋0⦌, arrowVertexEquiv X (d.app (op ⦋0⦌) k) ∈ S)
    (hdCart : IsCartesianTransformation d) :
    ∃ (v : (arrowClassPullbackSubcategory S : SSet.{w}) _⦋0⦌)
      (c : simplicialRightCone K ⟶ (arrowClassPullbackSubcategory S).toSSet),
      SimplicialMap.IsHFinal v ∧
      simplicialRightConeDiagram.app K ≫ c ≫
        (arrowClassPullbackSubcategory S).ι ≫ (arrowClassFullSubcategory S).ι = d ∧
      simplicialRightConePoint.app K ≫ c = SSet.const v ∧
      IsCartesianTransformation
        (c ≫ (arrowClassPullbackSubcategory S).ι ≫ (arrowClassFullSubcategory S).ι) := by
  let F := arrowClassFullSubcategory S
  let OS := (arrowClassPullbackSubcategory S).toSSet
  let i : OS ⟶ (ihom (Δ[1] : SSet.{w})).obj X := (arrowClassPullbackSubcategory S).ι ≫ F.ι
  let : InnerFibration ((arrowClassPullbackSubcategory S).ι ≫ arrowClassTarget S) :=
    (isCartesianFibration_arrowClassTarget hS hPull).innerFibration_cartesianEdgeSubcomplex
  let : OS.Quasicategory :=
    quasicategory_of_innerFibration ((arrowClassPullbackSubcategory S).ι ≫ arrowClassTarget S)
  let dF : K ⟶ F.toSSet := Subcomplex.lift d
    (range_le_fullSubcategory_of_vertices _ d fun k ↦ hdS k)
  have hdF : dF ≫ F.ι = d := Subcomplex.lift_ι _ _
  have hdF_range : Subcomplex.range dF ≤ arrowClassPullbackSubcategory S := by
    rw [arrowClassPullbackSubcategory, CartesianEdgeColimits.range_le_cartesianEdgeSubcomplex_iff]
    intro e
    rw [isCartesianEdge_arrowClassTarget_iff hS hPull, Category.assoc, hdF]
    exact hdCart e
  let dS : K ⟶ OS := Subcomplex.lift dF hdF_range
  have hdS_eq : dS ≫ i = d := by
    change (dS ≫ (arrowClassPullbackSubcategory S).ι) ≫ F.ι = d
    rw [Subcomplex.lift_ι, hdF]
  obtain ⟨v, _, hvHFinal⟩ := (isClassifyingObject_iff y).1 hy
  have hvFinal : IsFinal OS v := (SimplicialMap.isHFinal_iff_isFinal v).1 hvHFinal
  obtain ⟨c, hcBase, hcApex⟩ := exists_rightCone_of_isFinal dS hvFinal
  refine ⟨v, c, hvHFinal, ?_, hcApex, ?_⟩
  · change (simplicialJoinInl K (Δ[0] : SSet.{w}) ≫ c) ≫ i = d
    rw [hcBase, hdS_eq]
  · intro e
    have hCartTarget : IsCartesianEdge (arrowClassTarget S)
        ((e ≫ c) ≫ (arrowClassPullbackSubcategory S).ι) :=
      isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e ≫ c)
    exact (isCartesianEdge_arrowClassTarget_iff hS hPull _).1 hCartTarget

/-- **Classifier-to-Cartesian-colimit-legs receiver**: suppose `X` admits colimits of shape `K`
that are universal (`HasUniversalColimitsOfShape K X`), and `S` is a pullback-stable arrow class
admitting a classifying object `y`. Then every colimit cone
`α : simplicialRightCone K ⟶ Fun(Δ¹, X)` whose base diagram consists of arrows in `S` and is a
Cartesian transformation is itself a Cartesian transformation (all its colimit legs are pullback
squares). -/
theorem isCartesianTransformation_of_classifyingObject {X K : SSet.{w}} [X.Quasicategory]
    (hU : HasUniversalColimitsOfShape K X)
    (hColim : ∀ b : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = b ∧ IsColimitDiagram c)
    {S : Set ((Δ[1] : SSet.{w}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    {y : X _⦋0⦌} (hy : IsClassifyingObject S y)
    {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{w})).obj X}
    (hα : IsColimitDiagram α)
    (hdS : ∀ k : K _⦋0⦌,
      arrowVertexEquiv X ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k) ∈ S)
    (hdCart : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsCartesianTransformation α := by
  let O := (ihom (Δ[1] : SSet.{w})).obj X
  let p := arrowEndpoint X 1
  let : InnerFibration p := arrowTarget_innerFibration
  let : O.Quasicategory := functorSimplicialSet_quasicategory _ _
  let d : K ⟶ O := simplicialRightConeDiagram.app K ≫ α
  have hPull : ∀ q : (Λ[2, 2] : SSet.{w}) ⟶ X, ∃ c, IsInfinityLimit q c :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.1 hU.1
  obtain ⟨_, c, _, hcBase, _, hcCart⟩ :=
    exists_cartesianRightCone_of_classifyingObject hPull hS hy d hdS hdCart
  let cO : simplicialRightCone K ⟶ O :=
    c ≫ (arrowClassPullbackSubcategory S).ι ≫ (arrowClassFullSubcategory S).ι
  obtain ⟨β, hβ₀, hβ₁⟩ := exists_joinInterval_of_colimitCone α cO rfl hcBase hα
  have hApexCart : IsCartesianEdge p (simplicialJoinInr K (Δ[1] : SSet.{w}) ≫ β) :=
    SmallColimitDescent.detectsCartesianOnLegs_of_universal hU hColim β
      (hβ₀.symm ▸ hα)
      (hβ₁.symm ▸ (isCartesianTransformation_iff_cartesianEdges cO).1 hcCart)
  apply (isCartesianTransformation_iff_cartesianEdges α).2
  refine CartesianEdgeColimits.edgesCartesian_cone
    ((isCartesianTransformation_iff_cartesianEdges d).1 hdCart) fun (x : K _⦋0⦌) ↦ ?_
  let τ : (Δ[2] : SSet.{w}) ⟶ O :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (SSet.const x ×ₘ 𝟙 (Δ[1] : SSet.{w})) ≫ β
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = CartesianEdgeColimits.coneLeg x ≫ α :=
    ((Category.assoc _ _ β).symm.trans
      (congrArg (· ≫ β) (vertexIntervalTriangle_succ x 0))).trans
      ((Category.assoc _ _ β).trans (congrArg (CartesianEdgeColimits.coneLeg x ≫ ·) hβ₀))
  have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = CartesianEdgeColimits.coneLeg x ≫ cO :=
    ((Category.assoc _ _ β).symm.trans
      (congrArg (· ≫ β) (vertexIntervalTriangle_succ x 1))).trans
      ((Category.assoc _ _ β).trans (congrArg (CartesianEdgeColimits.coneLeg x ≫ ·) hβ₁))
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = simplicialJoinInr K (Δ[1] : SSet.{w}) ≫ β :=
    (Category.assoc _ _ β).symm.trans (congrArg (· ≫ β) (vertexIntervalTriangle_zero x))
  have hLast : IsCartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ τ) := hτ₀.symm ▸ hApexCart
  have hLong : IsCartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ τ) :=
    hτ₁.symm ▸ ((isCartesianTransformation_iff_cartesianEdges cO).1 hcCart
      (CartesianEdgeColimits.coneLeg x))
  rw [← hτ₂]
  exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last p τ hLast).2 hLong

/-! ### 4. Small-colimit descent and `HasCartesianArrowPushouts` from compact classifiers -/

/-- **Reverse HTT 6.1.6.8, Cartesian colimit legs**: in a presentable quasicategory
`X : SSet.{u + 1}` with universal small colimits and classifying objects for
`relativelyKappaCompactArrows X κ` at all regular `κ ≥ κ₀`, every small colimit cone
`α : simplicialRightCone K ⟶ Fun(Δ¹, X)` whose base diagram is Cartesian is itself a Cartesian
transformation. -/
theorem isCartesianTransformation_of_sufficientlyCompactClassifiers {X K : SSet.{u + 1}}
    [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (κ₀ : Cardinal.{u})
    (hClass : ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X κ) y)
    {α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hα : IsColimitDiagram α)
    (hdCart : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsCartesianTransformation α := by
  obtain ⟨τ, hτReg, hκ₀τ, _, _, hdτ⟩ :=
    exists_common_relativelyKappaCompact_rank hPres κ₀
      (show K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X from simplicialRightConeDiagram.app K ≫ α)
  obtain ⟨y, hy⟩ := hClass τ hτReg hκ₀τ
  exact isCartesianTransformation_of_classifyingObject (hUniv K) (fun b ↦ hPres.1 b)
    (isPullbackStableArrowClass_relativelyKappaCompactArrows τ) hy hα hdτ hdCart

/-- **Small-colimit descent from sufficiently compact classifiers**: under the hypotheses of
`isCartesianTransformation_of_sufficientlyCompactClassifiers`, for every `u`-small `K` and every
transformation `α : simplicialRightCone K ⟶ Fun(Δ¹, X)` with colimiting target evaluation
`α ≫ arrowEndpoint X 1` and Cartesian restriction to `K`, source evaluation `α ≫ arrowEndpoint X 0`
satisfies `IsColimitDiagram` precisely when `IsCartesianTransformation α` holds. -/
theorem isColimitDiagram_iff_isCartesianTransformation_of_sufficientlyCompactClassifiers
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (κ₀ : Cardinal.{u})
    (hClass : ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X κ) y)
    (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hq : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hK : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α)) :
    IsColimitDiagram (α ≫ arrowEndpoint X 0) ↔ IsCartesianTransformation α := by
  constructor
  · intro hp
    have hα : IsColimitDiagram α := by
      refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{u + 1})) α
        fun _ ↦ hPres.1 _).2 fun s ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      fin_cases i
      · exact hp
      · exact hq
    exact isCartesianTransformation_of_sufficientlyCompactClassifiers hPres hUniv κ₀ hClass hα hK
  · intro hαCart
    have hExColim : ∀ b : K ⟶ X, ∃ c, IsInfinityColimit b c := by
      intro b
      obtain ⟨c, hd, hc⟩ := hPres.1 b
      refine ⟨(simplicialUndercategoryVertexEquiv b).symm ⟨c, hd⟩,
        (isInfinityColimit_iff_isColimitDiagram b _).2 ?_⟩
      rwa [Equiv.apply_symm_apply]
    exact (hasUniversalColimitsOfShape_iff_cartesianTransformation (hUniv K).1 hExColim).1
      (hUniv K) α hαCart hq

/-- **Reverse HTT 6.1.6.8, `HasCartesianArrowPushouts`**: in a presentable quasicategory
`X : SSet.{u + 1}` with universal small colimits and classifying objects for
`relativelyKappaCompactArrows X κ` at all regular `κ ≥ κ₀`, Cartesian transformations in
`Fun(Δ¹, X)` are stable under pushouts (`HasCartesianArrowPushouts X`). -/
theorem hasCartesianArrowPushouts_of_sufficientlyCompactClassifiers
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategoryAtSuccessor.{u} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (κ₀ : Cardinal.{u})
    (hClass : ∀ κ : Cardinal.{u}, κ.IsRegular → κ₀ ≤ κ →
      ∃ y : X _⦋0⦌, IsClassifyingObject (relativelyKappaCompactArrows X κ) y) :
    HasCartesianArrowPushouts X := by
  have hp : IsCartesianFibration (arrowEndpoint X 1) := (hUniv (Δ[0] : SSet.{u + 1})).1
  exact ((SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_descent hp hPres.1).2
    (isColimitDiagram_iff_isCartesianTransformation_of_sufficientlyCompactClassifiers
      hPres hUniv κ₀ hClass)).2

end

end HigherToposTheory
