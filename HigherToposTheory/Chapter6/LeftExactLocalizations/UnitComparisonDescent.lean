module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.UnitConeComparison
public import HigherToposTheory.Chapter6.LeftExactLocalizations.LimitComparisonTransport
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all HigherToposTheory.Chapter5.QuasicategoryAdjunction

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
  (arrowEndpoint curry_arrowEndpoint ι₀_braiding_eq_leftCylinderEndpoint
   ι₁_braiding_eq_leftCylinderEndpoint color endpoint pure_left pure_right)
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits EquivalenceCylinderBoundaryReduction

/-- The edge over a vertex of a diagram of actual arrows. -/
@[expose] noncomputable def comparisonArrowAt {A X : SSet.{u}}
    (q : A ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (x : A _⦋0⦌) : Δ[1] ⟶ X :=
  IntervalCorrespondence.intervalEdge x ≫ (β_ A (Δ[1] : SSet.{u})).hom ≫ uncurry q

private theorem comparisonArrowAt_natural {A B X : SSet.{u}}
    (k : A ⟶ B) (q : B ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (x : A _⦋0⦌) :
    comparisonArrowAt (k ≫ q) x = comparisonArrowAt q (k.app (op ⦋0⦌) x) := by
  have h : IntervalCorrespondence.intervalEdge x ≫ k ▷ (Δ[1] : SSet.{u}) =
      IntervalCorrespondence.intervalEdge (k.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
  rw [comparisonArrowAt, comparisonArrowAt, uncurry_natural_left,
    ← BraidedCategory.braiding_naturality_left_assoc, ← Category.assoc, h]

theorem comparisonArrowAt_unit {A X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : A ⟶ X) (x : A _⦋0⦌) :
    comparisonArrowAt (unitArrowDiagram η p) x =
      SSet.yonedaEquiv.symm (η.component (p.app (op ⦋0⦌) x)).edge := by
  have h : IntervalCorrespondence.intervalEdge x ≫ p ▷ (Δ[1] : SSet.{u}) =
      IntervalCorrespondence.intervalEdge (p.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
  rw [comparisonArrowAt, unitArrowDiagram, uncurry_curry, SymmetricCategory.symmetry_assoc,
    ← Category.assoc, h, η.component_yoneda]

set_option backward.isDefEq.respectTransparency false in
private theorem joinPoint_cases {K : SSet.{u}} (x : (sJoin (Δ[0] : SSet.{u}) K) _⦋0⦌) :
    x = (sJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
    ∃ y : K _⦋0⦌, x = (sJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) y := by
  let xv := SSet.yonedaEquiv.symm x
  let j := color (Δ[0] : SSet.{u}) K
  let t := stdSimplex.obj₀Equiv (SSet.yonedaEquiv (xv ≫ j))
  have ht : xv ≫ j = endpoint (Δ[0] : SSet.{u}) t := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (xv ≫ j) = SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm t))
    rw [SSet.yonedaEquiv_const]
    exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
  have hh : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hcases := hh t
  rcases hcases with h | h
  · rw [h] at ht
    obtain ⟨f, hf⟩ := pure_left xv ht
    left
    have hf' : f = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hf', Category.id_comp] at hf
    have hpt : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans ((Fin.eq_zero _).symm))
    rw [← hpt, ← SSet.yonedaEquiv_comp, Category.id_comp]
    exact ((SSet.yonedaEquiv.apply_symm_apply x).symm.trans (congrArg SSet.yonedaEquiv hf))
  · rw [h] at ht
    obtain ⟨f, hf⟩ := pure_right xv ht
    right
    exact ⟨SSet.yonedaEquiv f, by
      simpa only [xv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hf⟩

/-- For a coherent comparison extending a localization unit, inversion of the
apex comparison implies pointwise inversion of the entire cone comparison. -/
theorem unitComparison_inverted_at_vertices {K X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (p : K ⟶ X) (q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hBase : sJoinInr (Δ[0] : SSet.{u}) K ≫ q = unitArrowDiagram η p)
    (hApex : comparisonArrowAt q ((sJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) ∈ invertedArrows L) :
    ∀ x, comparisonArrowAt q x ∈ invertedArrows L := by
  intro x
  rcases joinPoint_cases x with hx | ⟨y, hy⟩
  · exact hx.symm ▸ hApex
  · rw [hy, ← comparisonArrowAt_natural, hBase, comparisonArrowAt_unit]
    change Nonempty (Edge.mk' (SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm (η.component (p.app (op ⦋0⦌) y)).edge ≫ L))).InvStruct
    obtain ⟨h⟩ := η.component_map_invStruct hη hG (p.app (op ⦋0⦌) y)
    exact ⟨h.ofEq (by rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge])⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise inversion transfers the limit property between the two original
endpoint cones after application of the localization. -/
theorem isLimitDiagram_image_iff_of_inverted_comparison {K X Y : SSet.{u}}
    [Y.Quasicategory] (L : X ⟶ Y)
    (q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h : ∀ x, comparisonArrowAt q x ∈ invertedArrows L) :
    IsLimitDiagram (q ≫ arrowEndpoint X 0 ≫ L) ↔ IsLimitDiagram (q ≫ arrowEndpoint X 1 ≫ L) := by
  let H : sJoin (Δ[0] : SSet.{u}) K ⊗ (Δ[1] : SSet.{u}) ⟶ Y := (β_ (sJoin (Δ[0] : SSet.{u}) K) (Δ[1] : SSet.{u})).hom ≫ uncurry q ≫ L
  have hH : IsEquivalenceCylinder H := (isEquivalenceCylinder_iff H).2 fun x ↦
    (isIso_homMk_iff_nonempty_invStruct _).2 (by
      change Nonempty (Edge.mk' (SSet.yonedaEquiv
        (IntervalCorrespondence.intervalEdge x ≫ H))).InvStruct
      have hx := h x
      change Nonempty (Edge.mk' (SSet.yonedaEquiv (comparisonArrowAt q x ≫ L))).InvStruct at hx
      have he : comparisonArrowAt q x ≫ L = IntervalCorrespondence.intervalEdge x ≫ H := by
        dsimp only [comparisonArrowAt, H]
        rw [Category.assoc (IntervalCorrespondence.intervalEdge x), Category.assoc]
      rwa [he] at hx)
  have h₀ : SSet.ι₀ ≫ H = q ≫ arrowEndpoint X 0 ≫ L := by
    dsimp only [H]
    rw [← Category.assoc SSet.ι₀, ι₀_braiding_eq_leftCylinderEndpoint, ← Category.assoc,
      ← curry_arrowEndpoint, curry_uncurry, Category.assoc]
  have h₁ : SSet.ι₁ ≫ H = q ≫ arrowEndpoint X 1 ≫ L := by
    dsimp only [H]
    rw [← Category.assoc SSet.ι₁, ι₁_braiding_eq_leftCylinderEndpoint, ← Category.assoc,
      ← curry_arrowEndpoint, curry_uncurry, Category.assoc]
  simpa only [h₀, h₁] using isLimitDiagram_iff_of_equivalenceCylinder H hH

end HigherToposTheory
