module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterConeComparison
public import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
public import HigherToposTheory.Chapter6.LeftExactLocalizations.StageLegRestriction
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Diagonal
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CospanUnitStages
import all HigherToposTheory.Chapter6.LeftExactLocalizations.StageLegRestriction

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]
local notation "K" => Λ[2, 2]

/-- The actual center-stage cylinder of the native unit. -/
noncomputable def centerUnitStage {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (K : SSet.{u}) ⟶ X) :
    (K : SSet.{u}) ⊗ I ⟶ X :=
  ((K : SSet.{u}) ◁ centerStageEdge) ≫ localizationCospanStages η p

private theorem centerTriangle_lastEdge :
    stdSimplex.δ (0 : Fin 3) ≫
      lift (stdSimplex.σ.{u} (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) =
        leftCylinderEndpoint 1 I := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro t <;> fin_cases t <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- A comparison of the supplied pullback cones over the actual first
restriction of the localization unit, with inverted evaluated apex. -/
theorem exists_inverted_centerComparison_of_unitStage {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hS : IsPullbackStableArrowClass (invertedArrows L))
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (hX : ∀ p : (K : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (O R : (I : SSet.{u}) ⊗ I ⟶ X) (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hSource : SSet.ι₀ ≫ centerUnitStage η (bookCospanInSquare ≫ O) = bookCospanInSquare ≫ O)
    (hTarget : SSet.ι₁ ≫ centerUnitStage η (bookCospanInSquare ≫ O) = bookCospanInSquare ≫ R) :
    ∃ F : (I : SSet.{u}) ⟶ (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj X,
      F ≫ (pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)).app X =
        curry (centerUnitStage η (bookCospanInSquare ≫ O)) ∧
      stdSimplex.δ (1 : Fin 2) ≫ F = functionSpaceDiagramPoint (horn22LeftConeIsoSquare.hom ≫ O) ∧
      stdSimplex.δ (0 : Fin 2) ≫ F = functionSpaceDiagramPoint (horn22LeftConeIsoSquare.hom ≫ R) ∧
      F ≫ evalAtVertex (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)) X ∈ invertedArrows L := by
  let p := bookCospanInSquare ≫ O
  let S := centerUnitStage η p
  let U := (p ▷ I) ≫ η.h
  let T := lift (stdSimplex.σ.{u} (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let A := T ≫ (SSet.horn₂₂.ι₀₂ ▷ I) ≫ U
  let C := T ≫ (SSet.horn₂₂.ι₁₂ ▷ I) ≫ U
  have hS₀ : (SSet.horn₂₂.ι₀₂ ▷ I) ≫ S = centerLegTriangleMap ≫ A := by
    change (SSet.horn₂₂.ι₀₂ ▷ I) ≫ ((K : SSet.{u}) ◁ centerStageEdge) ≫
      cospanTransformationStages cospanStageRank U = _
    exact cospanTransformationStages_centerLeg _ _ U 0 cospanStageRank_rightLeg
  have hS₁ : (SSet.horn₂₂.ι₁₂ ▷ I) ≫ S = centerLegTriangleMap ≫ C := by
    change (SSet.horn₂₂.ι₁₂ ▷ I) ≫ ((K : SSet.{u}) ◁ centerStageEdge) ≫
      cospanTransformationStages cospanStageRank U = _
    exact cospanTransformationStages_centerLeg _ _ U 1 cospanStageRank_bottomLeg
  have hA₂ : stdSimplex.δ (2 : Fin 3) ≫ A = leftCylinderEndpoint 1 I ≫ O := by
    rw [← centerLegTriangleMap_first, Category.assoc, ← hS₀, SSet.ι₀_comp_assoc,
      hSource, ← Category.assoc, bookCospanInSquare_first]
  have hA₁ : stdSimplex.δ (1 : Fin 3) ≫ A = leftCylinderEndpoint 1 I ≫ R := by
    rw [← centerLegTriangleMap_last, Category.assoc, ← hS₀, SSet.ι₁_comp_assoc,
      hTarget, ← Category.assoc, bookCospanInSquare_first]
  have hC₂ : stdSimplex.δ (2 : Fin 3) ≫ C = SSet.ι₁ ≫ O := by
    rw [← centerLegTriangleMap_first, Category.assoc, ← hS₁, SSet.ι₀_comp_assoc,
      hSource, ← Category.assoc, bookCospanInSquare_second]
  have hC₁ : stdSimplex.δ (1 : Fin 3) ≫ C = SSet.ι₁ ≫ R := by
    rw [← centerLegTriangleMap_last, Category.assoc, ← hS₁, SSet.ι₁_comp_assoc,
      hTarget, ← Category.assoc, bookCospanInSquare_second]
  have hCommon : stdSimplex.δ (0 : Fin 3) ≫ A = stdSimplex.δ (0 : Fin 3) ≫ C := by
    have hColumn : leftCylinderEndpoint 1 I ≫ (SSet.horn₂₂.ι₀₂ ▷ I) =
        leftCylinderEndpoint 1 I ≫ (SSet.horn₂₂.ι₁₂ ▷ I) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [leftCylinderEndpoint, Category.assoc, whiskerRight_fst, lift_fst_assoc]
        have hw := congrArg (fun m : (Δ[0] : SSet.{u}) ⟶ K ↦ stdSimplex.σ (0 : Fin 1) ≫ m)
          SSet.horn₂₂.isPushout.w
        simpa only [← Category.assoc, stdSimplex.δ_zero_eq_const, SSet.comp_const] using hw
      · simp [leftCylinderEndpoint]
    dsimp only [A, C, T]
    simp only [← Category.assoc, centerTriangle_lastEdge]
    exact congrArg (fun m ↦ m ≫ U) hColumn
  have hCenter : stdSimplex.δ (0 : Fin 3) ≫ A ∈ invertedArrows L := by
    dsimp only [A, T, U]
    rw [← Category.assoc, centerTriangle_lastEdge]
    let b := (SSet.horn₂₂.ι₀₂ ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    have hEdge : leftCylinderEndpoint 1 I ≫ (SSet.horn₂₂.ι₀₂ ▷ I) ≫ (p ▷ I) ≫ η.h =
        SSet.yonedaEquiv.symm (η.component b).edge := by
      have he : leftCylinderEndpoint 1 I ≫ (SSet.horn₂₂.ι₀₂ ▷ I) ≫ (p ▷ I) =
          IntervalCorrespondence.intervalEdge b := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [leftCylinderEndpoint, IntervalCorrespondence.intervalEdge, b, SSet.const_comp]
      calc
        _ = (leftCylinderEndpoint 1 I ≫ (SSet.horn₂₂.ι₀₂ ▷ I) ≫ (p ▷ I)) ≫ η.h := by
          simp only [Category.assoc]
        _ = _ := (congrArg (· ≫ η.h) he).trans (η.component_yoneda b).symm
    rw [hEdge]
    obtain ⟨h⟩ := η.component_map_invStruct hη hG b
    refine ⟨h.ofEq ?_⟩
    rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]
  exact exists_inverted_centerConeComparison hS hX O R A C S hO hR hA₂ hA₁ hC₂ hC₁
    hCommon hCenter hS₀ hS₁

end HigherToposTheory
