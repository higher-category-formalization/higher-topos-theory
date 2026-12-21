module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualCenterStage
public import HigherToposTheory.Chapter6.LeftExactLocalizations.LeafConeComparison
public import HigherToposTheory.Chapter6.LeftExactLocalizations.SwappedLeafComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CospanUnitStages
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ConeComparisonBoundaryTransport
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Diagonal
import all HigherToposTheory.Chapter6.LeftExactLocalizations.LeafPullbackComparison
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

abbrev leafStageEdge (j : Fin 2) : (I : SSet.{u}) ⟶ Δ[3] :=
  if j = 0 then apexStageEdgeA else apexStageEdgeC

/-- The actual leaf-change cylinder of the native unit. -/
noncomputable def leafUnitStage {X Y : SSet.{u}} {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (p : (K : SSet.{u}) ⟶ X) (j : Fin 2) :
    (K : SSet.{u}) ⊗ I ⟶ X :=
  ((K : SSet.{u}) ◁ leafStageEdge j) ≫ localizationCospanStages η p

private theorem leafClock_first :
    SSet.ι₀ ≫ leafComparisonLegClock.{u} = stdSimplex.δ (1 : Fin 3) := by
  rw [leafComparisonLegClock, SSet.ι₀_comp_assoc,
    ← Category.assoc SSet.ι₀ leafComparisonPrismMap, leafComparisonPrismMap_first]
  simp [outerSquareInclusion]

private theorem leafClock_last :
    SSet.ι₁ ≫ leafComparisonLegClock.{u} = stdSimplex.δ (0 : Fin 3) := by
  rw [leafComparisonLegClock, SSet.ι₁_comp_assoc,
    ← Category.assoc SSet.ι₁ leafComparisonPrismMap, leafComparisonPrismMap_last]
  simp [rightSquareInclusion]

private theorem leafTriangle_unitEdge :
    stdSimplex.δ (2 : Fin 3) ≫
      lift (stdSimplex.σ.{u} (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) =
        leftCylinderEndpoint 0 I := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro t <;> fin_cases t <;> rfl

private abbrev originalLeg (j : Fin 2) : (I : SSet.{u}) ⟶ K :=
  if j = 0 then SSet.horn₂₂.ι₀₂ else SSet.horn₂₂.ι₁₂

private noncomputable abbrev originalSquareLeg (j : Fin 2) : (I : SSet.{u}) ⟶ (I : SSet.{u}) ⊗ I :=
  if j = 0 then leftCylinderEndpoint 1 I else SSet.ι₁

private theorem originalLeg_rank (j : Fin 2) :
    originalLeg.{u} j ≫ cospanStageRank = stdSimplex.δ j.castSucc := by
  fin_cases j
  · exact cospanStageRank_rightLeg
  · exact cospanStageRank_bottomLeg

private theorem originalLeg_square (j : Fin 2) :
    originalLeg.{u} j ≫ bookCospanInSquare = originalSquareLeg j := by
  fin_cases j
  · exact bookCospanInSquare_first
  · exact bookCospanInSquare_second

private abbrev otherLeg (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0

set_option backward.isDefEq.respectTransparency false in
/-- Both leaf changes give comparisons over the native unit, with precisely
the supplied endpoint cones and inverted evaluated apexes. -/
theorem exists_inverted_leafComparison_of_unitStage {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hS : IsPullbackStableArrowClass (invertedArrows L))
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (p : (K : SSet.{u}) ⟶ X) (j : Fin 2)
    (O R : (I : SSet.{u}) ⊗ I ⟶ X) (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hSource : SSet.ι₀ ≫ leafUnitStage η p j = bookCospanInSquare ≫ O)
    (hTarget : SSet.ι₁ ≫ leafUnitStage η p j = bookCospanInSquare ≫ R) :
    ∃ F : (I : SSet.{u}) ⟶ (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj X,
      F ≫ (pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)).app X = curry (leafUnitStage η p j) ∧
      stdSimplex.δ (1 : Fin 2) ≫ F = functionSpaceDiagramPoint (horn22LeftConeIsoSquare.hom ≫ O) ∧
      stdSimplex.δ (0 : Fin 2) ≫ F = functionSpaceDiagramPoint (horn22LeftConeIsoSquare.hom ≫ R) ∧
      F ≫ evalAtVertex (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)) X ∈ invertedArrows L := by
  let S := leafUnitStage η p j
  let U := (p ▷ I) ≫ η.h
  let l := originalLeg.{u} j
  let k := originalLeg.{u} (otherLeg j)
  let T := lift (stdSimplex.σ.{u} (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫ (l ▷ I) ≫ U
  have hMove : (l ▷ I) ≫ S = leafComparisonLegClock ≫ T := by
    change (l ▷ I) ≫ ((K : SSet.{u}) ◁ leafStageEdge j) ≫
      cospanTransformationStages cospanStageRank U = _
    exact cospanTransformationStages_movingLeaf l _ U j (originalLeg_rank j)
  have hStationary : ∃ e : (I : SSet.{u}) ⟶ X, (k ▷ I) ≫ S = fst I I ≫ e := by
    have h := cospanTransformationStages_fixedLeaf k cospanStageRank U (otherLeg j)
      (originalLeg_rank (otherLeg j))
    have he : (if otherLeg j = 0 then apexStageEdgeC.{u} else apexStageEdgeA) =
        leafStageEdge.{u} j := by fin_cases j <;> rfl
    rw [he] at h
    refine ⟨(if otherLeg j = 0 then SSet.ι₁ else lift (𝟙 (I : SSet.{u})) (𝟙 I)) ≫
      (k ▷ I) ≫ U, ?_⟩
    change (k ▷ I) ≫ ((K : SSet.{u}) ◁ leafStageEdge j) ≫
      cospanTransformationStages cospanStageRank U = _
    exact h
  obtain ⟨e, he⟩ := hStationary
  have hMovingSource : stdSimplex.δ (1 : Fin 3) ≫ T = originalSquareLeg j ≫ O := by
    rw [← leafClock_first, Category.assoc, ← hMove, SSet.ι₀_comp_assoc,
      hSource, ← Category.assoc, originalLeg_square]
  have hMovingTarget : stdSimplex.δ (0 : Fin 3) ≫ T = originalSquareLeg j ≫ R := by
    rw [← leafClock_last, Category.assoc, ← hMove, SSet.ι₁_comp_assoc,
      hTarget, ← Category.assoc, originalLeg_square]
  have hFixedSource : originalSquareLeg (otherLeg j) ≫ O = e := by
    have h := congrArg (SSet.ι₀ ≫ ·) he
    rw [SSet.ι₀_comp_assoc, hSource, ← Category.assoc, originalLeg_square,
      ← Category.assoc, SSet.ι₀_fst, Category.id_comp] at h
    exact h
  have hFixedTarget : originalSquareLeg (otherLeg j) ≫ R = e := by
    have h := congrArg (SSet.ι₁ ≫ ·) he
    rw [SSet.ι₁_comp_assoc, hTarget, ← Category.assoc, originalLeg_square,
      ← Category.assoc, SSet.ι₁_fst, Category.id_comp] at h
    exact h
  have hAr : stdSimplex.δ (2 : Fin 3) ≫ T ∈ invertedArrows L := by
    dsimp only [T, U]
    rw [← Category.assoc, leafTriangle_unitEdge]
    let b := (l ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hEdge : leftCylinderEndpoint 0 I ≫ (l ▷ I) ≫ (p ▷ I) ≫ η.h =
        SSet.yonedaEquiv.symm (η.component b).edge := by
      have hCol : leftCylinderEndpoint 0 I ≫ (l ▷ I) ≫ (p ▷ I) =
          IntervalCorrespondence.intervalEdge b := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [leftCylinderEndpoint, IntervalCorrespondence.intervalEdge, b, SSet.const_comp]
      calc
        _ = (leftCylinderEndpoint 0 I ≫ (l ▷ I) ≫ (p ▷ I)) ≫ η.h := by
          simp only [Category.assoc]
        _ = _ := (congrArg (· ≫ η.h) hCol).trans (η.component_yoneda b).symm
    rw [hEdge]
    obtain ⟨h⟩ := η.component_map_invStruct hη hG b
    refine ⟨h.ofEq ?_⟩
    rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]
  have hGeom : ∃ (F : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ X) (D : (I : SSet.{u}) ⊗ I ⟶ X),
      SSet.ι₀ ≫ F = O ∧ SSet.ι₁ ≫ F = R ∧ (bookCospanInSquare ▷ I) ≫ F = S ∧
      IsPullbackSquare D ∧ IntervalCorrespondence.intervalEdge leafComparisonApex ≫ F = SSet.ι₀ ≫ D ∧
      SSet.ι₁ ≫ D = stdSimplex.δ (2 : Fin 3) ≫ T := by
    have hFixed := hFixedSource.trans hFixedTarget.symm
    fin_cases j
    · obtain ⟨F, D, h₀, h₁, hM, hF, hD, ha, hu⟩ :=
        exists_swappedLeafPullbackComparison O R T hO hR hFixed hMovingTarget hMovingSource
      refine ⟨F, D, h₀, h₁, ?_, hD, ha, hu⟩
      apply cospanCylinder_hom_ext
      · rw [← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_first, hM]
        exact hMove.symm
      · have ht : SSet.ι₁ ≫ R = e := hFixedTarget
        rw [← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_second, hF, ht]
        exact he.symm
    · obtain ⟨F, D, h₀, h₁, hM, hF, hD, ha, hu⟩ :=
        exists_leafPullbackComparison O R T hO hR hFixed hMovingTarget hMovingSource
      refine ⟨F, D, h₀, h₁, ?_, hD, ha, hu⟩
      apply cospanCylinder_hom_ext
      · have ht : leftCylinderEndpoint 1 I ≫ R = e := hFixedTarget
        rw [← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_first, hF, ht]
        exact he.symm
      · rw [← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_second, hM]
        exact hMove.symm
  obtain ⟨F, D, h₀, h₁, hBase, hD, ha, hu⟩ := hGeom
  let chart := horn22LeftConeIsoSquare.{u}.hom
  let C := (chart ▷ I) ≫ F
  let a := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)
  refine ⟨curry C, ?_, ?_, ?_, ?_⟩
  · rw [curry_pre_app]
    dsimp only [C]
    rw [← MonoidalCategory.comp_whiskerRight_assoc]
    change curry ((bookCospanInSquare ▷ I) ≫ F) = _
    rw [hBase]
  · rw [← endpoint_zero, endpoint_curry]
    change functionSpaceDiagramPoint (SSet.ι₀ ≫ C) = _
    dsimp only [C]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, h₀]
  · rw [← endpoint_one, endpoint_curry]
    change functionSpaceDiagramPoint (SSet.ι₁ ≫ C) = _
    dsimp only [C]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, h₁]
  · have haChart : chart.app _ a = leafComparisonApex := by
      dsimp only [a, chart]
      have h := bookCospanApexInSquare.{u}
      change simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom = _ at h
      rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]
    have hChart : lift (SSet.const a) (𝟙 (I : SSet.{u})) ≫ (chart ▷ I) =
        IntervalCorrespondence.intervalEdge leafComparisonApex := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_fst,
          lift_fst_assoc, lift_fst, SSet.const_comp, haChart]
      · simp [IntervalCorrespondence.intervalEdge]
    change curry C ≫ evalAtVertex a X ∈ invertedArrows L
    rw [comp_evalAtVertex, uncurry_curry]
    dsimp only [C]
    rw [← Category.assoc, hChart, ha]
    exact (isPullbackStable_invertedArrows_iff L).1 hS D hD (hu.symm ▸ hAr)

end HigherToposTheory
