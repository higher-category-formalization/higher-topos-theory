module

public import HigherToposTheory.Chapter7.DisjointEtaleCompletedChartAugmentation
public import HigherToposTheory.Chapter7.DisjointEtalePostnikovEvaluation
import all HigherToposTheory.Chapter7.DisjointEtaleCompletedChartAugmentation
import all HigherToposTheory.Chapter1.SimplicialJoin

/-! The original chart augmentation and the original radial legs, transported
to the selected discrete apex at a bounded Postnikov test. -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HoyoisLocalizedComparison
open HigherToposTheory.HypercoverDisplayedColimit
open HigherToposTheory.SliceClassification HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

omit [∀ i, IsSepClosed (K i)] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Restricting the original split cone to the completed chart index preserves
its apex, in the universe of the chart index. -/
theorem completedChartCone_apex
    (q : simplicialRightCone (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)) ⟶
      spaces.{u}) :
    colimitConeApex (completedChartCone K q) = ULift.up (colimitConeApex q) := by
  let V := SSet.uliftFunctor.{u + 1, u + 1}
  let T := comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)
  let e := uliftJoinStdIso.{u + 1, u + 1} T ⦋0⦌
  let j := uliftStdIso.{u + 1, u + 1} ⦋0⦌
  let f := LeanFormalizations.Quasicategories.simplicialJoinInr T (Δ[0] : SSet.{u + 1})
  let g := LeanFormalizations.Quasicategories.simplicialJoinInr (V.obj T) (Δ[0] : SSet.{u + 1})
  have h : V.map f ≫ e.hom = j.hom ≫ g := by
    change V.map f ≫ (uliftJoinIso T (Δ[0] : SSet.{u + 1})).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (V.obj T) ×ₘ j.hom) = _
    rw [← Category.assoc]
    exact (congrArg (· ≫ _) (uliftJoinIso_inr T (Δ[0] : SSet.{u + 1}))).trans
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (V.obj T)) j.hom)
  have hi : g ≫ e.inv = j.inv ≫ V.map f := by
    apply (cancel_mono e.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  have hpoint : simplicialRightConePoint.app _ ≫
      simplicialRightConeFunctor.map (completedChartRestriction K) = g := by
    change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
      (completedChartRestriction K ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) = _
    rw [simplicialJoinInr_naturality, Category.id_comp]
    rfl
  unfold completedChartCone
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
    (simplicialRightConeFunctor.map (completedChartRestriction K) ≫ e.inv ≫ V.map q)) = _
  rw [← Category.assoc (simplicialRightConePoint.app _), hpoint, ← Category.assoc g, hi,
    Category.assoc, ← V.map_comp]
  rfl

/-- Transport the apex of the original restricted split cone through the
bounded Kan readback and the selected Postnikov isomorphism at this test. -/
def completedChartConePostnikovIso {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) (t : J _⦋0⦌)
    (Y : KanCat.{u}) (ht : (j ≫ (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌) t =
      spaces.ofKan Y)
    {q : simplicialRightCone (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)) ⟶
      spaces.{u}}
    (s : HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk
      ((boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)).app
        (op ⦋0⦌) (spaces.ofKan Y)))
    (comparison : ChartBoundedPostnikovComparison K j := chartBoundedPostnikovIsoDiscrete K j) :=
  let E := homotopyCategoryULiftUp.{u + 1} spaces.{u}
  eqToIso (congrArg HomotopyCategory.mk (completedChartCone_apex K q)) ≪≫
    E.mapIso (s ≪≫ eqToIso (congrArg (fun y ↦ HomotopyCategory.mk
      ((boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)).app (op ⦋0⦌) y))
      ht.symm) ≪≫ chartBoundedPostnikovIsoAtTest K j t comparison)

/-- Both chart augmentation legs reach the same selected apex along the
actual completed refinement. The final arrow uses the original split
readback and the existing comparison at the Postnikov test. -/
theorem completedChartAugmentation_selectedPostnikovSquare {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) (t : J _⦋0⦌)
    (Y : KanCat.{u}) (ht : (j ≫ (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌) t =
      spaces.ofKan Y)
    {q : simplicialRightCone (comparisonIndex (smallAffineTopology K) (smallAffineTerminal K)) ⟶
      spaces.{u}} (hq : colimitConeDiagram q = strictDiagram Y)
    (s : HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk
      ((boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)).app
        (op ⦋0⦌) (spaces.ofKan Y)))
    {v w : (nerve (AsSmall.{u + 1} (ChartGeneratedStrict K)ᵒᵖ)) _⦋0⦌} (e : Edge v w)
    (comparison : ChartBoundedPostnikovComparison K j := chartBoundedPostnikovIsoDiscrete K j) :
    let H := completedChartAugmentationCylinder K Y
    let l := displayedConeLeg (completedChartCone K q) (completedChartCone_base K Y hq) rfl
    let A := completedChartConePostnikovIso K j t Y ht (q := q) s comparison
    homMk (e.map (mappingSpaceDiagram (discreteMappingDiagram K Y))) ≫
        homMk (homEdge H w) ≫ homMk (l w) ≫ A.hom =
      homMk (homEdge H v) ≫ homMk (l v) ≫ A.hom := by
  dsimp only
  simpa only [Category.assoc] using congrArg
    (fun f ↦ f ≫ (completedChartConePostnikovIso K j t Y ht (q := q) s comparison).hom)
    (completedChartAugmentation_coconeSquare K Y hq e)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
