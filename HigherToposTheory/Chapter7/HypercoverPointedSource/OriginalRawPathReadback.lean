module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit

/-! Raw evaluation preserves the exact forward path of the original
completed cone triangle. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

private theorem homEdge_eq_of_cylinder {A Y : SSet.{u}} {f g f' g' : A ⟶ Y}
    (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g') (h : H.h = H'.h) (x : A _⦋0⦌) :
    (SliceClassification.homEdge H x).edge = (SliceClassification.homEdge H' x).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SliceClassification.homEdge_yoneda, SliceClassification.homEdge_yoneda, h]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) {a b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}

private abbrev rawPoint (v : b.obj.left ⟶ constantCoefficient K.obj) :
    ((SSet.uliftFunctor.{u+1,u}).obj (simplicialPresheafMappingSpace b.obj.left
      (constantCoefficient K.obj))) _⦋0⦌ :=
  ULift.up (simplicialPresheafMappingVertexEquiv _ _ v)

private theorem rawPoint_in_stage (v : b.obj.left ⟶ constantCoefficient K.obj) :
    (rawToStage (largeStrictDiagram_stage K b)).app (op ⦋0⦌) (rawPoint K v) =
      originalComparisonStagePoint K b v := rfl

/-- The raw moving point and the prescribed completed point evaluate the
same cylinder on the actual source apex. -/
theorem originalRawSourceRefinementHomotopy_edge (r : a ⟶ b)
    (v : b.obj.left ⟶ constantCoefficient K.obj) :
    (SliceClassification.homEdge (originalRawSourceRefinementHomotopy K r) (rawPoint K v)).edge =
      (originalSourceRefinementPath K r v).edge := by
  let d := rawToStage (largeStrictDiagram_stage K b)
  let H := sourceRefinementHomotopy K r
  have hp := SliceClassification.homEdge_homotopyPrecomp d H (rawPoint K v)
  let Y := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj
  calc
    _ = (SliceClassification.homEdge (SliceClassification.homotopyPrecomp d H) (rawPoint K v)).edge :=
      homEdge_eq_of_cylinder (originalRawSourceRefinementHomotopy K r)
        (SliceClassification.homotopyPrecomp d H) rfl (rawPoint K v)
    _ = (SliceClassification.homEdge H (d.app (op ⦋0⦌) (rawPoint K v))).edge :=
      congrArg (fun e => (e.edge : Y _⦋1⦌)) hp
    _ = (SliceClassification.homEdge H (originalComparisonStagePoint K b v)).edge :=
      congrArg (fun p => ((SliceClassification.homEdge H p).edge : Y _⦋1⦌)) (rawPoint_in_stage K v)
    _ = _ := (Edge.ofEq_edge _ rfl
      (congrArg ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌))
        (originalStageRefinement_point K r v))).symm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
