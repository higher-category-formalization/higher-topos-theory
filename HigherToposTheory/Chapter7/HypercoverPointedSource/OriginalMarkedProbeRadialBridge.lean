module
public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
public import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeStageBridge
public import HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeStageBridge
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawMarkedApexCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawPathReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths

/-! Exact source coordinates shared by the compact probe proof and the
legacy raw sphere receiver. -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (K : KanCat.{u})

/-- The actual radial edge map from the completed stage. -/
def originalProbeRadial (b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :
    originalProbeStageValue K b ⟶ spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K) :=
  spacesHom (originalComponentLeg K b)

theorem originalProbeRadial_chart (b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :
    originalProbeStageChart K b ≫ (originalProbeRadial K b).hom = originalRawSourceLeg K b := by
  rfl

/-- The actual completed strict precomposition between the original stages. -/
def originalProbeRefinement {b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : b ⟶ c) :
    originalProbeStageValue K c ⟶ originalProbeStageValue K b :=
  spacesHom (sourceStageRefinement K r)

theorem originalProbeRefinement_chart {b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : b ⟶ c) :
    originalProbeStageChart K c ≫ (originalProbeRefinement K r).hom =
      (SSet.uliftFunctor.{u+1,u}).map (simplicialPresheafMappingPrecomp ((Functor.const Cᵒᵖ).obj K.obj) r.hom.left) ≫
        originalProbeStageChart K b :=
  originalStageRefinement_raw K r

/-- The exact source anchor at the literal raw point of the original cover. -/
abbrev originalProbeAnchorPoint {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :=
  (originalRawSourceLeg K a).app (op ⦋0⦌) (ULift.up (originalProbeRawPoint K v))

theorem originalProbeRadial_point {b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :
    (originalProbeRadial K b).hom.app (op ⦋0⦌) (originalProbeStagePoint K v) =
      originalProbeAnchorPoint K v :=
  sourceApexPoint_eq_raw K b v

/-- The canonical forward path in the native cone, through the raw
anchor coordinates on both endpoints. -/
def originalProbeForward {b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : b ⟶ c) (v : c.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :
    Edge ((originalProbeRadial K c).hom.app (op ⦋0⦌) (originalProbeStagePoint K v))
      ((originalProbeRadial K b).hom.app (op ⦋0⦌) (originalProbeStagePoint K (r.hom.left ≫ v))) :=
  originalSourceRefinementPath K r v

theorem originalProbeForward_edge {b c : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (r : b ⟶ c)
    (v : c.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :
    (originalProbeForward K r v).edge =
      (SliceClassification.homEdge (originalRawSourceRefinementHomotopy K r)
        (ULift.up (originalProbeRawPoint K v))).edge :=
  (originalRawSourceRefinementHomotopy_edge K r v).symm

end
end HigherToposTheory.HoyoisEquivalenceRecognition
