module

public import HigherToposTheory.Chapter3.MarkedLocalizedAttachmentProjection
public import HigherToposTheory.Chapter3.MarkedLocalizedAttachmentLeg
public import HigherToposTheory.Chapter3.MarkedCartesianFibrantStructureMap
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
import all HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullback
import all HigherToposTheory.Chapter3.MarkedCartesianFibrantStructureMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private structure MarkedOriginalObjectModelData where
  slice : ∀ S : SSet.{u}, ModelCategory (MarkedSSetOver S)
  projective : ∀ B : SmallSimplicialCategory.{u}, ModelCategory (MarkedSimplicialPresheafDiagram B)
  slice_cofibrations : ∀ S, letI := slice S; cofibrations (MarkedSSetOver S) = cofibrationsOver S
  slice_weak : ∀ S, letI := slice S; weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S
  slice_all_cofibrant : ∀ (S) (X : MarkedSSetOver S), letI := slice S; IsCofibrant X
  projective_cofibrations : ∀ B, letI := projective B
    cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B
  projective_weak : ∀ B, letI := projective B
    weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B
  projective_fibrations : ∀ B, letI := projective B
    fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B
  projective_trivialFibrations : ∀ B, letI := projective B
    trivialFibrations (MarkedSimplicialPresheafDiagram B) = projectiveTrivialFibrations B
  quillen : ∀ S, letI := slice S; letI := projective (coherentRealization.obj S)
    IsQuillenAdjunction (markedAdj (S := S))

variable (M : MarkedOriginalObjectModelData.{u})

private theorem MarkedOriginalObjectModelData.pullQuillen {T S : SSet.{u}} (g : T ⟶ S) :
    letI := M.slice T; letI := M.slice S
    IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map g)) := by
  let : ModelCategory (MarkedSSetOver T) := M.slice T
  let : ModelCategory (MarkedSSetOver S) := M.slice S
  exact markedCartesianBaseChange_isQuillenAdjunction g (M.slice_cofibrations T) (M.slice_cofibrations S)
    (M.slice_weak T) (M.slice_weak S)

private theorem MarkedOriginalObjectModelData.restrictQuillen {T S : SSet.{u}} (g : T ⟶ S) :
    letI := M.projective (coherentRealization.obj T); letI := M.projective (coherentRealization.obj S)
    IsQuillenAdjunction (extendAdjunction (coherentRealization.map g)) := by
  let (B : SmallSimplicialCategory.{u}) : ModelCategory (MarkedSimplicialPresheafDiagram B) := M.projective B
  exact markedExtension_isQuillenAdjunction (coherentRealization.map g)
    (M.projective_cofibrations _) (M.projective_cofibrations _)
    (M.projective_fibrations _) (M.projective_fibrations _)

private theorem MarkedOriginalObjectModelData.pull_fibrant {T S : SSet.{u}} (g : T ⟶ S)
    (X : MarkedSSetOver S) :
    letI := M.slice T; letI := M.slice S
    IsFibrant X → IsFibrant (sharpMappingPullback X g) := by
  let : ModelCategory (MarkedSSetOver T) := M.slice T
  let : ModelCategory (MarkedSSetOver S) := M.slice S
  intro h
  let : IsFibrant X := h
  exact isFibrant_markedCanonicalPullback g (M.pullQuillen g) X

private theorem MarkedOriginalObjectModelData.slice_markedAnodyne {S : SSet.{u}}
    (X : MarkedSSetOver S) : letI := M.slice S; IsFibrant X → markedAnodyne.rlp X.hom := by
  let : ModelCategory (MarkedSSetOver S) := M.slice S
  intro h
  let : IsFibrant X := h
  exact markedAnodyne_rlp_of_cartesianModelFibrant (M.slice_cofibrations S) (M.slice_weak S) X

private abbrev MarkedOriginalObjectModelData.Criterion (S : SSet.{u}) :=
  letI := M.slice S; letI := M.projective (coherentRealization.obj S)
  (M.quillen S).WeakEquivalenceCriterion

end
end HigherToposTheory
