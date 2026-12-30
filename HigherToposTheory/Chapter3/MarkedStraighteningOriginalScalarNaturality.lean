module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirst
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionProjections
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {S : SSet.{u}}

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private theorem markedStraighteningScalarComparison_natural (A : MarkedSSet.{u})
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (stId S).map ((markedAttachmentProduct A).map f) ≫ markedStraighteningScalarComparison A Y =
      markedStraighteningScalarComparison A X ≫ markedScalarMap A ((stId S).map f) := by
  let L := stId S
  let g := L.map f
  let h := (markedAttachmentProduct A).map f
  let k := L.map h
  let a := markedStraighteningScalarComparison A X
  let b := markedStraighteningScalarComparison A Y
  let E := markedScalarDiagramBinaryFanIsLimit (L.obj Y) A
  have h₁ : k ≫ first A Y = first A X := first_naturality A f
  have h₂ : h ≫ second A Y = second A X ≫ f :=
    Over.OverMorphism.ext (whiskerLeft_snd A f.left)
  apply BinaryFan.IsLimit.hom_ext E
  · change (k ≫ b) ≫ markedScalarDiagramFst (L.obj Y) A =
      (a ≫ markedScalarMap A g) ≫ markedScalarDiagramFst (L.obj Y) A
    rw [Category.assoc, Category.assoc, markedStraighteningScalarComparison_fst,
      originalScalarMap_fst, markedStraighteningScalarComparison_fst, ← Category.assoc k, h₁]
  · change (k ≫ b) ≫ markedScalarDiagramProjection A (L.obj Y) =
      (a ≫ markedScalarMap A g) ≫ markedScalarDiagramProjection A (L.obj Y)
    rw [Category.assoc, Category.assoc, markedStraighteningScalarComparison_projection,
      originalScalarMap_projection, ← Category.assoc a, markedStraighteningScalarComparison_projection]
    exact (L.map_comp h (second A Y)).symm.trans
      ((congrArg L.map h₂).trans (L.map_comp (second A X) f))

private theorem originalScalarAdjunctionFamily_source_natural (A : MarkedSSet.{u})
    {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (a : markedScalarDiagram A ((stId S).obj Y) ⟶ G) :
    (markedAttachmentProduct A).map f ≫ originalScalarAdjunctionFamily A Y G a =
      originalScalarAdjunctionFamily A X G (markedScalarMap A ((stId S).map f) ≫ a) := by
  let E := markedAdj (S := S)
  let h := (markedAttachmentProduct A).map f
  let k := (stId S).map h
  let c := markedStraighteningScalarComparison A X
  let d := markedStraighteningScalarComparison A Y
  let m := markedScalarMap A ((stId S).map f)
  have hc : k ≫ d = c ≫ m := markedStraighteningScalarComparison_natural A f
  change h ≫ E.homEquiv _ _ (d ≫ a) = E.homEquiv _ _ (c ≫ m ≫ a)
  rw [← E.homEquiv_naturality_left, ← Category.assoc k, hc, Category.assoc]

private theorem originalAdjunctionFamily_eq_scalar {K : SSet.{u}} (X : MarkedSSetOver S)
    (G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (a : markedScalarDiagram (sharp.obj K) ((stId S).obj X) ⟶ G) :
    originalAdjunctionFamily X G a = originalScalarAdjunctionFamily (sharp.obj K) X G a := by
  let E := markedAdj (S := S)
  let b := markedStraighteningTensorComparison (sharp.obj K) X
  let c := (markedOriginalSharpScalarIso (sharp.obj K) ((stId S).obj X)).inv
  change E.homEquiv _ _ (b ≫ c ≫ a) = E.homEquiv _ _ ((b ≫ c) ≫ a)
  exact congrArg (E.homEquiv _ _) (Category.assoc b c a).symm

end
end HigherToposTheory
