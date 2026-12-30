module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarNaturality
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarNaturality
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarMate
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private def unstraighteningScalarFamily (A : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (a : markedScalarDiagram A F ⟶ G) :
    (markedAttachmentProduct A).obj (unstraightenedGlobal F) ⟶ unstraightenedGlobal G :=
  originalScalarAdjunctionFamily A (unstraightenedGlobal F) G
    (markedScalarMap A ((markedAdj (S := S)).counit.app F) ≫ a)

private abbrev originalCounitViaProjection (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  (stId S).map (originalUnstraighteningProjection p F) ≫ (markedAdj (S := S)).counit.app F

private abbrev scalarLabelRestriction (A : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (a : markedScalarDiagram A F ⟶ G) :=
  (markedScalarRestrictIso (coherentRealization.map p) A F).hom ≫ (restrict (coherentRealization.map p)).map a

private theorem originalScalarFamilyRestriction_counit (A : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (a : markedScalarDiagram A F ⟶ G) :
    originalScalarFamilyRestriction p A (unstraightenedLocal p F)
      (markedScalarMap A (originalCounitViaProjection p F) ≫ a) =
    markedScalarMap A ((markedAdj (S := T)).counit.app ((restrict (coherentRealization.map p)).obj F)) ≫
      scalarLabelRestriction p A a := by
  let i := coherentRealization.map p
  let R := restrict i
  let X := unstraightenedLocal p F
  let Y := (stId S).obj ((basePush p).obj X)
  let v := originalCounitViaProjection p F
  let u := markedBaseChangeUnit p i (𝟙 _) (𝟙 _) (realizedBoundaryEq p) X
  let s := (markedScalarRestrictIso i A Y).hom
  let t := (markedScalarRestrictIso i A F).hom
  let e := (markedAdj (S := T)).counit.app (R.obj F)
  have he : e = u ≫ R.map v := originalUnstraighteningCounit_restriction p F
  have h₁ : s ≫ R.map (markedScalarMap A v) = markedScalarMap A (R.map v) ≫ t :=
    (markedScalarRestrictIso_hom_natural i A Y v).symm
  have h₂ : markedScalarMap A e = markedScalarMap A u ≫ markedScalarMap A (R.map v) :=
    (congrArg (markedScalarMap A) he).trans (markedScalarMap_comp A u (R.map v))
  rw [originalScalarFamilyRestriction_eq]
  change markedScalarMap A u ≫ s ≫ R.map (markedScalarMap A v ≫ a) =
    markedScalarMap A e ≫ t ≫ R.map a
  rw [R.map_comp, ← Category.assoc s, h₁, h₂, Category.assoc, Category.assoc]

private theorem unstraighteningScalarFamily_source_projection (A : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (a : markedScalarDiagram A F ⟶ G) :
    (markedAttachmentProduct A).map (originalUnstraighteningProjection p F) ≫
      unstraighteningScalarFamily A a =
    originalScalarAdjunctionFamily A ((basePush p).obj (unstraightenedLocal p F)) G
      (markedScalarMap A (originalCounitViaProjection p F) ≫ a) := by
  let f := originalUnstraighteningProjection p F
  let g := (stId S).map f
  let e := (markedAdj (S := S)).counit.app F
  let h := originalScalarAdjunctionFamily A ((basePush p).obj (unstraightenedLocal p F)) G
  have he : markedScalarMap A g ≫ markedScalarMap A e ≫ a = markedScalarMap A (g ≫ e) ≫ a :=
    (Category.assoc (markedScalarMap A g) (markedScalarMap A e) a).symm.trans
      (congrArg (· ≫ a) (markedScalarMap_comp A g e).symm)
  exact (originalScalarAdjunctionFamily_source_natural A f G (markedScalarMap A e ≫ a)).trans (congrArg h he)

/-- Restricting the unstraightened family is the original unstraightening
of its restricted marked label family. -/
private theorem unstraighteningScalarFamily_restrict (A : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (a : markedScalarDiagram A F ⟶ G) :
    (Over.mapPullbackAdj (sharp.map p)).homEquiv _ _
      ((pushProductIso p A (unstraightenedLocal p F)).hom ≫
        (markedAttachmentProduct A).map (originalUnstraighteningProjection p F) ≫
        unstraighteningScalarFamily A a) ≫ (unstraighteningRestriction p).hom.app G =
    unstraighteningScalarFamily A (scalarLabelRestriction p A a) := by
  let i := coherentRealization.map p
  let R := restrict i
  let X := unstraightenedLocal p F
  let v := originalCounitViaProjection p F
  let P := Over.mapPullbackAdj (sharp.map p)
  let b := markedScalarMap A v ≫ a
  let t := (pushProductIso p A X).hom
  let w := (unstraighteningRestriction p).hom.app G
  let h := originalScalarAdjunctionFamily A X (R.obj G)
  have h₁ := unstraighteningScalarFamily_source_projection p A a
  have h₂ := originalScalarAdjunctionFamily_baseChange p A X G b
  have h₃ := originalScalarFamilyRestriction_counit p A a
  exact (congrArg (fun d ↦ P.homEquiv _ _ (t ≫ d) ≫ w) h₁).trans
    (h₂.trans (congrArg h h₃))

end
end HigherToposTheory
