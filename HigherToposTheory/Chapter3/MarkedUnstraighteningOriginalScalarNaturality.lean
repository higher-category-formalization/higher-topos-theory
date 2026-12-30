module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalScalarRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarNaturality
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells

public section

open CategoryTheory Limits SSet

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

private theorem unstraighteningScalarFamily_precomp (A : MarkedSSet.{u})
    {F F' G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (f : F' ⟶ F) (a : markedScalarDiagram A F ⟶ G) :
    unstraighteningScalarFamily A (markedScalarMap A f ≫ a) =
      (markedAttachmentProduct A).map ((markedUn (S := S)).map f) ≫ unstraighteningScalarFamily A a := by
  let U := markedUn (S := S)
  let L := stId S
  let J := markedAdj (S := S)
  let e := J.counit.app F
  let e' := J.counit.app F'
  let g := U.map f
  let K := markedScalarFunctor (C := coherentRealization.obj S) A
  have hl : L.map g ≫ e = e' ≫ f := J.counit.naturality f
  have hm : markedScalarMap A (L.map g) ≫ markedScalarMap A e =
      markedScalarMap A e' ≫ markedScalarMap A f :=
    (K.map_comp _ _).symm.trans ((congrArg K.map hl).trans (K.map_comp _ _))
  have h₁ := originalScalarAdjunctionFamily_source_natural A g G (markedScalarMap A e ≫ a)
  have h₂ : markedScalarMap A (L.map g) ≫ markedScalarMap A e ≫ a =
      markedScalarMap A e' ≫ markedScalarMap A f ≫ a :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hm).trans (Category.assoc _ _ _))
  exact (h₁.trans (congrArg (originalScalarAdjunctionFamily A (U.obj F') G) h₂)).symm

private theorem unstraighteningScalarFamily_postcomp (A : MarkedSSet.{u})
    {F G G' : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (a : markedScalarDiagram A F ⟶ G) (g : G ⟶ G') :
    unstraighteningScalarFamily A (a ≫ g) =
      unstraighteningScalarFamily A a ≫ (markedUn (S := S)).map g := by
  let U := markedUn (S := S)
  let X := U.obj F
  let E := markedAdj (S := S)
  let c := markedStraighteningScalarComparison A X
  let m := markedScalarMap A (E.counit.app F)
  let b := c ≫ m ≫ a
  change E.homEquiv _ _ (c ≫ m ≫ a ≫ g) = E.homEquiv _ _ b ≫ U.map g
  have h : c ≫ m ≫ a ≫ g = b ≫ g :=
    (congrArg (c ≫ ·) (Category.assoc m a g).symm).trans (Category.assoc c (m ≫ a) g).symm
  exact (congrArg (E.homEquiv _ G') h).trans (E.homEquiv_naturality_right b g)

end
end HigherToposTheory
