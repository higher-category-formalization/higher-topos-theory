module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarMate
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarMate
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension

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

private abbrev realizedBoundaryEq :
    coherentRealization.map p ≫ 𝟙 _ = 𝟙 _ ≫ coherentRealization.map p :=
  (Category.comp_id _).trans (Category.id_comp _).symm

private abbrev unstraighteningRestriction :=
  coherentMarkedUnstraighteningPullbackIso p (coherentRealization.map p)
    (𝟙 _) (𝟙 _) (realizedBoundaryEq p)

private def originalScalarAdjunctionFamily (A : MarkedSSet.{u}) (X : MarkedSSetOver S)
    (G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (a : markedScalarDiagram A ((stId S).obj X) ⟶ G) :
    (markedAttachmentProduct A).obj X ⟶ (markedUn (S := S)).obj G :=
  (markedAdj (S := S)).homEquiv _ _ (markedStraighteningScalarComparison A X ≫ a)

/-- The original adjunction on marked scalar families commutes with
the original slice pullback comparison and restriction on labels. -/
private theorem originalScalarAdjunctionFamily_baseChange (A : MarkedSSet.{u}) (X : MarkedSSetOver T)
    (G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (a : markedScalarDiagram A ((stId S).obj ((basePush p).obj X)) ⟶ G) :
    (Over.mapPullbackAdj (sharp.map p)).homEquiv _ _
      ((pushProductIso p A X).hom ≫ originalScalarAdjunctionFamily A ((basePush p).obj X) G a) ≫
      (unstraighteningRestriction p).hom.app G =
    originalScalarAdjunctionFamily A X ((restrict (coherentRealization.map p)).obj G)
      (originalScalarFamilyRestriction p A X a) := by
  let i := coherentRealization.map p
  let L := extend i
  let R := restrict i
  let P := Over.mapPullbackAdj (sharp.map p)
  let E := markedAdj (S := S)
  let F := markedAdj (S := T)
  let J := extendAdjunction i
  let Y := (markedAttachmentProduct A).obj X
  let V := (basePush p).obj X
  let t := (pushProductIso p A X).hom
  let s := (unstraighteningRestriction p).hom.app G
  let f := markedStraighteningScalarComparison A X
  let g := markedStraighteningScalarComparison A V
  let v := (realizedMarkedStraighteningLeftChange p).inv.app Y
  let e := (markedScalarExtend i A).app ((stId T).obj X)
  let c := (scalarBaseChangeIso p A X).inv
  let b := (stId S).map t ≫ g ≫ a
  have hb : E.homEquiv _ _ b = t ≫ originalScalarAdjunctionFamily A V G a :=
    E.homEquiv_naturality_left t (g ≫ a)
  have h₁ : P.homEquiv _ _ (E.homEquiv _ _ b) ≫ s = F.homEquiv _ _ (J.homEquiv _ _ (v ≫ b)) :=
    coherentMarkedUnstraighteningPullbackIso_homEquiv p i (𝟙 _) (𝟙 _) (realizedBoundaryEq p) Y G b
  have h₂ : v ≫ b = L.map f ≫ e ≫ c ≫ a := markedScalarChange_for_mate p A X a
  have h₃ : J.homEquiv _ _ (v ≫ b) = f ≫ originalScalarFamilyRestriction p A X a := by
    rw [h₂, J.homEquiv_naturality_left]
    rfl
  change P.homEquiv _ _ (t ≫ originalScalarAdjunctionFamily A V G a) ≫ s =
    F.homEquiv _ _ (f ≫ originalScalarFamilyRestriction p A X a)
  exact (congrArg (fun d ↦ P.homEquiv _ _ d ≫ s) hb).symm.trans
    (h₁.trans (congrArg (F.homEquiv Y (R.obj G)) h₃))

end
end HigherToposTheory
