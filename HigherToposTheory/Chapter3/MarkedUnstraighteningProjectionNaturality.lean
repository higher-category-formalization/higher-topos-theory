module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {T S : SSet.{u}} (p : T ⟶ S) {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}

/-- The actual unstraightening projections form a natural square on
the original marked transformations. -/
private theorem originalUnstraighteningProjection_natural
    (f : F ⟶ G) :
    (basePush p).map ((markedUn (S := T)).map ((restrict (coherentRealization.map p)).map f)) ≫
      originalUnstraighteningProjection p G =
    originalUnstraighteningProjection p F ≫ (markedUn (S := S)).map f := by
  let P := Over.mapPullbackAdj (sharp.map p)
  let U := markedUn (S := S)
  let V := markedUn (S := T)
  let R := restrict (coherentRealization.map p)
  let j := originalUnstraighteningProjection p F
  let k := originalUnstraighteningProjection p G
  let e := (unstraighteningRestriction p).inv
  let L := P.homEquiv (V.obj (R.obj F)) (U.obj G)
  apply L.injective
  have h₁ := P.homEquiv_naturality_left (V.map (R.map f)) k
  have h₂ := P.homEquiv_naturality_right j (U.map f)
  have hk : (P.homEquiv _ _ k) = e.app G := Equiv.apply_symm_apply _ _
  have hj : (P.homEquiv _ _ j) = e.app F := Equiv.apply_symm_apply _ _
  have h := e.naturality f
  change V.map (R.map f) ≫ e.app G = e.app F ≫ (Over.pullback (sharp.map p)).map (U.map f) at h
  exact h₁.trans ((congrArg (V.map (R.map f) ≫ ·) hk).trans
    (h.trans ((congrArg (· ≫ (Over.pullback (sharp.map p)).map (U.map f)) hj).symm.trans h₂.symm)))

/-- The same natural square on the actual marked total spaces. -/
private theorem originalUnstraighteningProjection_left_natural (f : F ⟶ G) :
    ((markedUn (S := T)).map ((restrict (coherentRealization.map p)).map f)).left ≫
      (originalUnstraighteningProjection p G).left =
    (originalUnstraighteningProjection p F).left ≫ ((markedUn (S := S)).map f).left :=
  congrArg (fun k : (basePush p).obj (unstraightenedLocal p F) ⟶ unstraightenedGlobal G ↦ k.left)
    (originalUnstraighteningProjection_natural p f)

end
end HigherToposTheory
