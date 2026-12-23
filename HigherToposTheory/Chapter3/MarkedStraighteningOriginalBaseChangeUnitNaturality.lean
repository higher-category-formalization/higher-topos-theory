module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)

/-- The original base-change unit is natural in the original marked
slice object. -/
private theorem markedBaseChangeUnit_natural {X Y : MarkedSSetOver T} (f : X ⟶ Y) :
    (coherentMarkedStraighteningFunctor φ).map f ≫ markedBaseChangeUnit p i φ ψ h Y =
      markedBaseChangeUnit p i φ ψ h X ≫ (restrict i).map
        ((coherentMarkedStraighteningFunctor ψ).map ((Over.map (sharp.map p)).map f)) := by
  let e := coherentMarkedStraighteningPullbackLeftIso p i φ ψ h
  let a := extendAdjunction i
  let F := coherentMarkedStraighteningFunctor φ
  let G := coherentMarkedStraighteningFunctor ψ
  let P := Over.map (sharp.map p)
  change F.map f ≫ a.homEquiv _ _ (e.inv.app Y) =
    a.homEquiv _ _ (e.inv.app X) ≫ (restrict i).map (G.map (P.map f))
  rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_right]
  have w : (extend i).map (F.map f) ≫ e.inv.app Y = e.inv.app X ≫ G.map (P.map f) :=
    e.inv.naturality f
  exact congrArg (a.homEquiv _ _) w

end
end HigherToposTheory
