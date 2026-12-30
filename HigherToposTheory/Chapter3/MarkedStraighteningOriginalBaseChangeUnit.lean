module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalTargetUnitCoherence
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalTargetUnitCoherence
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {T S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (X : MarkedSSetOver T)

private def markedBaseChangeUnit :
    (coherentMarkedStraighteningFunctor φ).obj X ⟶
      (restrict i).obj ((coherentMarkedStraighteningFunctor ψ).obj ((Over.map (sharp.map p)).obj X)) :=
  (extendAdjunction i).homEquiv _ _ ((coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X)

private def markedSourceChangeUnit :
    (coherentMarkedStraighteningFunctor (φ ≫ i)).obj X ⟶
      (coherentMarkedStraighteningFunctor ψ).obj ((Over.map (sharp.map p)).obj X) :=
  eqToHom (congrArg (fun v ↦ (coherentMarkedStraighteningFunctor v).obj X) h.symm) ≫
    (coherentMarkedStraighteningSourceChange p ψ).inv.app X

/-- The left base-change comparison transposes to the original marked
target-change unit followed by restriction of the original source change. -/
private theorem markedBaseChangeUnit_source_target :
    markedBaseChangeUnit p i φ ψ h X =
      originalMarkedTargetUnit φ i X ≫ (restrict i).map (markedSourceChangeUnit p i φ ψ h X) := by
  let a := extendAdjunction i
  let m := (coherentMarkedStraighteningTargetChange φ i).inv.app X
  let s := markedSourceChangeUnit p i φ ψ h X
  have heq :
      (coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X = m ≫ s := by
    unfold coherentMarkedStraighteningPullbackLeftIso
    simp only [Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app, Category.assoc, m, s, markedSourceChangeUnit]
  change a.homEquiv _ _ ((coherentMarkedStraighteningPullbackLeftIso p i φ ψ h).inv.app X) =
    a.homEquiv _ _ m ≫ (restrict i).map s
  rw [heq, a.homEquiv_naturality_right]

end
end HigherToposTheory
