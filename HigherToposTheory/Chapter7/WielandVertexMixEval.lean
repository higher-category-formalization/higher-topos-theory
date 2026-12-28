module

public import HigherToposTheory.Chapter7.WielandEMDiscrete
public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import HigherToposTheory.Chapter7.WielandPointRepresentative
import HigherToposTheory.Chapter7.WielandTowerClasses

/-!
# Vertex evaluation of pointed degree-zero classes

For HTT Warning 7.2.2.31, relative homotopies into `EM 0` have equal
endpoints, so evaluation at a vertex is independent of the representative.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.VertexMix

open SimplicialEilenbergMacLane

variable {X : SSet.{0}}

/-- Evaluate a pointed degree-zero class at any vertex of its source. -/
noncomputable def ev {x : X _⦋0⦌} (a : PointH x 0) (y : X _⦋0⦌) : ZMod 2 :=
  emEval (Quot.out a).map y

/-- Evaluation agrees with the value of every pointed representative. -/
theorem ev_rep (x : X _⦋0⦌) (f : X ⟶ EM 0)
    (hf : f.app _ x = zeroVertex (ZMod 2) 0) (y : X _⦋0⦌) :
    ev (pointRep x f hf) y = emEval f y := by
  let u := Quot.out (pointRep x f hf)
  let v := RelativeMorphism.ofSimplex₀ f x (zeroVertex (ZMod 2) 0) hf
  have h := homotopy_of_class_eq u v (Quot.out_eq (pointRep x f hf))
  exact congrArg (fun g => emEval g y)
    ((relCylinder_em_zero_iff _ _ _).mp ((RelCylinder.iff_homotopy u v).mpr h))

end HigherToposTheory.WielandTower.VertexMix
