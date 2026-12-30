module

public import HigherToposTheory.Chapter3.MarkedStraighteningSharpAdjunctionEquivalence
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpAdjunctionEquivalence
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpEnd
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S : SSet.{u}}
local notation "D" => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

/-- A projectively weak-equivalent original counit gives the sharp
unstraightening equivalence on its own original mapping space. -/
private theorem geometricWeakEquivalence_originalSharpEnd_of_counit
    [ModelCategory (MarkedSSetOver S)] [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    (hQ : IsQuillenAdjunction (markedAdj (S := S)))
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hPC : cofibrations D = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences D = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations D = projectiveFibrations (coherentRealization.obj S))
    (hAll : ∀ W : MarkedSSetOver S, IsCofibrant W)
    (F G : D) [IsCofibrant F] [IsFibrant G] [WeakEquivalence ((markedAdj (S := S)).counit.app F)] :
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) := by
  let X := (markedUn (S := S)).obj F
  let Y := (stId S).obj X
  let e : Y ⟶ F := (markedAdj (S := S)).counit.app F
  let : IsCofibrant X := hAll X
  let : IsCofibrant Y := isCofibrant_stId_of_Quillen hQ X
  let : WeakEquivalence e := inferInstanceAs (WeakEquivalence ((markedAdj (S := S)).counit.app F))
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  change W (markedSharpEndPrecomp e G ≫ markedOriginalSharpAdjunctionMap X G)
  exact W.comp_mem _ _ (geometricWeakEquivalence_markedSharpEndPrecomp hPC hPF G e)
    (geometricWeakEquivalence_markedOriginalSharpAdjunctionMap hQ hC hW hPC hPW hAll X G)

end
end HigherToposTheory
