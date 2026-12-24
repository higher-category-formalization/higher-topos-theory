module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningLocalSharpEquivalence
public import HigherToposTheory.Chapter3.MarkedPresheafSharpPointDetection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLocalSharpEquivalence
import all HigherToposTheory.Chapter3.MarkedPresheafSharpPointDetection
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpAdjunctionEquivalence
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpEnd
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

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
local notation "MD" => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

variable [ModelCategory (MarkedSSetOver S)] [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]

/-- The original counit on a fibrant-cofibrant marked diagram is a weak
equivalence exactly when the original sharp unstraightening maps into all
fibrant-cofibrant marked targets are geometric weak equivalences. -/
private theorem originalSharpEnd_equivalences_iff_counit
    (hQ : IsQuillenAdjunction (markedAdj (S := S)))
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hPC : cofibrations MD = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences MD = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations MD = projectiveFibrations (coherentRealization.obj S))
    (hAll : ∀ W : MarkedSSetOver S, IsCofibrant W)
    (F : MD) [IsCofibrant F] [IsFibrant F] :
    (∀ (G : MD) [IsCofibrant G] [IsFibrant G],
      simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G)) ↔
    WeakEquivalence ((markedAdj (S := S)).counit.app F) := by
  constructor
  · intro h
    let X := (markedUn (S := S)).obj F
    let A := (stId S).obj X
    let c : A ⟶ F := (markedAdj (S := S)).counit.app F
    change WeakEquivalence c
    let : IsCofibrant X := hAll X
    let : IsCofibrant A := isCofibrant_stId_of_Quillen hQ X
    let W := simplicialGeometricWeakEquivalences.{u}
    let : W.HasTwoOutOfThreeProperty := by
      dsimp only [W]
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    apply weakEquivalence_of_markedSharpEndPrecomp hPC hPW hPF c
    intro G _ _
    exact W.of_postcomp _ _
      (geometricWeakEquivalence_markedOriginalSharpAdjunctionMap hQ hC hW hPC hPW hAll X G) (h G)
  · intro h G _ _
    exact geometricWeakEquivalence_originalSharpEnd_of_counit hQ hC hW hPC hPW hPF hAll F G

/-- The ordinary weak-equivalence criterion for the original local
adjunction supplies its original sharp mapping-space comparison. -/
private theorem originalSharpEnd_equivalences_of_localCriterion
    (hQ : IsQuillenAdjunction (markedAdj (S := S)))
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hPC : cofibrations MD = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences MD = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations MD = projectiveFibrations (coherentRealization.obj S))
    (hAll : ∀ W : MarkedSSetOver S, IsCofibrant W)
    (hEq : hQ.WeakEquivalenceCriterion) (F G : MD)
    [IsCofibrant F] [IsFibrant F] [IsFibrant G] :
    simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd F G) := by
  let E := markedAdj (S := S)
  let X := (markedUn (S := S)).obj F
  let Y := (stId S).obj X
  let e : Y ⟶ F := E.counit.app F
  let : IsCofibrant X := hAll X
  have he : (E.homEquiv X F).symm (𝟙 X) = e := (E.homEquiv_counit X F _).trans
    ((congrArg (· ≫ e) ((stId S).map_id X)).trans (Category.id_comp _))
  have h := (hEq X F (𝟙 X)).1 (inferInstance : WeakEquivalence (𝟙 X))
  let : WeakEquivalence e := he ▸ h
  let : WeakEquivalence (E.counit.app F) := inferInstanceAs (WeakEquivalence e)
  exact geometricWeakEquivalence_originalSharpEnd_of_counit hQ hC hW hPC hPW hPF hAll F G

end
end HigherToposTheory
