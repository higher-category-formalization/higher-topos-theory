module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
public import HigherToposTheory.Chapter3.MarkedUnstraighteningSharpCounitDetection
public import HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpEquivalences
import all HigherToposTheory.Chapter3.MarkedUnstraighteningSharpCounitDetection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpEquivalences
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : SSet.{u}}
local notation "D" => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

/-- At a base where the original marked Quillen criterion holds, all
three comparisons at the actual refined vertex are geometric weak
equivalences. The two outer maps are those of the original fat-bar
and unstraightening roofs. -/
private theorem markedSharpLocalVertex_of_originalCriterion
    [ModelCategory (MarkedSSetOver S)]
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    (hQ : IsQuillenAdjunction (markedAdj (S := S)))
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hPC : cofibrations D = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences D = projectiveWeakEquivalences (coherentRealization.obj S))
    (hPF : fibrations D = projectiveFibrations (coherentRealization.obj S))
    (hAll : ∀ W : MarkedSSetOver S, IsCofibrant W)
    (hEq : hQ.WeakEquivalenceCriterion) (F G : D) [IsFibrant G]
    (r : MarkedFatFibrantResolution F) [IsCofibrant (markedFatBar F)]
    (hG : markedAnodyne.rlp ((markedUn (S := S)).obj G).hom) :
    simplicialGeometricWeakEquivalences (markedSharpEndPrecomp r.fromFat G) ∧
      simplicialGeometricWeakEquivalences (coherentMarkedUnstraighteningOriginalSharpEnd r.obj G) ∧
      simplicialGeometricWeakEquivalences
        (sharpMapOverPrecomp ((markedUn (S := S)).map r.projection) ((markedUn (S := S)).obj G)) := by
  let : IsCofibrant r.obj := r.isCofibrant
  let : IsFibrant r.obj := r.isFibrant
  let : WeakEquivalence r.fromFat := (weakEquivalence_iff _).2 r.fromFatTrivialCofibration.2
  have hw {X Y : MarkedSSetOver S} (f : X ⟶ Y) (hf : weakEquivalences (MarkedSSetOver S) f) :
      IsCartesianEquivalence f := by
    change cartesianEquivalences S f
    exact hW ▸ hf
  have ⟨h₁, h₂⟩ := markedRefinement_sharpRoof hPC hPF hw hQ r.fromFat r.projection
    r.projectionTrivialFibration hG
  exact ⟨h₁, originalSharpEnd_equivalences_of_localCriterion hQ hC hW hPC hPW hPF hAll hEq r.obj G, h₂⟩

end
end HigherToposTheory
