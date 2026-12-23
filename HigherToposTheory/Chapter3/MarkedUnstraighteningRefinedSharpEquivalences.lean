module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpRestriction
public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {S : SSet.{u}}

private theorem geometricWeakEquivalence_sharpMapOver_of_cartesianEquivalence
    {X Y Z : MarkedSSetOver S} (f : X ⟶ Y) (hf : IsCartesianEquivalence f)
    (hZ : markedAnodyne.rlp Z.hom) :
    simplicialGeometricWeakEquivalences (sharpMapOverPrecomp f Z) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (sharpMapOverPrecomp_of_natural_test f ((isCartesianEquivalence_iff_sharpMapOverPrecomp f).1 hf) Z hZ)

/-- The marked slice leg of the refinement roof is a geometric weak
equivalence, using the original right Quillen functor and sharp test. -/
private theorem geometricWeakEquivalence_sharpUn_precomp_of_trivialFibration
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    [ModelCategory (MarkedSSetOver S)]
    (hW : ∀ {X Y : MarkedSSetOver S} (f : X ⟶ Y), weakEquivalences (MarkedSSetOver S) f →
      IsCartesianEquivalence f)
    (h : IsQuillenAdjunction (markedAdj (S := S)))
    {Q F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (q : Q ⟶ F) (hq : trivialFibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) q)
    (hG : markedAnodyne.rlp ((markedUn (S := S)).obj G).hom) :
    simplicialGeometricWeakEquivalences
      (sharpMapOverPrecomp ((markedUn (S := S)).map q) ((markedUn (S := S)).obj G)) := by
  let U := markedUn (S := S)
  have hu : trivialFibrations (MarkedSSetOver S) (U.map q) := h.map_trivialFibration q hq
  exact geometricWeakEquivalence_sharpMapOver_of_cartesianEquivalence (U.map q) (hW _ hu.2) hG

/-- The original marked sharp end and the slice sharp mapping space compare
to the sharp unstraightening map on the refined source, by geometric weak
equivalences on both sides of the roof. -/
private theorem markedRefinement_sharpRoof
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj S))]
    [ModelCategory (MarkedSSetOver S)]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) =
      projectiveCofibrations (coherentRealization.obj S))
    (hPF : fibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) =
      projectiveFibrations (coherentRealization.obj S))
    (hW : ∀ {X Y : MarkedSSetOver S} (f : X ⟶ Y), weakEquivalences (MarkedSSetOver S) f →
      IsCartesianEquivalence f)
    (h : IsQuillenAdjunction (markedAdj (S := S)))
    {P Q F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    [IsCofibrant P] [IsCofibrant Q] [IsFibrant G]
    (i : P ⟶ Q) [WeakEquivalence i]
    (q : Q ⟶ F) (hq : trivialFibrations (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) q)
    (hG : markedAnodyne.rlp ((markedUn (S := S)).obj G).hom) :
    simplicialGeometricWeakEquivalences (markedSharpEndPrecomp i G) ∧
      simplicialGeometricWeakEquivalences
        (sharpMapOverPrecomp ((markedUn (S := S)).map q) ((markedUn (S := S)).obj G)) :=
  ⟨geometricWeakEquivalence_markedSharpEndPrecomp hPC hPF G i,
    geometricWeakEquivalence_sharpUn_precomp_of_trivialFibration hW h q hq hG⟩

end
end HigherToposTheory
