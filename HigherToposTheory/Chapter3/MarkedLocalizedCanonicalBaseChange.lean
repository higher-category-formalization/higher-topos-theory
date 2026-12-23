module

public import HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
public import HigherToposTheory.Chapter3.MarkedUnstraighteningLocalizedBaseChange
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLocalizedBaseChange
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedPasting
import all HigherToposTheory.Chapter3.MarkedModelRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {S T : SSet.{u}} (g : T ⟶ S)

private abbrev OriginalDg (S : SSet.{u}) := MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

variable [ModelCategory (OriginalDg S)] [ModelCategory (OriginalDg T)]
  [ModelCategory (MarkedSSetOver S)] [ModelCategory (MarkedSSetOver T)]

/-- The exact canonical base-change map for the original unstraightening
intertwines the action of the localized right Quillen functors. -/
private theorem canonicalUnstraightening_fibrantLocalizedBaseChange
    (hS : IsQuillenAdjunction (markedAdj (S := S))) (hT : IsQuillenAdjunction (markedAdj (S := T)))
    (hP : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map g)))
    (hR : IsQuillenAdjunction (extendAdjunction (coherentRealization.map g)))
    (hWS : weakEquivalences (OriginalDg S) = projectiveWeakEquivalences (coherentRealization.obj S))
    (hWT : weakEquivalences (OriginalDg T) = projectiveWeakEquivalences (coherentRealization.obj T))
    {F G : OriginalDg S} [IsFibrant F] [IsFibrant G]
    (e : Q[OriginalDg S].obj F ≅ Q[OriginalDg S].obj G) :
    letI : IsFibrant ((realizedRestriction g).obj F) := hR.isFibrant_rightObj F
    letI : IsFibrant ((realizedRestriction g).obj G) := hR.isFibrant_rightObj G
    letI : IsFibrant ((markedUn (S := S)).obj F) := hS.isFibrant_rightObj F
    letI : IsFibrant ((markedUn (S := S)).obj G) := hS.isFibrant_rightObj G
    fibrantLocalizedMap (markedCanonicalBaseChange_isQuillenAdjunction g hP) (fibrantLocalizedMap hS e.hom) ≫
        Q[MarkedSSetOver T].map (canonicalUnstraighteningIso g G).hom =
      Q[MarkedSSetOver T].map (canonicalUnstraighteningIso g F).hom ≫
        fibrantLocalizedMap hT (markedLocalizedRestrictMap (coherentRealization.map g) hWT hWS e.hom) := by
  have hn := fibrantLocalizedMap_paste_iso hS (markedCanonicalBaseChange_isQuillenAdjunction g hP) hR hT
    (canonicalUnstraighteningNatIso g) e
  rw [fibrantLocalizedMap_markedRestriction _ hWT hWS hR e] at hn
  exact hn

end
end HigherToposTheory
