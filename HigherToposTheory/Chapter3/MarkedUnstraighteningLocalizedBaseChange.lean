module

public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedPasting
public import HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
public import HigherToposTheory.Chapter3.MarkedModelRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedPasting
import all HigherToposTheory.Chapter3.MarkedModelRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
import all HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Dg" => MarkedSimplicialPresheafDiagram
local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem fibrantLocalizedMap_markedRestriction {A B : SmallSimplicialCategory.{u}}
    [ModelCategory (Dg A)] [ModelCategory (Dg B)]
    (i : A ⟶ B) (hWA : weakEquivalences (Dg A) = projectiveWeakEquivalences A)
    (hWB : weakEquivalences (Dg B) = projectiveWeakEquivalences B)
    (q : IsQuillenAdjunction (extendAdjunction i))
    {F G : Dg B} [IsFibrant F] [IsFibrant G]
    (e : Q[Dg B].obj F ≅ Q[Dg B].obj G) :
    fibrantLocalizedMap q e.hom = markedLocalizedRestrictMap i hWA hWB e.hom := by
  obtain ⟨K, p, r, hK, hp, hr, h⟩ := exists_fibrantTrivialFibrationSpan e
  let : IsFibrant K := hK
  have hf : trivialFibrations (Dg A) ((restrict i).map p) := q.map_trivialFibration p hp
  let : IsIso (Q[Dg A].map ((restrict i).map p)) :=
    Localization.inverts Q[Dg A] (weakEquivalences (Dg A)) _ hf.2
  apply (cancel_epi (Q[Dg A].map ((restrict i).map p))).1
  rw [fibrantLocalizedMap_span q p r e.hom h,
    ← markedLocalizedRestrictMap_map i hWA hWB p, ← markedLocalizedRestrictMap_comp, h,
    markedLocalizedRestrictMap_map]

variable {S T : SSet.{u}} (g : T ⟶ S)

private abbrev RealizedDg (S : SSet.{u}) := Dg (coherentRealization.obj S)

variable [ModelCategory (RealizedDg S)] [ModelCategory (RealizedDg T)]
  [ModelCategory (MarkedSSetOver S)] [ModelCategory (MarkedSSetOver T)]

/-- The original unstraightening isomorphism under base change transports
the derived images of the prescribed localized fibrant isomorphism. -/
private theorem originalUnstraightening_fibrantLocalizedBaseChange
    (hS : IsQuillenAdjunction (markedAdj (S := S))) (hT : IsQuillenAdjunction (markedAdj (S := T)))
    (hP : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map g)))
    (hR : IsQuillenAdjunction (extendAdjunction (coherentRealization.map g)))
    (hWS : weakEquivalences (RealizedDg S) = projectiveWeakEquivalences (coherentRealization.obj S))
    (hWT : weakEquivalences (RealizedDg T) = projectiveWeakEquivalences (coherentRealization.obj T))
    {F G : RealizedDg S} [IsFibrant F] [IsFibrant G]
    (e : Q[RealizedDg S].obj F ≅ Q[RealizedDg S].obj G) :
    letI : IsFibrant ((restrict (coherentRealization.map g)).obj F) := hR.isFibrant_rightObj F
    letI : IsFibrant ((restrict (coherentRealization.map g)).obj G) := hR.isFibrant_rightObj G
    letI : IsFibrant ((markedUn (S := S)).obj F) := hS.isFibrant_rightObj F
    letI : IsFibrant ((markedUn (S := S)).obj G) := hS.isFibrant_rightObj G
    fibrantLocalizedMap hT (markedLocalizedRestrictMap (coherentRealization.map g) hWT hWS e.hom) ≫
        Q[MarkedSSetOver T].map ((unstraighteningRestriction g).inv.app G) =
      Q[MarkedSSetOver T].map ((unstraighteningRestriction g).inv.app F) ≫
        fibrantLocalizedMap hP (fibrantLocalizedMap hS e.hom) := by
  have h := fibrantLocalizedMap_paste_iso hR hT hS hP (unstraighteningRestriction g).symm e
  rw [fibrantLocalizedMap_markedRestriction _ hWT hWS hR e] at h
  exact h

end
end HigherToposTheory
