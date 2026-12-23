module

public import HigherToposTheory.Chapter3.MarkedSharpSlicePointEdge
public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedOneLegPasting
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointEdge
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullback
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedOneLegPasting
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable {S T A : SSet.{u}} [ModelCategory (MarkedSSetOver A)] [ModelCategory (MarkedSSetOver T)]
  (g : T ⟶ S) (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a)
  (q : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map p)))
  {X Y : MarkedSSetOver S}
  [IsFibrant (sharpMappingPullback X g)] [IsFibrant (sharpMappingPullback Y g)]

private def localizedCanonicalSliceOverlap
    (e : Q[MarkedSSetOver T].obj (sharpMappingPullback X g) ≅ Q[MarkedSSetOver T].obj (sharpMappingPullback Y g)) :
    Q[MarkedSSetOver A].obj (sharpMappingPullback X a) ≅ Q[MarkedSSetOver A].obj (sharpMappingPullback Y a) :=
  Q[MarkedSSetOver A].mapIso (canonicalPullbackPasting g p a h X) ≪≫
    fibrantLocalizedIso (markedCanonicalBaseChange_isQuillenAdjunction p q) e ≪≫
      Q[MarkedSSetOver A].mapIso (canonicalPullbackPasting g p a h Y).symm

/-- The overlap isomorphism transported in the localized slice
agrees with restriction of any representative sharp vertex. -/
private theorem localizedCanonicalSliceOverlap_pointMap
    (e : Q[MarkedSSetOver T].obj (sharpMappingPullback X g) ≅ Q[MarkedSSetOver T].obj (sharpMappingPullback Y g))
    (v : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver (sharpMappingPullback X g) (sharpMappingPullback Y g) : SSet.{u}))
    (hv : Q[MarkedSSetOver T].map (sharpSlicePointMap _ _ v) = e.hom) :
    Q[MarkedSSetOver A].map (sharpSlicePointMap _ _
      (v ≫ sharpMapOverBaseRestrictionTo X Y g p h)) =
        (localizedCanonicalSliceOverlap g p a h q e).hom := by
  let Q := Q[MarkedSSetOver A]
  let k := canonicalPullbackPasting g p a h Y
  let t := sharpSlicePointMap _ _ (v ≫ sharpMapOverBaseRestrictionTo X Y g p h)
  let f := sharpSlicePointMap _ _ v
  let r := markedCanonicalBaseChange_isQuillenAdjunction p q
  have hk := congrArg Q.map (sharpSlicePointMap_edge X Y g p a h v)
  rw [Q.map_comp, Q.map_comp] at hk
  change Q.map t =
    Q.map (canonicalPullbackPasting g p a h X).hom ≫ fibrantLocalizedMap r e.hom ≫ Q.map k.inv
  rw [← hv, fibrantLocalizedMap_map]
  apply (cancel_mono (Q.map k.hom)).1
  change Q.map t ≫ Q.map k.hom =
    (Q.map (canonicalPullbackPasting g p a h X).hom ≫ Q.map (sharpPullbackMap f p) ≫ Q.map k.inv) ≫ Q.map k.hom
  rw [Category.assoc, Category.assoc (Q.map (sharpPullbackMap f p)),
    ← Q.map_comp k.inv k.hom, k.inv_hom_id, Q.map_id, Category.comp_id]
  exact hk

end
end HigherToposTheory
