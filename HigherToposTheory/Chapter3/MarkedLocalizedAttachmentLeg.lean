module

public import HigherToposTheory.Chapter3.MarkedLocalizedCanonicalBaseChange
public import HigherToposTheory.Chapter3.MarkedLocalizedSliceOverlap
public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedIso
import all HigherToposTheory.Chapter3.MarkedLocalizedCanonicalBaseChange
import all HigherToposTheory.Chapter3.MarkedLocalizedSliceOverlap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedIso
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullback
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedModelRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedBergnerLocalizedRestriction

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem overlapLeg_conjugate {C : Type*} [Category C] {X X' F F' W V Y Z Z' : C}
    (x : X ≅ X') (f : X' ≅ F') (g : W ≅ F')
    (a : V ≅ W) (k : Y ≅ V) (c : Y ≅ Z) (o : Z ≅ Z')
    (u : W ≅ Z') (d : Z' ≅ F) (t : F' ≅ F)
    (h₁ : c ≪≫ o = k ≪≫ a ≪≫ u) (h₂ : g ≪≫ t = u ≪≫ d) :
    (x ≪≫ (f ≪≫ g.symm ≪≫ a.symm) ≪≫ k.symm) ≪≫ c ≪≫ o ≪≫ d = x ≪≫ f ≪≫ t := by
  rw [← Iso.trans_assoc c, h₁]
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, ← h₂]

variable {A T S : SSet.{u}} (g : T ⟶ S) (p : A ⟶ T) (a : A ⟶ S) (w : p ≫ g = a)
  [ModelCategory (MarkedSSetOver A)] [ModelCategory (MarkedSSetOver T)]
  [ModelCategory (MarkedRealizedDiagram A)] [ModelCategory (MarkedRealizedDiagram T)]

private def attachmentLocalImageIso
    (qT : IsQuillenAdjunction (markedAdj (S := T)))
    {X : MarkedSSetOver S} {H : MarkedRealizedDiagram S} {F : MarkedRealizedDiagram T}
    [IsFibrant (realizedLocalDiagram g H)] [IsFibrant F]
    (e : Q[MarkedRealizedDiagram T].obj (realizedLocalDiagram g H) ≅ Q[MarkedRealizedDiagram T].obj F)
    (f : Q[MarkedSSetOver T].obj (sharpMappingPullback X g) ≅ Q[MarkedSSetOver T].obj (unstraightenedGlobal F)) :
    Q[MarkedSSetOver T].obj (sharpMappingPullback X g) ≅
      Q[MarkedSSetOver T].obj (sharpMappingPullback (unstraightenedGlobal H) g) :=
  f ≪≫ (fibrantLocalizedIso qT e).symm ≪≫ Q[MarkedSSetOver T].mapIso (canonicalUnstraighteningIso g H).symm

private def attachmentInputOverlapIso
    (qP : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map p)))
    {X : MarkedSSetOver S} {F : MarkedRealizedDiagram T}
    [IsFibrant (sharpMappingPullback X g)] [IsFibrant (unstraightenedGlobal F)]
    (f : Q[MarkedSSetOver T].obj (sharpMappingPullback X g) ≅ Q[MarkedSSetOver T].obj (unstraightenedGlobal F)) :
    Q[MarkedSSetOver A].obj (sharpMappingPullback X a) ≅ Q[MarkedSSetOver A].obj (unstraightenedLocal p F) :=
  Q[MarkedSSetOver A].mapIso (canonicalPullbackPasting g p a w X) ≪≫
    fibrantLocalizedIso (markedCanonicalBaseChange_isQuillenAdjunction p qP) f ≪≫
    Q[MarkedSSetOver A].mapIso (canonicalUnstraighteningIso p F)

/-- On one attachment leg, replacing the local image by the chosen global
diagram image transports the same local comparison to the overlap. -/
private theorem attachmentLocalImageIso_overlap
    (qT : IsQuillenAdjunction (markedAdj (S := T)))
    (qA : IsQuillenAdjunction (markedAdj (S := A)))
    (qP : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map p)))
    (qR : IsQuillenAdjunction (extendAdjunction (coherentRealization.map p)))
    (hWT : weakEquivalences (MarkedRealizedDiagram T) = projectiveWeakEquivalences (coherentRealization.obj T))
    (hWA : weakEquivalences (MarkedRealizedDiagram A) = projectiveWeakEquivalences (coherentRealization.obj A))
    {X : MarkedSSetOver S} {H : MarkedRealizedDiagram S} {F : MarkedRealizedDiagram T}
    [IsFibrant (sharpMappingPullback X g)] [IsFibrant (sharpMappingPullback (unstraightenedGlobal H) g)]
    [IsFibrant (realizedLocalDiagram g H)] [IsFibrant F]
    (e : Q[MarkedRealizedDiagram T].obj (realizedLocalDiagram g H) ≅ Q[MarkedRealizedDiagram T].obj F)
    (f : Q[MarkedSSetOver T].obj (sharpMappingPullback X g) ≅ Q[MarkedSSetOver T].obj (unstraightenedGlobal F)) :
    letI : IsFibrant (unstraightenedGlobal F) := qT.isFibrant_rightObj F
    letI : IsFibrant (realizedLocalDiagram p (realizedLocalDiagram g H)) :=
      qR.isFibrant_rightObj (realizedLocalDiagram g H)
    letI : IsFibrant (realizedLocalDiagram p F) := qR.isFibrant_rightObj F
    localizedCanonicalSliceOverlap g p a w qP (X := X) (Y := unstraightenedGlobal H)
      (attachmentLocalImageIso g qT e f) ≪≫
      Q[MarkedSSetOver A].mapIso (canonicalUnstraighteningIso a H) ≪≫
      Q[MarkedSSetOver A].mapIso (originalLocalEdgeIso p g a H w) ≪≫
      fibrantLocalizedIso qA (markedLocalizedRestrictIso (coherentRealization.map p) hWA hWT e) =
    attachmentInputOverlapIso g p a w qP f := by
  let : IsFibrant (unstraightenedGlobal F) := qT.isFibrant_rightObj F
  let : IsFibrant (unstraightenedLocal g H) := qT.isFibrant_rightObj (realizedLocalDiagram g H)
  let : IsFibrant (realizedLocalDiagram p (realizedLocalDiagram g H)) :=
    qR.isFibrant_rightObj (realizedLocalDiagram g H)
  let : IsFibrant (realizedLocalDiagram p F) := qR.isFibrant_rightObj F
  let : IsFibrant ((markedUn (S := S) ⋙ markedCanonicalPull g).obj H) :=
    inferInstanceAs (IsFibrant (sharpMappingPullback (unstraightenedGlobal H) g))
  let q := markedCanonicalBaseChange_isQuillenAdjunction p qP
  let Q := Q[MarkedSSetOver A]
  let c := canonicalUnstraighteningIso g H
  let t := canonicalUnstraighteningIso p (realizedLocalDiagram g H)
  let k := canonicalPullbackPasting g p a w (unstraightenedGlobal H)
  let y := Q.mapIso (canonicalUnstraighteningIso a H)
  let o := Q.mapIso (originalLocalEdgeIso p g a H w)
  let d := fibrantLocalizedIso qA (markedLocalizedRestrictIso (coherentRealization.map p) hWA hWT e)
  let v := Q.mapIso (canonicalUnstraighteningIso p F)
  let b := fibrantLocalizedIso qT e
  let U := Q.mapIso (markedCanonicalPull p |>.mapIso c)
  have h₁ : y ≪≫ o = Q.mapIso k ≪≫ U ≪≫ Q.mapIso t := by
    apply Iso.ext
    have h := congrArg Q.map (canonicalUnstraighteningIso_paste g H p a w)
    change Q.map (canonicalUnstraighteningIso a H).hom ≫ Q.map (originalLocalEdgeIso p g a H w).hom =
      Q.map k.hom ≫ Q.map (sharpPullbackMap c.hom p) ≫ Q.map t.hom
    simpa only [Q.map_comp] using h
  have h₂ : fibrantLocalizedIso q b ≪≫ v = Q.mapIso t ≪≫ d := by
    apply Iso.ext
    exact canonicalUnstraightening_fibrantLocalizedBaseChange p qT qA qP qR hWT hWA e
  change (Q.mapIso (canonicalPullbackPasting g p a w X) ≪≫
      fibrantLocalizedIso q (f ≪≫ b.symm ≪≫ Q[MarkedSSetOver T].mapIso c.symm) ≪≫
      (Q.mapIso k).symm) ≪≫ y ≪≫ o ≪≫ d = _
  rw [fibrantLocalizedIso_comp, fibrantLocalizedIso_comp, fibrantLocalizedIso_symm, fibrantLocalizedIso_map]
  change (Q.mapIso (canonicalPullbackPasting g p a w X) ≪≫
      (fibrantLocalizedIso q f ≪≫ (fibrantLocalizedIso q b).symm ≪≫ U.symm) ≪≫
      (Q.mapIso k).symm) ≪≫ y ≪≫ o ≪≫ d =
    Q.mapIso (canonicalPullbackPasting g p a w X) ≪≫ fibrantLocalizedIso q f ≪≫ v
  exact overlapLeg_conjugate _ _ _ _ _ _ _ _ _ _ h₁ h₂

end
end HigherToposTheory
