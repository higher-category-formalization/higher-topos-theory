module

public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedIso
public import HigherToposTheory.Chapter3.MarkedOriginalDiagramOverlap
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedIso
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedOriginalDiagramOverlap
import all HigherToposTheory.Chapter3.MarkedOriginalDiagramPasting
import all HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedModelRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedBergnerLocalizedRestriction
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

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

private theorem attachmentOverlapAgreement {C : Type*} [Category C] {X Y Z F G : C}
    (a b : X ≅ Y) (h : Y ≅ Z) (p : Z ≅ F) (q : Z ≅ G) (e : F ≅ G) (f : X ≅ F) (g : X ≅ G)
    (ha : a ≪≫ h ≪≫ p = f) (hb : b ≪≫ h ≪≫ q = g)
    (hp : p ≪≫ e = q) (hf : f ≪≫ e = g) : a = b := by
  have hh : a ≪≫ h ≪≫ q = b ≪≫ h ≪≫ q := by
    rw [hb, ← hp, ← Iso.trans_assoc h, ← Iso.trans_assoc a, ha, hf]
  apply Iso.ext
  exact (cancel_mono (h ≪≫ q).hom).1 (congrArg Iso.hom hh)

variable {A T B S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
  (s : IsPushout i j l r)
  [ModelCategory (MarkedRealizedDiagram A)] [ModelCategory (MarkedRealizedDiagram T)]
  [ModelCategory (MarkedRealizedDiagram B)] [ModelCategory (MarkedSSetOver A)]

/-- The original diagram descent equality stays exact after applying
the original unstraightening on the overlap. -/
private theorem attachmentLocalizedProjection_overlap
    (t : IsPushout (coherentRealization.map i) (coherentRealization.map j)
      (coherentRealization.map l) (coherentRealization.map r))
    (qA : IsQuillenAdjunction (markedAdj (S := A)))
    (hWA : weakEquivalences (MarkedRealizedDiagram A) = projectiveWeakEquivalences (coherentRealization.obj A))
    (hWT : weakEquivalences (MarkedRealizedDiagram T) = projectiveWeakEquivalences (coherentRealization.obj T))
    (hWB : weakEquivalences (MarkedRealizedDiagram B) = projectiveWeakEquivalences (coherentRealization.obj B))
    (H : MarkedRealizedDiagram S) (F : MarkedRealizedDiagram T) (G : MarkedRealizedDiagram B)
    [IsFibrant (realizedLocalDiagram (i ≫ l) H)]
    [IsFibrant (realizedLocalDiagram i (realizedLocalDiagram l H))]
    [IsFibrant (realizedLocalDiagram j (realizedLocalDiagram r H))]
    [IsFibrant (realizedLocalDiagram i F)] [IsFibrant (realizedLocalDiagram j G)]
    (f : Q[MarkedRealizedDiagram T].obj (realizedLocalDiagram l H) ≅ Q[MarkedRealizedDiagram T].obj F)
    (g : Q[MarkedRealizedDiagram B].obj (realizedLocalDiagram r H) ≅ Q[MarkedRealizedDiagram B].obj G)
    (e : Q[MarkedRealizedDiagram A].obj (realizedLocalDiagram i F) ≅ Q[MarkedRealizedDiagram A].obj (realizedLocalDiagram j G))
    (h : markedLocalizedRestrictMap (coherentRealization.map i) hWA hWT f.hom ≫ e.hom =
      localizedOverlap t H ≫ markedLocalizedRestrictMap (coherentRealization.map j) hWA hWB g.hom) :
    Q[MarkedSSetOver A].mapIso (originalLocalEdgeIso i l (i ≫ l) H rfl) ≪≫
      fibrantLocalizedIso qA (markedLocalizedRestrictIso (coherentRealization.map i) hWA hWT f) ≪≫
      fibrantLocalizedIso qA e =
    Q[MarkedSSetOver A].mapIso (originalLocalEdgeIso j r (i ≫ l) H s.w.symm) ≪≫
      fibrantLocalizedIso qA (markedLocalizedRestrictIso (coherentRealization.map j) hWA hWB g) := by
  let Q := Q[MarkedRealizedDiagram A]
  let L := originalDiagramPasting l i (i ≫ l) rfl H
  let R := originalDiagramPasting r j (i ≫ l) s.w.symm H
  let a := markedLocalizedRestrictIso (coherentRealization.map i) hWA hWT f
  let b := markedLocalizedRestrictIso (coherentRealization.map j) hWA hWB g
  have hh : Q.mapIso L ≪≫ a ≪≫ e = Q.mapIso R ≪≫ b := by
    apply Iso.ext
    change Q.map L.hom ≫ a.hom ≫ e.hom = Q.map R.hom ≫ b.hom
    change a.hom ≫ e.hom = localizedOverlap t H ≫ b.hom at h
    rw [h, ← Category.assoc, originalDiagramPasting_localizedOverlap s H t]
  have h₁ : (markedUn (S := A)).mapIso L = originalLocalEdgeIso i l (i ≫ l) H rfl :=
    Iso.ext (originalDiagramPasting_hom_unstraightening l i (i ≫ l) rfl H)
  have h₂ : (markedUn (S := A)).mapIso R = originalLocalEdgeIso j r (i ≫ l) H s.w.symm :=
    Iso.ext (originalDiagramPasting_hom_unstraightening r j (i ≫ l) s.w.symm H)
  have h' := congrArg (fibrantLocalizedIso qA) hh
  rw [fibrantLocalizedIso_comp, fibrantLocalizedIso_comp, fibrantLocalizedIso_comp,
    fibrantLocalizedIso_map, fibrantLocalizedIso_map, h₁, h₂] at h'
  exact h'

end
end HigherToposTheory
