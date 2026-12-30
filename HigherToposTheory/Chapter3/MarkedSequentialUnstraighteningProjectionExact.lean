module
public import HigherToposTheory.Chapter3.MarkedSequentialRestrictedLimitGluingExact
public import HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
public import HigherToposTheory.Chapter3.MarkedOriginalDiagramPasting
import all HigherToposTheory.Chapter3.MarkedSequentialIsoColimitGluingExact
import all HigherToposTheory.Chapter3.MarkedSequentialSliceMapGluing
import all HigherToposTheory.Chapter3.MarkedOriginalDiagramPasting
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection

section
open CategoryTheory Limits SSet
universe u
namespace HigherToposTheory
open MarkedSSet MarkedSimplicialPresheafDiagram
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {A T S : SSet.{u}} (g : T ⟶ S) (p : A ⟶ T) (a : A ⟶ S) (w : p ≫ g = a)
  (H : MarkedRealizedDiagram S)

private def originalSliceImageProjection {F : MarkedRealizedDiagram T}
    (q : realizedLocalDiagram g H ⟶ F) :
    sharpMappingPullback (unstraightenedGlobal H) g ⟶ unstraightenedGlobal F :=
  (canonicalUnstraighteningIso g H).hom ≫ (markedUn (S := T)).map q

private def originalSliceImageTransition {F : MarkedRealizedDiagram T} {G : MarkedRealizedDiagram A}
    (t : realizedLocalDiagram p F ⟶ G) :
    sharpMappingPullback (unstraightenedGlobal F) p ⟶ unstraightenedGlobal G :=
  (canonicalUnstraighteningIso p F).hom ≫ (markedUn (S := A)).map t

/-- The compatible projections of the original localized diagrams
give compatible projections of their original marked slice images. -/
private theorem originalSliceImageProjection_compatible
    {F : MarkedRealizedDiagram T} {G : MarkedRealizedDiagram A}
    (q : realizedLocalDiagram g H ⟶ F) (r : realizedLocalDiagram a H ⟶ G)
    (t : realizedLocalDiagram p F ⟶ G)
    (h : (originalDiagramPasting g p a w H).hom ≫ (realizedRestriction p).map q ≫ t = r) :
    (canonicalPullbackPasting g p a w (unstraightenedGlobal H)).hom ≫
        sharpPullbackMap (originalSliceImageProjection g H q) p ≫ originalSliceImageTransition p t =
      originalSliceImageProjection a H r := by
  let K := (canonicalPullbackPasting g p a w (unstraightenedGlobal H)).hom
  let L := (canonicalUnstraighteningIso g H).hom
  let B := (canonicalUnstraighteningIso p F).hom
  let C := (canonicalUnstraighteningIso p (realizedLocalDiagram g H)).hom
  let P := markedCanonicalPull p
  let U := markedUn (S := A)
  let V := markedUn (S := T)
  let d := (canonicalUnstraighteningIso a H).hom
  let o := (originalLocalEdgeIso p g a H w).hom
  let j := (realizedRestriction p).map q
  have h₁ : P.map (V.map q) ≫ B = C ≫ U.map j := canonicalUnstraighteningIso_naturality p q
  have h₂ : d ≫ o = K ≫ P.map L ≫ C := canonicalUnstraighteningIso_paste g H p a w
  have h₃ : o ≫ U.map j ≫ U.map t = U.map r := by
    let s := (originalDiagramPasting g p a w H).hom
    have he : U.map s = o := originalDiagramPasting_hom_unstraightening g p a w H
    have h' := congrArg U.map h
    rw [U.map_comp, U.map_comp] at h'
    exact (congrArg (· ≫ U.map j ≫ U.map t) he).symm.trans h'
  change K ≫ P.map (L ≫ V.map q) ≫ B ≫ U.map t = d ≫ U.map r
  rw [P.map_comp, Category.assoc, ← Category.assoc (P.map (V.map q)), h₁, Category.assoc,
    ← Category.assoc (P.map L), ← Category.assoc K, ← h₂, Category.assoc, h₃]

variable {E : ℕ ⥤ SSet.{u}} (c : Cocone E)

private theorem originalDiagramPasting_realizedSequentialColimit (n : ℕ)
    (H : MarkedRealizedDiagram c.pt) :
    (sequentialColimitRestrictionIso (coherentRealization.mapCocone c) H n).hom =
      (originalDiagramPasting (sequentialBaseLeg c (n + 1)) (sequentialBaseStep (E := E) n)
        (sequentialBaseLeg c n) (sequentialBaseStep_comp c n) H).hom := by
  have h := originalDiagramPasting_hom_eqToHom (sequentialBaseLeg c (n + 1))
    (sequentialBaseStep (E := E) n) (sequentialBaseLeg c n) (sequentialBaseStep_comp c n) H
  exact h.symm

end
end HigherToposTheory
