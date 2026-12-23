module

public import HigherToposTheory.Chapter3.MarkedOriginalDiagramPasting
import all HigherToposTheory.Chapter3.MarkedOriginalDiagramPasting
public import HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedRestrictionNaturalComposition
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The localized overlap map in marked diagram descent uses the
same exact label pasting as the original two unstraightening
restrictions. -/
private theorem originalDiagramPasting_localizedOverlap {A T B S : SSet.{u}}
    {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
    (s : IsPushout i j l r) (F : MarkedRealizedDiagram S) [ModelCategory (MarkedRealizedDiagram A)]
    (t : IsPushout (coherentRealization.map i) (coherentRealization.map j)
      (coherentRealization.map l) (coherentRealization.map r)) :
    let Q := (weakEquivalences (MarkedRealizedDiagram A)).Q
    Q.map (originalDiagramPasting l i (i ≫ l) rfl F).hom ≫ localizedOverlap t F =
      Q.map (originalDiagramPasting r j (i ≫ l) s.w.symm F).hom := by
  let Q := (weakEquivalences (MarkedRealizedDiagram A)).Q
  let w := restrict_obj_pushout_overlap t F
  let x := (originalDiagramPasting l i (i ≫ l) rfl F).hom
  let y := (originalDiagramPasting r j (i ≫ l) s.w.symm F).hom
  change Q.map x ≫ Q.map (eqToHom w) = Q.map y
  let d {R : SSet.{u}} (a : R ⟶ S) := realizedLocalDiagram a F
  let u : d (i ≫ l) = (restrict (coherentRealization.map i)).obj (d l) :=
    (congrArg (fun k ↦ (restrict k).obj F) (realizedEdge_w i l (i ≫ l) rfl)).symm.trans
      (restrict_obj_comp_eq (coherentRealization.map i) (coherentRealization.map l) F).symm
  let v : d (i ≫ l) = (restrict (coherentRealization.map j)).obj (d r) :=
    (congrArg (fun k ↦ (restrict k).obj F) (realizedEdge_w j r (i ≫ l) s.w.symm)).symm.trans
      (restrict_obj_comp_eq (coherentRealization.map j) (coherentRealization.map r) F).symm
  have hx : x = eqToHom u := originalDiagramPasting_hom_eqToHom l i (i ≫ l) rfl F
  have hy : y = eqToHom v := originalDiagramPasting_hom_eqToHom r j (i ≫ l) s.w.symm F
  have hxy : x ≫ eqToHom w = y :=
    (congrArg (· ≫ eqToHom w) hx).trans ((eqToHom_trans u w).trans hy.symm)
  exact (Q.map_comp _ _).symm.trans (congrArg Q.map hxy)

end
end HigherToposTheory
