module

public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChange
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private theorem mate_rearrange {D : Type*} [Category D] {X Y Z P Q M : D}
    (e : X ≅ Y) (u : Y ≅ Z) (w : P ≅ Q) (f : Z ⟶ Q) (g : X ⟶ P) (a : P ⟶ M)
    (h : e.hom ≫ u.hom ≫ f = g ≫ w.hom) :
    u.inv ≫ e.inv ≫ g ≫ a = f ≫ w.inv ≫ a := by
  have h' : e.hom ≫ u.hom ≫ f ≫ w.inv ≫ a = g ≫ a := by
    have h'' := congrArg (fun b ↦ b ≫ w.inv ≫ a) h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h''
  rw [← h', Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

private abbrev scalarBaseChangeIso (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :=
  (markedScalarFunctor A).mapIso ((realizedMarkedStraighteningLeftChange p).app X)

private abbrev pushProductIso (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :=
  (markedAttachmentProductPushforwardIso p A).app X

/-- Move the verified scalar square through the three original comparison
isomorphisms to the form used by the adjunction hom-set mate. -/
private theorem markedScalarChange_for_mate (A : MarkedSSet.{u}) (X : MarkedSSetOver T)
    {G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (a : markedScalarDiagram A ((stId S).obj ((basePush p).obj X)) ⟶ G) :
    (realizedMarkedStraighteningLeftChange p).inv.app ((markedAttachmentProduct A).obj X) ≫
      (stId S).map (pushProductIso p A X).hom ≫
      markedStraighteningScalarComparison A ((basePush p).obj X) ≫ a =
    (baseExtend p).map (markedStraighteningScalarComparison A X) ≫
      (markedScalarExtend (coherentRealization.map p) A).app ((stId T).obj X) ≫
      (scalarBaseChangeIso p A X).inv ≫ a := by
  let e := (stId S).mapIso (pushProductIso p A X).symm
  let u := (realizedMarkedStraighteningLeftChange p).app ((markedAttachmentProduct A).obj X)
  let w := scalarBaseChangeIso p A X
  let f := (baseExtend p).map (markedStraighteningScalarComparison A X) ≫
    (markedScalarExtend (coherentRealization.map p) A).app ((stId T).obj X)
  let g := markedStraighteningScalarComparison A ((basePush p).obj X)
  have h : e.hom ≫ u.hom ≫ f = g ≫ w.hom := markedScalarChange p A X
  exact (mate_rearrange e u w f g a h).trans
    (Category.assoc ((baseExtend p).map (markedStraighteningScalarComparison A X)) _ _)

private def originalScalarFamilyRestriction (A : MarkedSSet.{u}) (X : MarkedSSetOver T)
    {G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (a : markedScalarDiagram A ((stId S).obj ((basePush p).obj X)) ⟶ G) :
    markedScalarDiagram A ((stId T).obj X) ⟶ (restrict (coherentRealization.map p)).obj G :=
  (extendAdjunction (coherentRealization.map p)).homEquiv _ _
    ((markedScalarExtend (coherentRealization.map p) A).app ((stId T).obj X) ≫
      (scalarBaseChangeIso p A X).inv ≫ a)

/-- The scalar family on the smaller base is literally obtained by restricting
the original label family and precomposing with the original base-change unit. -/
private theorem originalScalarFamilyRestriction_eq (A : MarkedSSet.{u}) (X : MarkedSSetOver T)
    {G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (a : markedScalarDiagram A ((stId S).obj ((basePush p).obj X)) ⟶ G) :
    originalScalarFamilyRestriction p A X a =
      markedScalarMap A
        (markedBaseChangeUnit p (coherentRealization.map p) (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (Category.id_comp _).symm) X) ≫
      (markedScalarRestrictIso (coherentRealization.map p) A ((stId S).obj ((basePush p).obj X))).hom ≫
      (restrict (coherentRealization.map p)).map a := by
  let i := coherentRealization.map p
  let L := extend i
  let R := restrict i
  let adj := extendAdjunction i
  let Y := (stId T).obj X
  let Z := (stId S).obj ((basePush p).obj X)
  let u := ((realizedMarkedStraighteningLeftChange p).app X).inv
  let t := (markedScalarExtend i A).app Y
  let v := markedScalarMap A u
  let c := (markedScalarRestrictIso i A (L.obj Y)).hom
  let d := (markedScalarRestrictIso i A Z).hom
  have h₁ : adj.homEquiv _ _ t = markedScalarMap A (adj.unit.app Y) ≫ c :=
    (adj.homEquiv _ _).apply_symm_apply _
  have h₂ : c ≫ R.map v = markedScalarMap A (R.map u) ≫ d :=
    (markedScalarRestrictIso_hom_natural i A (L.obj Y) u).symm
  have h₃ : adj.unit.app Y ≫ R.map u =
      markedBaseChangeUnit p i (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm) X :=
    (adj.homEquiv_unit Y Z u).symm
  let b := markedScalarMap A (adj.unit.app Y)
  let l := markedScalarMap A (R.map u)
  let r := R.map a
  have hb : b ≫ l = markedScalarMap A
      (markedBaseChangeUnit p i (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm) X) :=
    (markedScalarMap_comp A (adj.unit.app Y) (R.map u)).symm.trans (congrArg (markedScalarMap A) h₃)
  change adj.homEquiv _ _ (t ≫ v ≫ a) = _
  calc
    _ = b ≫ (c ≫ R.map v) ≫ r := by
      rw [adj.homEquiv_naturality_right, h₁, R.map_comp, Category.assoc, Category.assoc]
    _ = (b ≫ l) ≫ d ≫ r := by rw [h₂, Category.assoc, Category.assoc]
    _ = _ := congrArg (· ≫ d ≫ r) hb

end
end HigherToposTheory
