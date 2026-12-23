module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalProjectionComposition
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalProjectionComposition
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjectionPasting
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSourceChangeComposition

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {A B P : SSet.{u}} (p : A ⟶ B) (q : B ⟶ P) (u : A ⟶ P)
  (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj P))

private def originalLocalEdgeIso (h : p ≫ q = u) :
    unstraightenedLocal u F ≅ unstraightenedLocal p ((restrict (coherentRealization.map q)).obj F) :=
  by
    subst u
    exact (markedUn (S := A)).mapIso ((realizedRestrictionPastingIso p q).app F)

private def originalLocalEdgeProjection (h : p ≫ q = u) :
    (basePush p).obj (unstraightenedLocal u F) ⟶ unstraightenedLocal q F :=
  (basePush p).map (originalLocalEdgeIso p q u F h).hom ≫
    originalUnstraighteningProjection p ((restrict (coherentRealization.map q)).obj F)

private theorem labelPushPastingIso_left (X : MarkedSSetOver A) :
    ((labelPushPastingIso p q).hom.app X).left = 𝟙 X.left := by
  let h := congrArg (fun L ↦ L.obj X) (markedBasePushforward_comp p q)
  change (eqToHom h).left = _
  exact (Over.eqToHom_left h).trans (eqToHom_refl _ _)

/-- The actual local projection over an edge is itself the marked
pullback of the original unstraightening over the larger base. -/
private theorem isPullback_originalLocalEdgeProjection (h : p ≫ q = u) :
    IsPullback (originalLocalEdgeProjection p q u F h).left (unstraightenedLocal u F).hom
      (unstraightenedLocal q F).hom (sharp.map p) := by
  let e := originalLocalEdgeIso p q u F h
  let f := originalUnstraighteningProjection p ((restrict (coherentRealization.map q)).obj F)
  let s := isPullback_originalUnstraighteningProjection p ((restrict (coherentRealization.map q)).obj F)
  let z := (Over.forget (sharp.obj A)).mapIso e
  refine s.of_iso' z (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change e.hom.left ≫ f.left = (e.hom.left ≫ f.left) ≫ 𝟙 _
    exact (Category.comp_id _).symm
  · change e.hom.left ≫ _ = (unstraightenedLocal u F).hom ≫ 𝟙 _
    exact (Over.w e.hom).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem originalUnstraighteningProjection_comp_left_exact :
    (originalUnstraighteningProjection (p ≫ q) F).left =
      ((markedUn (S := A)).map ((realizedRestrictionPastingIso p q).hom.app F)).left ≫
      ((labelPushPastingIso p q).hom.app
        (unstraightenedLocal p ((restrict (coherentRealization.map q)).obj F))).left ≫
      (originalUnstraighteningProjection p ((restrict (coherentRealization.map q)).obj F)).left ≫
      (originalUnstraighteningProjection q F).left :=
  congrArg (fun k : (basePush (p ≫ q)).obj (unstraightenedLocal (p ≫ q) F) ⟶
    unstraightenedGlobal F ↦ k.left) (originalUnstraighteningProjection_comp_exact p q F)

private theorem comp_eq_of_inserted_identity {C : Type*} [Category C] {W X Y Z : C}
    (e : W ⟶ X) (d : X ⟶ X) (f : X ⟶ Y) (w : Y ⟶ Z) (k : W ⟶ Z)
    (h : k = e ≫ d ≫ f ≫ w) (hd : d = 𝟙 X) : (e ≫ f) ≫ w = k := by
  rw [h, hd, Category.id_comp, Category.assoc]

/-- Composing the exact local projection with the global projection is
the original projection from the small base, through the given base
composition equation. -/
private theorem originalLocalEdgeProjection_comp (h : p ≫ q = u) :
    (originalLocalEdgeProjection p q u F h).left ≫ (originalUnstraighteningProjection q F).left =
      (originalUnstraighteningProjection u F).left := by
  subst u
  let e := ((markedUn (S := A)).map ((realizedRestrictionPastingIso p q).hom.app F)).left
  let d := ((labelPushPastingIso p q).hom.app
    (unstraightenedLocal p ((restrict (coherentRealization.map q)).obj F))).left
  let f := (originalUnstraighteningProjection p ((restrict (coherentRealization.map q)).obj F)).left
  let w := (originalUnstraighteningProjection q F).left
  let k := (originalUnstraighteningProjection (p ≫ q) F).left
  change (e ≫ f) ≫ w = k
  exact comp_eq_of_inserted_identity e d f w k (originalUnstraighteningProjection_comp_left_exact p q F)
    (labelPushPastingIso_left p q _)

end
end HigherToposTheory
