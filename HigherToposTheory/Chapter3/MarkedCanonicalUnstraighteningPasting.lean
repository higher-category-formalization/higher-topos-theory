module

public import HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullback
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {A T S : SSet.{u}} (g : T ⟶ S)
variable (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))

private def canonicalUnstraighteningNatIso :
    (markedUn (S := S)) ⋙ markedCanonicalPull g ≅ realizedRestriction g ⋙ markedUn (S := T) :=
  (Functor.isoWhiskerLeft (markedUn (S := S)) (markedCanonicalPullNatIso g)) ≪≫ unstraighteningRestriction g

private abbrev canonicalUnstraighteningIso := (canonicalUnstraighteningNatIso g).app F

private theorem canonicalUnstraighteningIso_inv_fst :
    (canonicalUnstraighteningIso g F).inv.left ≫ sharpMappingPullbackToOriginal (unstraightenedGlobal F) g =
      (originalUnstraighteningProjection g F).left := by
  let e := (unstraighteningRestriction g).app F
  let f := markedCanonicalPullbackIso g (unstraightenedGlobal F)
  let z := sharpMappingPullback_isPullback (unstraightenedGlobal F) g
  change (e.inv.left ≫ f.inv.left) ≫ sharpMappingPullbackToOriginal (unstraightenedGlobal F) g = _
  rw [Category.assoc]
  exact congrArg (e.inv.left ≫ ·) z.isoPullback_inv_fst

private theorem canonicalUnstraighteningIso_hom_proj :
    (canonicalUnstraighteningIso g F).hom.left ≫ (originalUnstraighteningProjection g F).left =
      sharpMappingPullbackToOriginal (unstraightenedGlobal F) g := by
  let e := canonicalUnstraighteningIso g F
  rw [← canonicalUnstraighteningIso_inv_fst g F, ← Category.assoc]
  have h := congrArg (fun k : sharpMappingPullback (unstraightenedGlobal F) g ⟶
    sharpMappingPullback (unstraightenedGlobal F) g ↦ k.left) e.hom_inv_id
  exact (congrArg (· ≫ sharpMappingPullbackToOriginal (unstraightenedGlobal F) g) h).trans (Category.id_comp _)

private theorem canonicalUnstraighteningIso_naturality {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)}
    (f : F ⟶ G) :
    sharpPullbackMap ((markedUn (S := S)).map f) g ≫ (canonicalUnstraighteningIso g G).hom =
      (canonicalUnstraighteningIso g F).hom ≫ (markedUn (S := T)).map ((realizedRestriction g).map f) :=
  (canonicalUnstraighteningNatIso g).hom.naturality f

private theorem canonicalUnstraighteningIso_paste
    (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) :
    (canonicalUnstraighteningIso a F).hom ≫ (originalLocalEdgeIso p g a F h).hom =
      (canonicalPullbackPasting g p a h (unstraightenedGlobal F)).hom ≫
        sharpPullbackMap (canonicalUnstraighteningIso g F).hom p ≫
        (canonicalUnstraighteningIso p ((realizedRestriction g).obj F)).hom := by
  let E := canonicalUnstraighteningIso a F
  let C := canonicalUnstraighteningIso g F
  let G := (realizedRestriction g).obj F
  let P := canonicalUnstraighteningIso p G
  let K := canonicalPullbackPasting g p a h (unstraightenedGlobal F)
  let M := sharpPullbackMap C.hom p
  let O := originalLocalEdgeIso p g a F h
  let q := originalUnstraighteningProjection p G
  let r := originalUnstraighteningProjection g F
  let t := originalUnstraighteningProjection a F
  let Z := unstraightenedGlobal F
  let z := sharpMappingPullbackTo Z g p h
  let f := E.hom ≫ O.hom
  let k := K.hom ≫ M ≫ P.hom
  have hl : f.left ≫ q.left ≫ r.left = sharpMappingPullbackToOriginal Z a := by
    change (E.hom.left ≫ O.hom.left) ≫ q.left ≫ r.left = _
    have he : (O.hom.left ≫ q.left) ≫ r.left = t.left :=
      originalLocalEdgeProjection_comp p g a F h
    rw [Category.assoc, ← Category.assoc O.hom.left q.left r.left, he]
    exact canonicalUnstraighteningIso_hom_proj a F
  have hr : k.left ≫ q.left ≫ r.left = sharpMappingPullbackToOriginal Z a := by
    change (K.hom.left ≫ M.left ≫ P.hom.left) ≫ q.left ≫ r.left = _
    have hP : P.hom.left ≫ q.left = sharpMappingPullbackToOriginal (unstraightenedLocal g F) p :=
      canonicalUnstraighteningIso_hom_proj p G
    have hM : M.left ≫ sharpMappingPullbackToOriginal (unstraightenedLocal g F) p =
        sharpMappingPullbackToOriginal (sharpMappingPullback Z g) p ≫ C.hom.left :=
      sharpPullbackMap_fst C.hom p
    have hK : K.hom.left ≫ sharpMappingPullbackToOriginal (sharpMappingPullback Z g) p = z :=
      canonicalPullbackPasting_fst g p a h Z
    have hC : C.hom.left ≫ r.left = sharpMappingPullbackToOriginal Z g :=
      canonicalUnstraighteningIso_hom_proj g F
    have hz : z ≫ sharpMappingPullbackToOriginal Z g = sharpMappingPullbackToOriginal Z a :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, Category.assoc M.left, ← Category.assoc P.hom.left q.left r.left, hP,
      ← Category.assoc M.left (sharpMappingPullbackToOriginal (unstraightenedLocal g F) p), hM,
      Category.assoc, hC, ← Category.assoc K.hom.left, hK, hz]
  let d := isPullback_originalUnstraighteningProjection p G
  let v := isPullback_originalUnstraighteningProjection g F
  apply Over.OverMorphism.ext
  apply d.hom_ext
  · apply v.hom_ext
    · rw [Category.assoc, Category.assoc]
      exact hl.trans hr.symm
    · rw [Category.assoc, Category.assoc]
      exact (congrArg (f.left ≫ ·) (Over.w q)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sharp.map p) (Over.w f)).trans
          ((congrArg (· ≫ sharp.map p) (Over.w k)).symm.trans
            ((Category.assoc _ _ _).trans (congrArg (k.left ≫ ·) (Over.w q).symm)))))
  · exact (Over.w f).trans (Over.w k).symm

end
end HigherToposTheory
