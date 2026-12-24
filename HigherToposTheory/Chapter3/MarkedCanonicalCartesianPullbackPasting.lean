module

public import HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullback
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullback
import all HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

section

open CategoryTheory HomotopicalAlgebra Limits SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A T S : SSet.{u}} (g : T ⟶ S)

private def markedCanonicalPull : MarkedSSetOver S ⥤ MarkedSSetOver T where
  obj X := sharpMappingPullback X g
  map f := sharpPullbackMap f g
  map_id X := by
    apply Over.OverMorphism.ext
    apply (sharpMappingPullback_isPullback X g).hom_ext
    · rw [sharpPullbackMap_fst]
      change sharpMappingPullbackToOriginal X g ≫ 𝟙 X.left = 𝟙 _ ≫ sharpMappingPullbackToOriginal X g
      rw [Category.id_comp, Category.comp_id]
    · exact (Over.w (sharpPullbackMap (𝟙 X) g)).trans (Category.id_comp _).symm
  map_comp {X Y Z} f h := by
    apply Over.OverMorphism.ext
    apply (sharpMappingPullback_isPullback Z g).hom_ext
    · change (sharpPullbackMap (f ≫ h) g).left ≫ sharpMappingPullbackToOriginal Z g =
        ((sharpPullbackMap f g).left ≫ (sharpPullbackMap h g).left) ≫ sharpMappingPullbackToOriginal Z g
      rw [sharpPullbackMap_fst, Category.assoc, sharpPullbackMap_fst, ← Category.assoc, sharpPullbackMap_fst,
        Category.assoc]
      rfl
    · exact (Over.w (sharpPullbackMap (f ≫ h) g)).trans
        (Over.w (sharpPullbackMap f g ≫ sharpPullbackMap h g)).symm

private def markedCanonicalPullNatIso : markedCanonicalPull g ≅ markedCartesianBasePull g :=
  NatIso.ofComponents (markedCanonicalPullbackIso g) (fun f ↦ markedCanonicalPullbackIso_natural g f)

private theorem markedCanonicalBaseChange_isQuillenAdjunction [ModelCategory (MarkedSSetOver S)]
    [ModelCategory (MarkedSSetOver T)] (h : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map g))) :
    IsQuillenAdjunction ((Over.mapPullbackAdj (sharp.map g)).ofNatIsoRight (markedCanonicalPullNatIso g).symm) :=
  ⟨h.map_cofibration, h.map_trivialCofibration⟩

private def canonicalPullbackPasting (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) (X : MarkedSSetOver S) :
    sharpMappingPullback X a ≅ sharpMappingPullback (sharpMappingPullback X g) p :=
  slicePullbackIso (sharpMappingPullbackTo_isPullback X g p h) ≪≫
    (markedCanonicalPullbackIso p (sharpMappingPullback X g)).symm

private theorem canonicalPullbackPasting_fst (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a)
    (X : MarkedSSetOver S) :
    (canonicalPullbackPasting g p a h X).hom.left ≫
      sharpMappingPullbackToOriginal (sharpMappingPullback X g) p =
    sharpMappingPullbackTo X g p h := by
  let e := slicePullbackIso (sharpMappingPullbackTo_isPullback X g p h)
  let f := markedCanonicalPullbackIso p (sharpMappingPullback X g)
  let z := (sharpMappingPullbackTo_isPullback X g p h)
  let w := sharpMappingPullback_isPullback (sharpMappingPullback X g) p
  change (e.hom.left ≫ f.inv.left) ≫ sharpMappingPullbackToOriginal (sharpMappingPullback X g) p = _
  rw [Category.assoc]
  exact (congrArg (e.hom.left ≫ ·) w.isoPullback_inv_fst).trans z.isoPullback_hom_fst

private theorem canonicalPullbackPasting_natural (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    sharpPullbackMap f a ≫ (canonicalPullbackPasting g p a h Y).hom =
      (canonicalPullbackPasting g p a h X).hom ≫ sharpPullbackMap (sharpPullbackMap f g) p := by
  let P := sharpPullbackMap f a
  let Q := sharpPullbackMap (sharpPullbackMap f g) p
  let e := (canonicalPullbackPasting g p a h X).hom
  let d := (canonicalPullbackPasting g p a h Y).hom
  let z := sharpMappingPullbackToOriginal (sharpMappingPullback Y g) p
  let x := sharpMappingPullbackTo X g p h
  let y := sharpMappingPullbackTo Y g p h
  let f' := sharpPullbackMap f g
  apply Over.OverMorphism.ext
  apply (sharpMappingPullback_isPullback (sharpMappingPullback Y g) p).hom_ext
  · change (P.left ≫ d.left) ≫ z = (e.left ≫ Q.left) ≫ z
    have hL : (P.left ≫ d.left) ≫ z = P.left ≫ y :=
      (Category.assoc _ _ _).trans (congrArg (P.left ≫ ·) (canonicalPullbackPasting_fst g p a h Y))
    have hR : (e.left ≫ Q.left) ≫ z = x ≫ f'.left :=
      (Category.assoc _ _ _).trans ((congrArg (e.left ≫ ·) (sharpPullbackMap_fst f' p)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ f'.left) (canonicalPullbackPasting_fst g p a h X))))
    exact hL.trans ((sharpPullbackMap_edge f g p a h).trans hR.symm)
  · exact (Over.w (P ≫ d)).trans (Over.w (e ≫ Q)).symm

private def canonicalPullbackPastingNatIso (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) :
    markedCanonicalPull a ≅ markedCanonicalPull g ⋙ markedCanonicalPull p :=
  NatIso.ofComponents (canonicalPullbackPasting g p a h) (fun f ↦ canonicalPullbackPasting_natural g p a h f)

end
end HigherToposTheory.MarkedSSet
