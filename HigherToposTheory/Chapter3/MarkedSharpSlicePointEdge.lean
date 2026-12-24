module

public import HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
public import HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {S T A : SSet.{u}} (X Y : MarkedSSetOver S)
  (g : T ⟶ S) (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a)

private theorem sharpSlicePointParameterIso_hom_whisker {R R' : SSet.{u}} {P : MarkedSSetOver R} {Q : MarkedSSetOver R'}
    (f : P.left ⟶ Q.left) :
    pointParameter.{u} ◁ f ≫ (sharpSlicePointParameterIso Q).hom.left =
      (sharpSlicePointParameterIso P).hom.left ≫ f :=
  whiskerLeft_snd _ _

private theorem sharpSlicePointParameterIso_inv_whisker {R R' : SSet.{u}} {P : MarkedSSetOver R} {Q : MarkedSSetOver R'}
    (f : P.left ⟶ Q.left) :
    (sharpSlicePointParameterIso P).inv.left ≫ (pointParameter.{u} ◁ f) =
      f ≫ (sharpSlicePointParameterIso Q).inv.left := by
  let i := sharpSlicePointParameterIso Q
  have : IsIso i.hom.left := inferInstance
  apply (cancel_mono i.hom.left).1
  rw [Category.assoc, sharpSlicePointParameterIso_hom_whisker, ← Category.assoc,
    Over.inv_left_hom_left, Category.id_comp, Category.assoc, Over.inv_left_hom_left, Category.comp_id]

/-- The original overlap restriction of sharp vertices corresponds
to canonical pullback of their actual maps, using the exact
pasting isomorphisms at both ends. -/
private theorem sharpSlicePointMap_edge
    (v : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver (sharpMappingPullback X g) (sharpMappingPullback Y g) : SSet.{u})) :
    sharpSlicePointMap (sharpMappingPullback X a) (sharpMappingPullback Y a)
        (v ≫ sharpMapOverBaseRestrictionTo X Y g p h) ≫ (canonicalPullbackPasting g p a h Y).hom =
      (canonicalPullbackPasting g p a h X).hom ≫
        sharpPullbackMap (sharpSlicePointMap (sharpMappingPullback X g) (sharpMappingPullback Y g) v) p := by
  let Xg := sharpMappingPullback X g
  let Yg := sharpMappingPullback Y g
  let Xa := sharpMappingPullback X a
  let Ya := sharpMappingPullback Y a
  let f := sharpSlicePointMap Xg Yg v
  let t := sharpSlicePointMap Xa Ya (v ≫ sharpMapOverBaseRestrictionTo X Y g p h)
  let l := (canonicalPullbackPasting g p a h X).hom
  let r := (canonicalPullbackPasting g p a h Y).hom
  let k := sharpPullbackMap f p
  let y := sharpMappingPullbackToOriginal (sharpMappingPullback Y g) p
  let y' := sharpMappingPullbackTo Y g p h
  let x := sharpMappingPullbackToOriginal (sharpMappingPullback X g) p
  let x' := sharpMappingPullbackTo X g p h
  have ht : t.left ≫ y' = x' ≫ f.left := by
    dsimp only [t, f]
    rw [sharpSlicePointMap_eq, sharpSlicePointMap_eq]
    change (((sharpSlicePointParameterIso Xa).inv.left ≫
      (sharpMapOverEquiv _ Xa Ya (v ≫ sharpMapOverBaseRestrictionTo X Y g p h)).val) ≫ y') =
      x' ≫ (sharpSlicePointParameterIso Xg).inv.left ≫ (sharpMapOverEquiv _ Xg Yg v).val
    rw [Category.assoc, sharpMapOverBaseRestrictionTo, sharpMapOverRestriction_fst, ← Category.assoc,
      (sharpSlicePointParameterIso_inv_whisker (P := Xa) (Q := Xg) x'), Category.assoc]
  have hL : (t.left ≫ r.left) ≫ y = t.left ≫ y' :=
    (Category.assoc _ _ _).trans (congrArg (t.left ≫ ·) (canonicalPullbackPasting_fst g p a h Y))
  have hR : (l.left ≫ k.left) ≫ y = x' ≫ f.left :=
    (Category.assoc _ _ _).trans ((congrArg (l.left ≫ ·) (sharpPullbackMap_fst f p)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.left) (canonicalPullbackPasting_fst g p a h X))))
  apply Over.OverMorphism.ext
  apply (sharpMappingPullback_isPullback (sharpMappingPullback Y g) p).hom_ext
  · exact hL.trans (ht.trans hR.symm)
  · exact (Over.w (t ≫ r)).trans (Over.w (l ≫ k)).symm

end
end HigherToposTheory
