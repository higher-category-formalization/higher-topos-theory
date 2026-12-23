module

public import HigherToposTheory.Chapter3.MarkedSharpSliceParameterHomotopy
public import HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSharpSliceParameterHomotopy
import all HigherToposTheory.Chapter3.MarkedSharpCylinderProjection
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter

section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {S T : SSet.{u}} (X Y : MarkedSSetOver S)

private abbrev pointParameter := MarkedSSet.sharp.obj (Δ[0] : SSet.{u})

private def sharpSlicePointParameterIso :
    (markedSharpSliceParameter X).obj (Δ[0] : SSet.{u}) ≅ X := by
  let i := (snd (pointParameter.{u}) X.left)
  let fan := BinaryFan.mk (fst (pointParameter.{u}) X.left) i
  let : IsIso i := (BinaryFan.isLimit_iff_isIso_snd isTerminalSharpPoint fan).1
    ⟨tensorProductIsBinaryProduct _ _⟩
  exact Over.isoMk (asIso i) rfl

/-- Vertices of the original sharp mapping space are precisely maps in
the original marked slice. -/
private def sharpSlicePointMap :
    ((Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u})) ≃ (X ⟶ Y) :=
  (sharpSliceParameterEquiv X Y (Δ[0] : SSet.{u})).trans
    ((sharpSlicePointParameterIso X).homCongr (Iso.refl Y))

private theorem sharpSlicePointMap_eq (a : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpSlicePointMap X Y a = (sharpSlicePointParameterIso X).inv ≫ sharpSliceParameterEquiv X Y _ a := by
  let e := (sharpSlicePointParameterIso X).inv
  let m := sharpSliceParameterEquiv X Y (Δ[0] : SSet.{u}) a
  change e ≫ m ≫ 𝟙 Y = e ≫ m
  rw [Category.comp_id]

private theorem sharpSlicePointMap_localized_iff_homotopy
    [ModelCategory (MarkedSSetOver S)] [IsFibrant Y]
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hAll : ∀ Z : MarkedSSetOver S, IsCofibrant Z)
    (a b : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u})) :
    (weakEquivalences (MarkedSSetOver S)).Q.map (sharpSlicePointMap X Y a) =
      (weakEquivalences (MarkedSSetOver S)).Q.map (sharpSlicePointMap X Y b) ↔
      Nonempty (SSet.Homotopy a b) := by
  let Q := (weakEquivalences (MarkedSSetOver S)).Q
  let i := (sharpSlicePointParameterIso X).inv
  rw [sharpSlicePointMap_eq, sharpSlicePointMap_eq, Q.map_comp, Q.map_comp, cancel_epi (Q.map i)]
  exact (sharpSliceParameterHomotopy_iff_localized X Y hC hW hAll _ a b).symm

private theorem sharpSlicePointParameterIso_inv_nat (g : T ⟶ S) :
    MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) ◁ sharpMappingPullbackToOriginal X g ≫
      (sharpSlicePointParameterIso X).hom.left =
    (sharpSlicePointParameterIso (sharpMappingPullback X g)).hom.left ≫ sharpMappingPullbackToOriginal X g :=
  whiskerLeft_snd _ _

/-- Literal restriction of a sharp vertex corresponds to the
pullback of its map in the original marked slice. -/
private theorem sharpSlicePointMap_restriction (g : T ⟶ S)
    (a : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver X Y : SSet.{u})) :
    sharpSlicePointMap (sharpMappingPullback X g) (sharpMappingPullback Y g)
        (a ≫ sharpMapOverBaseRestriction X Y g) =
      sharpPullbackMap (sharpSlicePointMap X Y a) g := by
  let P := sharpMappingPullback X g
  let Q := sharpMappingPullback Y g
  let xp := sharpMappingPullbackToOriginal X g
  let yp := sharpMappingPullbackToOriginal Y g
  let i := sharpSlicePointParameterIso X
  let j := sharpSlicePointParameterIso P
  let z := sharpSlicePointMap X Y a
  let w := sharpSlicePointMap P Q (a ≫ sharpMapOverBaseRestriction X Y g)
  have h : j.inv.left ≫ (pointParameter.{u} ◁ xp) = xp ≫ i.inv.left := by
    have hi : IsIso i.hom.left := inferInstance
    apply (cancel_mono i.hom.left).1
    rw [Category.assoc, sharpSlicePointParameterIso_inv_nat, ← Category.assoc,
      Over.inv_left_hom_left, Category.id_comp, Category.assoc, Over.inv_left_hom_left, Category.comp_id]
  apply Over.OverMorphism.ext
  apply (sharpMappingPullback_isPullback Y g).hom_ext
  · change w.left ≫ yp = (sharpPullbackMap z g).left ≫ yp
    rw [sharpPullbackMap_fst]
    dsimp only [w, z]
    rw [sharpSlicePointMap_eq, sharpSlicePointMap_eq]
    change (j.inv.left ≫ (sharpMapOverEquiv _ P Q (a ≫ sharpMapOverBaseRestriction X Y g)).val) ≫ yp =
      xp ≫ i.inv.left ≫ (sharpMapOverEquiv _ X Y a).val
    rw [Category.assoc, sharpMapOverBaseRestriction, sharpMapOverRestriction_fst, ← Category.assoc, h, Category.assoc]
  · exact (Over.w w).trans (Over.w (sharpPullbackMap z g)).symm

end
end HigherToposTheory
