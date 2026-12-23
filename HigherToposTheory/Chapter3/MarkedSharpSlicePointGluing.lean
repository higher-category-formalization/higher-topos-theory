module

public import HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentVertexGluing
public import HigherToposTheory.Chapter3.SharpPointHomotopyEdge
import all HigherToposTheory.Chapter3.MarkedSharpSlicePointMap
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentVertexGluing
import all HigherToposTheory.Chapter3.SharpPointHomotopyEdge
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSharpSliceRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing

section

open CategoryTheory HomotopicalAlgebra Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {A T S : SSet.{u}} (X Y : MarkedSSetOver S)

private theorem sharpSliceBaseRestriction_paste (g : T ⟶ S) (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) :
    sharpMapOverBaseRestriction X Y g ≫ sharpMapOverBaseRestrictionTo X Y g p h =
      sharpMapOverBaseRestriction X Y a := by
  subst a
  let c := sharpMappingPullbackTo X g p rfl
  let d := sharpMappingPullbackTo Y g p rfl
  let x := sharpMappingPullbackToOriginal X g
  let y := sharpMappingPullbackToOriginal Y g
  have hX : c ≫ x = sharpMappingPullbackToOriginal X (p ≫ g) := pullback.lift_snd _ _ _
  have hY : d ≫ y = sharpMappingPullbackToOriginal Y (p ≫ g) := pullback.lift_snd _ _ _
  let hX' : IsPullback (c ≫ x) (sharpMappingPullback X (p ≫ g)).hom X.hom (sharp.map (p ≫ g)) :=
    hX.symm ▸ sharpMappingPullback_isPullback X (p ≫ g)
  let hY' : IsPullback (d ≫ y) (sharpMappingPullback Y (p ≫ g)).hom Y.hom (sharp.map (p ≫ g)) :=
    hY.symm ▸ sharpMappingPullback_isPullback Y (p ≫ g)
  have ht := sharpMapOverRestriction_paste
    (sharpMappingPullback_isPullback X g) (sharpMappingPullback_isPullback Y g)
    (sharpMappingPullbackTo_isPullback X g p rfl) (sharpMappingPullbackTo_isPullback Y g p rfl) hX' hY'
  have hT : sharpMapOverRestriction hX' hY' = sharpMapOverBaseRestriction X Y (p ≫ g) := by
    unfold sharpMapOverBaseRestriction
    congr
  exact ht.trans hT

private theorem isCartesianEquivalence_sharpSlicePointMap_of_edge {R : SSet.{u}}
    [ModelCategory (MarkedSSetOver R)] (U V : MarkedSSetOver R) [IsFibrant V]
    (hC : cofibrations (MarkedSSetOver R) = cofibrationsOver R)
    (hW : weakEquivalences (MarkedSSetOver R) = cartesianEquivalences R)
    (hAll : ∀ Z : MarkedSSetOver R, IsCofibrant Z)
    {a b : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver U V : SSet.{u})}
    (d : (Δ[1] : SSet.{u}) ⟶ (sharpMapOver U V : SSet.{u}))
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ d = a) (h₁ : stdSimplex.δ (0 : Fin 2) ≫ d = b)
    (ha : IsCartesianEquivalence (sharpSlicePointMap U V a)) :
    IsCartesianEquivalence (sharpSlicePointMap U V b) := by
  let Q := (weakEquivalences (MarkedSSetOver R)).Q
  let f := sharpSlicePointMap U V a
  let g := sharpSlicePointMap U V b
  have h : Q.map f = Q.map g :=
    (sharpSlicePointMap_localized_iff_homotopy U V hC hW hAll a b).2
      ((sharpPointHomotopy_iff_edge a b).2 ⟨d, h₀, h₁⟩)
  have hf : WeakEquivalence f := (weakEquivalence_iff _).2 (hW.symm ▸ ha)
  have hg : WeakEquivalence g := (weakEquivalence_iff_localization_isIso _).2
    (h ▸ (weakEquivalence_iff_localization_isIso _).1 hf)
  change cartesianEquivalences R g
  exact hW ▸ (weakEquivalence_iff g).1 hg

/-- A localized overlap equality between original slice vertices allows
strict gluing to an actual Cartesian equivalence on the original base. -/
private theorem exists_cartesianEquivalence_of_compatibleAttachmentVertices
    {B : SSet.{u}} {i : A ⟶ T} [Mono i] {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
    (s : IsPushout i j l r) (hY : markedAnodyne.rlp Y.hom)
    [ModelCategory (MarkedSSetOver T)] [ModelCategory (MarkedSSetOver A)]
    [IsFibrant (sharpMappingPullback Y l)] [IsFibrant (sharpMappingPullback Y (i ≫ l))]
    (hCT : cofibrations (MarkedSSetOver T) = cofibrationsOver T)
    (hCA : cofibrations (MarkedSSetOver A) = cofibrationsOver A)
    (hWT : weakEquivalences (MarkedSSetOver T) = cartesianEquivalences T)
    (hWA : weakEquivalences (MarkedSSetOver A) = cartesianEquivalences A)
    (hAllT : ∀ Z : MarkedSSetOver T, IsCofibrant Z)
    (hAllA : ∀ Z : MarkedSSetOver A, IsCofibrant Z)
    (a : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver (sharpMappingPullback X l) (sharpMappingPullback Y l) : SSet.{u}))
    (b : (Δ[0] : SSet.{u}) ⟶ (sharpMapOver (sharpMappingPullback X r) (sharpMappingPullback Y r) : SSet.{u}))
    (ha : IsCartesianEquivalence (sharpSlicePointMap (sharpMappingPullback X l) (sharpMappingPullback Y l) a))
    (hb : IsCartesianEquivalence (sharpSlicePointMap (sharpMappingPullback X r) (sharpMappingPullback Y r) b))
    (hc : IsCartesianEquivalence (sharpSlicePointMap (sharpMappingPullback X (i ≫ l))
      (sharpMappingPullback Y (i ≫ l)) (b ≫ sharpMapOverBaseRestrictionTo X Y r j s.w.symm)))
    (hw : (weakEquivalences (MarkedSSetOver A)).Q.map
      (sharpSlicePointMap (sharpMappingPullback X (i ≫ l)) (sharpMappingPullback Y (i ≫ l))
        (a ≫ sharpMapOverBaseRestrictionTo X Y l i rfl)) =
      (weakEquivalences (MarkedSSetOver A)).Q.map
        (sharpSlicePointMap (sharpMappingPullback X (i ≫ l)) (sharpMappingPullback Y (i ≫ l))
          (b ≫ sharpMapOverBaseRestrictionTo X Y r j s.w.symm))) :
    ∃ f : X ⟶ Y, IsCartesianEquivalence f := by
  let a' := a ≫ sharpMapOverBaseRestrictionTo X Y l i rfl
  let b' := b ≫ sharpMapOverBaseRestrictionTo X Y r j s.w.symm
  let E := sharpMappingPullback X (i ≫ l)
  let F := sharpMappingPullback Y (i ≫ l)
  have h : Nonempty (SSet.Homotopy a' b') :=
    (sharpSlicePointMap_localized_iff_homotopy E F hCA hWA hAllA a' b').1 hw
  obtain ⟨e, h₀, h₁⟩ := (sharpPointHomotopy_iff_edge a' b').1 h
  obtain ⟨c, d, hd, hd₀, hd₁, -⟩ := MarkedSSet.exists_sharpSliceAttachmentVertex X Y hY s a b e h₀ h₁
  let f := sharpSlicePointMap X Y c
  refine ⟨f, isCartesianEquivalence_of_attachment_pullbacks f s ?_ ?_ ?_⟩
  · rw [← sharpSlicePointMap_restriction X Y l c]
    exact isCartesianEquivalence_sharpSlicePointMap_of_edge _ _ hCT hWT hAllT d hd₀ hd₁ ha
  · rw [← sharpSlicePointMap_restriction X Y r c, hd]
    exact hb
  · rw [← sharpSlicePointMap_restriction X Y (i ≫ l) c]
    have hsplice : c ≫ sharpMapOverBaseRestriction X Y (i ≫ l) = b' := by
      rw [← sharpSliceBaseRestriction_paste X Y r j (i ≫ l) s.w.symm, ← Category.assoc, hd]
    rw [hsplice]
    exact hc

end
end HigherToposTheory
