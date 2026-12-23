module

public import HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
public import HigherToposTheory.Chapter3.MarkedLocalizedSliceObjectGluing
public import HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpanExact
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedLocalizedSliceObjectGluing
import all HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpanExact
import all HigherToposTheory.Chapter3.MarkedLocalizedAttachmentProjection
import all HigherToposTheory.Chapter3.MarkedLocalizedAttachmentLeg
import all HigherToposTheory.Chapter3.MarkedOriginalFibrantImage
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedLocalizedSliceOverlap
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedBergnerLocalizedRestriction

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

variable [ModelCategory MarkedSSet.{u}] [ModelCategory SmallSimplicialCategory.{u}]
  [IsLocallyPresentable.{u} MarkedSSet.{u}] [absoluteCartesianEquivalences.{u}.IsStableUnderRetracts]

/-- A fibrant marked slice object on an original simplicial attachment
is weakly equivalent to the original unstraightening of a fibrant
global marked diagram once the original marked Quillen criteria hold
on its two pieces and their overlap. -/
private theorem exists_cartesianEquivalence_originalImage_of_attachment
    (M : MarkedOriginalObjectModelData.{u})
    (hLP : IsLeftProper SmallSimplicialCategory.{u})
    (hSC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hSW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I] (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    {A T B S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S} [Mono i] (s : IsPushout i j l r)
    (hA : M.Criterion A) (hT : M.Criterion T) (hB : M.Criterion B)
    (X : MarkedSSetOver S) :
    letI := M.slice S; letI := M.projective (coherentRealization.obj S)
    IsFibrant X →
      ∃ (H : MarkedRealizedDiagram S) (f : X ⟶ unstraightenedGlobal H), IsFibrant H ∧ IsCartesianEquivalence f := by
  let (Z : SSet.{u}) : ModelCategory (MarkedSSetOver Z) := M.slice Z
  let (C : SmallSimplicialCategory.{u}) : ModelCategory (MarkedSimplicialPresheafDiagram C) := M.projective C
  intro hX
  let : IsFibrant X := hX
  let XL := sharpMappingPullback X l
  let XR := sharpMappingPullback X r
  let XA := sharpMappingPullback X (i ≫ l)
  let : IsFibrant XL := M.pull_fibrant l X hX
  let : IsFibrant XR := M.pull_fibrant r X hX
  let : IsCofibrant XL := M.slice_all_cofibrant T XL
  let : IsCofibrant XR := M.slice_all_cofibrant B XR
  obtain ⟨F, f, hF, hf⟩ := exists_weakEquivalence_rightFibrantImage (M.quillen T) hT XL
  obtain ⟨G, g, hG, hg⟩ := exists_weakEquivalence_rightFibrantImage (M.quillen B) hB XR
  let : IsFibrant F := hF
  let : IsFibrant G := hG
  let : IsFibrant (unstraightenedGlobal F) := (M.quillen T).isFibrant_rightObj F
  let : IsFibrant (unstraightenedGlobal G) := (M.quillen B).isFibrant_rightObj G
  let : IsFibrant (realizedLocalDiagram i F) := (M.restrictQuillen i).isFibrant_rightObj F
  let : IsFibrant (realizedLocalDiagram j G) := (M.restrictQuillen j).isFibrant_rightObj G
  let : IsIso (Q[MarkedSSetOver T].map f) := (weakEquivalence_iff_localization_isIso f).1 hf
  let : IsIso (Q[MarkedSSetOver B].map g) := (weakEquivalence_iff_localization_isIso g).1 hg
  let fT := asIso (Q[MarkedSSetOver T].map f)
  let gB := asIso (Q[MarkedSSetOver B].map g)
  let fA := attachmentInputOverlapIso l i (i ≫ l) rfl (M.pullQuillen i) fT
  let gA := attachmentInputOverlapIso r j (i ≫ l) s.w.symm (M.pullQuillen j) gB
  obtain ⟨e, he⟩ := exists_fibrantLocalizedIso_preimage (M.quillen A) hA (fA.symm ≪≫ gA)
  have hfg : fA ≪≫ fibrantLocalizedIso (M.quillen A) e = gA := by
    have he' : fibrantLocalizedIso (M.quillen A) e = fA.symm ≪≫ gA := Iso.ext he
    rw [he', Iso.self_symm_id_assoc]
  let : coherentRealization.{u}.IsLeftAdjoint := coherentRealizationAdjunction.isLeftAdjoint
  let t := s.map coherentRealization
  have hi : weakSaturation.{u} bergnerGenerators (coherentRealization.map i) := by
    rw [← hSC, ← trivialFibrations_llp, trivialFibrations_eq_generating_rlp hSC]
    exact realization_llp_of_mono i
  obtain ⟨H, eT, eB, hH, hExact⟩ := exists_markedFibrantPushoutDesc_one_cofibration_realizing_iso
    M.projective hLP hSC hSW hMF M.projective_cofibrations M.projective_fibrations
      M.projective_weak M.projective_trivialFibrations I hI t hi F G hF hG e
  let Y := unstraightenedGlobal H
  let : IsFibrant H := hH
  let : IsFibrant Y := (M.quillen S).isFibrant_rightObj H
  let : IsFibrant (sharpMappingPullback Y l) := M.pull_fibrant l Y inferInstance
  let : IsFibrant (sharpMappingPullback Y r) := M.pull_fibrant r Y inferInstance
  let : IsFibrant (sharpMappingPullback Y (i ≫ l)) := M.pull_fibrant (i ≫ l) Y inferInstance
  let : IsFibrant (realizedLocalDiagram l H) := (M.restrictQuillen l).isFibrant_rightObj H
  let : IsFibrant (realizedLocalDiagram r H) := (M.restrictQuillen r).isFibrant_rightObj H
  let : IsFibrant (realizedLocalDiagram (i ≫ l) H) := (M.restrictQuillen (i ≫ l)).isFibrant_rightObj H
  let : IsFibrant (realizedLocalDiagram i (realizedLocalDiagram l H)) :=
    (M.restrictQuillen i).isFibrant_rightObj (realizedLocalDiagram l H)
  let : IsFibrant (realizedLocalDiagram j (realizedLocalDiagram r H)) :=
    (M.restrictQuillen j).isFibrant_rightObj (realizedLocalDiagram r H)
  let hWA := M.projective_weak (coherentRealization.obj A)
  let hWT := M.projective_weak (coherentRealization.obj T)
  let hWB := M.projective_weak (coherentRealization.obj B)
  let eL := attachmentLocalImageIso l (M.quillen T) eT fT
  let eR := attachmentLocalImageIso r (M.quillen B) eB gB
  let a := localizedCanonicalSliceOverlap l i (i ≫ l) rfl (M.pullQuillen i) (X := X) (Y := Y) eL
  let b := localizedCanonicalSliceOverlap r j (i ≫ l) s.w.symm (M.pullQuillen j) (X := X) (Y := Y) eR
  let c := Q[MarkedSSetOver A].mapIso (canonicalUnstraighteningIso (i ≫ l) H)
  let p := Q[MarkedSSetOver A].mapIso (originalLocalEdgeIso i l (i ≫ l) H rfl) ≪≫
    fibrantLocalizedIso (M.quillen A) (markedLocalizedRestrictIso (coherentRealization.map i) hWA hWT eT)
  let q := Q[MarkedSSetOver A].mapIso (originalLocalEdgeIso j r (i ≫ l) H s.w.symm) ≪≫
    fibrantLocalizedIso (M.quillen A) (markedLocalizedRestrictIso (coherentRealization.map j) hWA hWB eB)
  have hp : p ≪≫ fibrantLocalizedIso (M.quillen A) e = q := by
    rw [Iso.trans_assoc]
    exact attachmentLocalizedProjection_overlap s t (M.quillen A) hWA hWT hWB H F G eT eB e hExact
  have ha : a ≪≫ c ≪≫ p = fA :=
    attachmentLocalImageIso_overlap l i (i ≫ l) rfl (M.quillen T) (M.quillen A)
      (M.pullQuillen i) (M.restrictQuillen i) hWT hWA eT fT
  have hb : b ≪≫ c ≪≫ q = gA :=
    attachmentLocalImageIso_overlap r j (i ≫ l) s.w.symm (M.quillen B) (M.quillen A)
      (M.pullQuillen j) (M.restrictQuillen j) hWB hWA eB gB
  have hab : a = b := attachmentOverlapAgreement a b c p q _ fA gA ha hb hp hfg
  obtain ⟨k, hk⟩ := exists_cartesianEquivalence_of_compatibleLocalizedSliceIsos s
    (M.slice_cofibrations A) (M.slice_cofibrations T)
    (M.slice_weak A) (M.slice_weak T) (M.slice_weak B)
    (M.slice_all_cofibrant A) (M.slice_all_cofibrant T) (M.slice_all_cofibrant B)
    (M.pullQuillen i) (M.pullQuillen j) X Y (M.slice_markedAnodyne Y inferInstance) eL eR hab
  exact ⟨H, k, hH, hk⟩

end
end HigherToposTheory
