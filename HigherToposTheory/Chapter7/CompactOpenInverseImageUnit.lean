module

public import HigherToposTheory.Chapter7.CompactOpenImageCollage
public import HigherToposTheory.Chapter7.CompactOpenSheafificationUnit

import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.InverseImageSheaves
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.PresheafRecognition

/-!
# The compact-open part of the inverse-image construction

On a chart with chosen generic points of the fibers, the presheaf inverse
image satisfies descent on compact opens. Its comparison with the target's
compact-or-open extension uses the mixed restrictions of the preimage collage.
The sheafification unit preserves these compact-open values.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet TopCat TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

open MonotoneCollage CompactOrOpen FullInclusionKanExtension FunctorFilteredColimits

noncomputable section

variable {X Y : TopCat.{u + 1}} (p : X ⟶ Y)

private def compactOpenImageCollageSourceIso : nerve (Opens Y)ᵒᵖ ≅
    (fullSubcategory (nerve (compactOpenImageCollage p)ᵒᵖ)
      (posetObjProp (IsCompactImageCollageOpen p)) : SSet.{u + 1}) :=
  nerveOpOrderIso
    { toFun V := ⟨compactOpenImageCollageOpen p V, V, rfl⟩
      invFun x := x.2.choose
      left_inv V := by
        have h := (⟨compactOpenImageCollageOpen p V, V, rfl⟩ :
          posetSub (IsCompactImageCollageOpen p)).2.choose_spec
        exact MonotoneCollage.source.inj (congrArg Subtype.val h)
      right_inv x := Subtype.ext x.2.choose_spec
      map_rel_iff' := Iff.rfl } ≪≫ posetFullIso (IsCompactImageCollageOpen p)

private theorem compactOpenImageCollageSourceIso_hom_ι :
    (compactOpenImageCollageSourceIso p).hom ≫
      (fullSubcategory (nerve (compactOpenImageCollage p)ᵒᵖ)
        (posetObjProp (IsCompactImageCollageOpen p))).ι =
      nerveMap ((⟨compactOpenImageCollageOpen p, fun _ _ h ↦ h⟩ :
        Opens Y →o compactOpenImageCollage p).monotone.functor.op) := by
  rw [compactOpenImageCollageSourceIso, Iso.trans_hom, Category.assoc, posetFullIso_hom_ι]
  rfl

private abbrev compactOpenVertices :=
  (⟨compactOpenImageCollageCompact p, fun _ _ h ↦ h⟩ : CompactOpen X →o compactOpenImageCollage p)

variable [Small.{u} X] [Small.{u} Y]

private theorem preimageCollageExtension_exists :
    ∃ L : (ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u} ⟶
        (ihom (nerve (MonotoneCollage (preimageOpens p.hom))ᵒᵖ)).obj spaces.{u},
      IsQuasicategoryLeftAdjoint L
        ((pre (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op)).app spaces.{u}) ∧
      L ≫ (pre (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op)).app spaces.{u} =
        𝟙 _ ∧
      ∀ v x, IsColimitDiagram (posetCocone (IsSource (preimageOpens p.hom)) x ≫
        (functionSpaceVertexEquiv _ spaces.{u}).symm (L.app (op ⦋0⦌) v)) := by
  let : Small.{u} (Opens X) := small_opens_of_small X
  let : Small.{u} (Opens Y) := small_opens_of_small Y
  exact exists_leftAdjoint_sourceOrderHom (preimageOpens p.hom) exists_colimitDiagram_spaces

/-- The pointwise preimage collage extension with strict target-open restriction. -/
def preimageCollageExtension := (preimageCollageExtension_exists p).choose

/-- The presheaf left adjoint of restriction along preimages. -/
abbrev presheafInverseImage :=
  preimageCollageExtension p ≫
    (pre (nerveMap (targetHom (preimageOpens p.hom)).monotone.functor.op)).app spaces.{u}

/-- The pointwise collage extension is left adjoint to restriction to the
target opens. -/
theorem preimageCollageExtension_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (preimageCollageExtension p)
      ((pre (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op)).app spaces.{u}) :=
  (preimageCollageExtension_exists p).choose_spec.1

/-- Restriction of the pointwise extension to the target opens is strict. -/
theorem preimageCollageExtension_comp_source :
    preimageCollageExtension p ≫
      (pre (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op)).app spaces.{u} =
        𝟙 _ := (preimageCollageExtension_exists p).choose_spec.2.1

/-- Evaluation of the extension comes with its actual colimit restriction cone. -/
theorem isColimitDiagram_preimageCollageExtension
    (v : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}) _⦋0⦌)
    (x : MonotoneCollage (preimageOpens p.hom)) :
    IsColimitDiagram (posetCocone (IsSource (preimageOpens p.hom)) x ≫
      (functionSpaceVertexEquiv _ spaces.{u}).symm ((preimageCollageExtension p).app (op ⦋0⦌) v)) :=
  (preimageCollageExtension_exists p).choose_spec.2.2 v x

private theorem presheafInverseImage_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (presheafInverseImage p)
      ((pre (nerveMap (preimageOpens p.hom).monotone.functor.op)).app spaces.{u}) := by
  let f := preimageOpens p.hom
  have hle (x : MonotoneCollage f) : targetHom f (collapseOrderHom f x) ≤ x := by
    cases x with
    | source V => exact target_le_source.2 (le_refl (f V))
    | target U => exact target_le_target.2 (le_refl U)
  have h := isQuasicategoryLeftAdjoint_pre_nerveMap_op_of_le (D := spaces.{u})
    (targetHom f) (collapseOrderHom f) hle (fun _ ↦ rfl)
  have h' := isQuasicategoryLeftAdjoint_comp _ _ _ _ (preimageCollageExtension_isLeftAdjoint p) h
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map] at h'
  exact h'

/-- A fixed sheafification left adjoint on the source, from the construction
used for inverse images. -/
abbrev compactOpenSourceSheafification :=
  (exists_leftAdjoint_sheavesOfSpace_ι X).choose

/-- This exhibits the presheaf construction followed by source sheafification
as a left adjoint to the actual direct image. -/
theorem presheafInverseImage_sheafification_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint
      ((sheavesOfSpace Y spaces.{u}).ι ≫ presheafInverseImage p ≫
        compactOpenSourceSheafification (X := X))
      (sheafDirectImage p.hom spaces.{u}) := by
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (presheafInverseImage_isLeftAdjoint p)
    (exists_leftAdjoint_sheavesOfSpace_ι X).choose_spec.1
  rw [← sheafDirectImage_ι] at h
  exact h.restrict

/-- The intermediate presheaf underlying the inverse-image construction. -/
abbrev preimagePresheaf (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    nerve (Opens X)ᵒᵖ ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ spaces.{u}).symm
    ((presheafInverseImage p).app (op ⦋0⦌) B.val)

set_option backward.isDefEq.respectTransparency false in
/-- The literal compact-open restriction of the presheaf inverse image agrees
with evaluation of the target K-sheaf on the compact images. -/
theorem areHomotopic_compactOpen_preimagePresheaf [T2Space Y] [LocallyCompactSpace Y]
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    AreHomotopic (compactOpensInclusion X ≫ preimagePresheaf p B)
      (compactOpenImagePresheaf p (kSheafDiagram
        ((sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces).app (op ⦋0⦌) B))) := by
  let E := preimageCollageExtension p
  let G := (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) B.val)
  obtain ⟨H, hH, hHU, hHK⟩ := exists_diagram_of_sheaf hasLeftExactFilteredColimits_spaces B
  have hG : IsPointwiseLeftKan (posetObjProp (IsSource (preimageOpens p.hom))) G :=
    (isPointwiseLeftKan_posetObjProp_iff _ _).2 fun U _ ↦
      isColimitDiagram_preimageCollageExtension p B.val U
  have hSrc : nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op ≫ G =
      sheafDiagram B := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    change ((E ≫ (pre (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op)).app
      spaces.{u}).app (op ⦋0⦌) B.val) = _
    have hS : E ≫ (pre (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op)).app
        spaces.{u} = 𝟙 _ := preimageCollageExtension_comp_source p
    rw [hS]
    exact (Equiv.apply_symm_apply _ _).symm
  have h := areHomotopic_compactOpenImageCollage_of_restrict_eq p hG hH (by
    dsimp only
    apply (cancel_epi (compactOpenImageCollageSourceIso p).hom).1
    simp only [← Category.assoc, compactOpenImageCollageSourceIso_hom_ι]
    change (nerveMap (sourceOrderHom (preimageOpens p.hom)).monotone.functor.op ≫ G) =
      iU Y ≫ H
    exact hSrc.trans hHU)
  have hK := h.comp_left (nerveMap (compactOpenVertices p).monotone.functor.op)
  have hF : preimagePresheaf p B =
      nerveMap (targetHom (preimageOpens p.hom)).monotone.functor.op ≫ G := by
    let j := nerveMap (targetHom (preimageOpens p.hom)).monotone.functor.op
    change (functionSpaceVertexEquiv _ _).symm
      (((pre j).app spaces.{u}).app (op ⦋0⦌) (E.app (op ⦋0⦌) B.val)) = _
    apply (functionSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply, ← functionSpaceVertexEquiv_pre]
    exact congrArg (((pre j).app spaces.{u}).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm

  rw [hF, compactOpenImagePresheaf, hHK, nerveOpIso_hom_comp_iK_assoc]
  have hleft : nerveMap (compactOpenVertices p).monotone.functor.op ≫
      nerveMap (compactOpenImageCollageInclusion p).monotone.functor.op =
      compactOpensInclusion X ≫ nerveMap (targetHom (preimageOpens p.hom)).monotone.functor.op := by
    rfl
  have hright : nerveMap (compactOpenVertices p).monotone.functor.op ≫
      nerveMap (compactOpenImageCollageMap p).monotone.functor.op =
      nerveMap (imageCompactOpens p).monotone.functor.op ≫
        nerveMap (fromCompact (X := Y)).monotone.functor.op := by
    rfl
  simpa only [← Category.assoc, hleft, hright] using hK

/-- The intermediate presheaf inverse image satisfies descent on compact opens
when each fiber has a chosen generic point. -/
theorem isCompactOpenSheaf_presheafImage [QuasiSeparatedSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsCompactOpenSheaf (compactOpensInclusion X ≫ preimagePresheaf p B) := by
  let G := (sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces).app (op ⦋0⦌) B
  exact (isCompactOpenSheaf_iff_of_areHomotopic (areHomotopic_compactOpen_preimagePresheaf p B)).2
    (isCompactOpenSheaf_comp_imageCompactOpens p η hg hη (isKSheaf_kSheafDiagram G))

/-- The ordinary adjunction underlying the actual source sheafification. -/
def preimageSheafificationAdjunction :
    mapHomotopyCategory (compactOpenSourceSheafification (X := X)) ⊣
      mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι :=
  (exists_leftAdjoint_sheavesOfSpace_ι X).choose_spec.1.nonempty_adjunction.some

/-- On a chart with chosen generic points of the fibers, the sheafification
unit of the presheaf inverse image is invertible on the compact-open basis. -/
theorem isIso_preimageSheafification_unit [QuasiSeparatedSpace X] [PrespectralSpace X]
    [T2Space Y] [LocallyCompactSpace Y] (η : Y → X)
    (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsIso ((mapHomotopyCategory ((pre (compactOpensInclusion X)).app spaces.{u})).map
      ((preimageSheafificationAdjunction (X := X)).unit.app
        (HomotopyCategory.mk ((presheafInverseImage p).app (op ⦋0⦌) B.val)))) := by
  have h := isIso_compactOpenRestriction_sheafification_unit X
    (preimageSheafificationAdjunction (X := X)) (preimagePresheaf p B)
    (isCompactOpenSheaf_presheafImage p η hg hη B)
  have hB : functionSpaceVertexEquiv _ _ (preimagePresheaf p B) =
      (presheafInverseImage p).app (op ⦋0⦌) B.val := Equiv.apply_symm_apply _ _
  rwa [hB] at h

/-- On the compact-open basis, the actual chosen sheaf inverse image is
equivalent to the compact-image evaluations of the target K-sheaf. -/
theorem areHomotopic_compactOpen_sheafPullback_image
    [QuasiSeparatedSpace X] [PrespectralSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (η : Y → X) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y)
    (B : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    AreHomotopic
      (compactOpensInclusion X ≫ sheafDiagram ((sheafPullback p.hom).app (op ⦋0⦌) B))
      (compactOpenImagePresheaf p (kSheafDiagram
        ((sheavesToKSheaves Y spaces.{u} hasLeftExactFilteredColimits_spaces).app (op ⦋0⦌) B))) := by
  let a := compactOpenSourceSheafification (X := X)
  let F := (presheafInverseImage p).app (op ⦋0⦌) B.val
  let S := a.app (op ⦋0⦌) F
  let r := (pre (compactOpensInclusion X)).app spaces.{u}
  let adj := preimageSheafificationAdjunction (X := X)
  let U := (mapHomotopyCategory r).map (adj.unit.app (HomotopyCategory.mk F))
  have hU : IsIso U := isIso_preimageSheafification_unit p η hg hη B
  have hS : AreHomotopic (compactOpensInclusion X ≫ preimagePresheaf p B)
      (compactOpensInclusion X ≫ sheafDiagram S) := by
    rw [areHomotopic_iff_nonempty_iso, ← functionSpaceVertexEquiv_pre,
      ← functionSpaceVertexEquiv_pre]
    have hF : functionSpaceVertexEquiv _ _ (preimagePresheaf p B) = F :=
      Equiv.apply_symm_apply _ _
    have hSv : functionSpaceVertexEquiv _ _ (sheafDiagram S) = S.val :=
      Equiv.apply_symm_apply _ _
    rw [hF, hSv]
    exact ⟨@asIso _ _ _ _ U hU⟩
  let L := (sheavesOfSpace Y spaces.{u}).ι ≫ presheafInverseImage p ≫ a
  have hL : AreHomotopic (sheafPullback p.hom) L :=
    (sheafPullback_isLeftAdjoint p.hom).areHomotopic_of_commonRightAdjoint
      (presheafInverseImage_sheafification_isLeftAdjoint p)
  have hPull : AreHomotopic (sheafDiagram ((sheafPullback p.hom).app (op ⦋0⦌) B))
      (sheafDiagram S) := by
    obtain ⟨e⟩ := hL.nonempty_iso_app B
    rw [areHomotopic_iff_nonempty_iso]
    have h₀ : functionSpaceVertexEquiv _ _
        (sheafDiagram ((sheafPullback p.hom).app (op ⦋0⦌) B)) =
          ((sheafPullback p.hom).app (op ⦋0⦌) B).val := Equiv.apply_symm_apply _ _
    rw [h₀, show functionSpaceVertexEquiv _ _ (sheafDiagram S) = S.val from Equiv.apply_symm_apply _ _]
    exact ⟨(mapHomotopyCategory (sheavesOfSpace X spaces.{u}).ι).mapIso e⟩
  exact (hPull.comp_left (compactOpensInclusion X)).trans
    (hS.symm.trans (areHomotopic_compactOpen_preimagePresheaf p B))

end

end HigherToposTheory.SpectralQuotientSheafDescent
