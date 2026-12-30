module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Successor
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Retraction

import all HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter6.SemiSimplexCofinality
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CofinalComposition
import all HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import LeanFormalizations.Quasicategories.StrongFinalUndercategories

/-!
# Realization of the successor hypercover

The actual augmentation row supplies the final apex for the Čech cone. Its
diagonal realizes to that same apex. The original semisimplicial retraction
then supplies a final realization of the degree-zero row.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A colimit cone on the actual supplied diagram with a final apex. -/
@[expose] def HasFinalColimit {K X : SSet.{u}} (U : K ⟶ X) : Prop :=
  ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X,
    simplicialJoinInl K Δ[0] ≫ c = U ∧ IsColimitDiagram c ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c))

private theorem isFinal_coneVertex_of_isFinal_apex {K X : SSet.{u}} {U : K ⟶ X}
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hc : simplicialJoinInl K Δ[0] ≫ c = U)
    (h : IsFinal X (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c))) :
    IsFinal (simplicialUndercategory U) ((simplicialUndercategoryVertexEquiv U).symm ⟨c, hc⟩) := by
  let x := (simplicialUndercategoryVertexEquiv U).symm ⟨c, hc⟩
  let e := simplicialUndercategoryIsoShared U
  have hProjection :
      (joinExtensionsProjection U).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) =
        SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, simplicialUndercategoryIsoShared_projection]
    dsimp only [x]
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  have hx := isFinal_joinExtensions_of_isFinal_apex U (e.hom.app (op ⦋0⦌) x) (hProjection.symm ▸ h)
  have h' := hx.map_iso e.symm
  change IsFinal _ (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at h'
  rwa [Iso.hom_inv_id_app_apply] at h'

private theorem isColimitDiagram_of_final_apex {K X : SSet.{u}} [X.Quasicategory]
    {U : K ⟶ X} (hU : HasFinalColimit U)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hc : simplicialJoinInl K Δ[0] ≫ c = U)
    (h : IsFinal X (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c))) :
    IsColimitDiagram c := by
  obtain ⟨a, ha, hCol, hFinal⟩ := hU
  let x := (simplicialUndercategoryVertexEquiv U).symm ⟨a, ha⟩
  let y := (simplicialUndercategoryVertexEquiv U).symm ⟨c, hc⟩
  let : (simplicialUndercategory U).Quasicategory := quasicategory_simplicialUndercategory U
  have hx : IsInfinityColimit U x :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [x, Equiv.apply_symm_apply] using hCol)
  have hxF := isFinal_coneVertex_of_isFinal_apex a ha ((SimplicialMap.isHFinal_iff_isFinal _).1 hFinal)
  have hyF := isFinal_coneVertex_of_isFinal_apex c hc h
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hxF).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hyF).isTerminal_homotopyCategory
  have hy := (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (tx.uniqueUpToIso ty)).1
    ((isInfinityColimit_iff_isHInitial _ _).1 hx)
  have hcy := (isInfinityColimit_iff_isColimitDiagram U y).1 ((isInfinityColimit_iff_isHInitial _ _).2 hy)
  simpa only [y, Equiv.apply_symm_apply] using hcy

private theorem joinRestriction_base {K L X : SSet.{u}} (i : K ⟶ L)
    (c : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialJoinInl K Δ[0] ≫ (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) =
      i ≫ simplicialJoinInl L Δ[0] ≫ c := by
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

private theorem joinRestriction_apex {K L X : SSet.{u}} (i : K ⟶ L)
    (c : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialJoinInr K Δ[0] ≫ (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) =
      simplicialJoinInr L Δ[0] ≫ c := by
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- The original diagonal has a final realization when the augmentation
row does and every column is a Čech nerve of an effective epimorphism. -/
theorem hasFinalColimit_cechDiagonal {X : SSet.{u}} [X.Quasicategory]
    (W : CechNerveIndex.{u} ⟶ X)
    (hW : ∀ m : SimplexCategory, ∃ (a b : X _⦋0⦌) (f : X.Edge a b),
      IsCechNerveOf (cechColumn W m) f ∧ IsEffectiveEpimorphism f)
    (hRow : HasFinalColimit (emptyRowInclusion.{u} ≫ W)) :
    HasFinalColimit (cechDiagonal W) := by
  obtain ⟨b, hb, hbCol, hF⟩ := hRow
  let t := SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ b)
  have ht : IsFinal X t := (SimplicialMap.isHFinal_iff_isFinal _).1 hF
  obtain ⟨c, hc, ha⟩ := exists_cone_at_final_vertex ht W
  have ha' : simplicialJoinInr CechNerveIndex.{u} Δ[0] ≫ c = SSet.const t := ha
  let r := simplicialJoinBifunctor.map (emptyRowInclusion.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  have hr : simplicialJoinInl _ _ ≫ r = emptyRowInclusion.{u} ≫ W := by
    rw [joinRestriction_base]
    exact congrArg (emptyRowInclusion.{u} ≫ ·) hc
  have hA : IsFinal X (SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ r)) := by
    rw [joinRestriction_apex, ha', SSet.yonedaEquiv_const]
    exact ht
  obtain ⟨d, hd, hCol, hApex⟩ := cechDiagonal_realization W hW c hc
    (isColimitDiagram_of_final_apex ⟨b, hb, hbCol, hF⟩ r hr hA)
  refine ⟨d, hd, hCol, ?_⟩
  rw [hApex, ha', SSet.yonedaEquiv_const]
  exact hF


/-- Passing along an actual cofinal map changes the shape of the cone but
preserves the property of having a final colimit. -/
theorem hasFinalColimit_precomp_iff {K L X : SSet.{u}} [X.Quasicategory]
    {i : K ⟶ L} (hi : IsCofinal i) (U : L ⟶ X) :
    HasFinalColimit (i ≫ U) ↔ HasFinalColimit U := by
  constructor
  · intro h
    obtain ⟨b, hb, hbCol, hbFinal⟩ := h
    let t := SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ b)
    have ht : IsFinal X t := (SimplicialMap.isHFinal_iff_isFinal _).1 hbFinal
    obtain ⟨c, hc, ha⟩ := exists_cone_at_final_vertex ht U
    have ha' : simplicialJoinInr L Δ[0] ≫ c = SSet.const t := ha
    refine ⟨c, hc, (isColimitDiagram_restrict_iff hi c).2 ?_, ?_⟩
    · apply isColimitDiagram_of_final_apex ⟨b, hb, hbCol, hbFinal⟩
      · rw [joinRestriction_base]
        exact congrArg (i ≫ ·) hc
      · rwa [joinRestriction_apex, ha', SSet.yonedaEquiv_const]
    · rwa [ha', SSet.yonedaEquiv_const]
  · rintro ⟨c, hc, hCol, hFinal⟩
    refine ⟨simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c,
      ?_, (isColimitDiagram_restrict_iff hi c).1 hCol, ?_⟩
    · rw [joinRestriction_base, hc]
    · rwa [joinRestriction_apex]

private theorem isCofinal_semiSimplexInclusion : IsCofinal (semiSimplexInclusion.{u}) := by
  let A := SemiSimplexCategory
  let B := SimplexCategory
  let F := SemiSimplexCategory.toSimplexCategory
  let e₁ : (AsSmall.{u} A)ᵒᵖ ⥤ AsSmall.{u} Aᵒᵖ := AsSmall.down.op ⋙ AsSmall.up
  let e₂ : AsSmall.{u} Bᵒᵖ ⥤ (AsSmall.{u} B)ᵒᵖ := AsSmall.down ⋙ AsSmall.up.op
  let F' : AsSmall.{u} Aᵒᵖ ⥤ AsSmall.{u} Bᵒᵖ := AsSmall.down ⋙ F.op ⋙ AsSmall.up
  have h₁ : IsIso (nerveMap e₁) := by
    exact ⟨nerveMap (AsSmall.down ⋙ AsSmall.up.op), rfl, rfl⟩
  have h₂ : IsIso (nerveMap e₂) := by
    exact ⟨nerveMap (AsSmall.down.op ⋙ AsSmall.up), rfl, rfl⟩
  have hEq : semiSimplexInclusion.{u} = nerveMap e₁ ≫ nerveMap F' ≫ nerveMap e₂ := rfl
  rw [hEq]
  exact (isCofinal_of_isIso _).comp (isCofinal_nerveMap_asSmall_op_toSimplexCategory.comp (isCofinal_of_isIso _))

private noncomputable def coneVertex {K X : SSet.{u}} {U : K ⟶ X}
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hc : simplicialJoinInl K Δ[0] ≫ c = U) :
    (simplicialUndercategory U) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv U).symm ⟨c, hc⟩

private theorem coneVertex_projection {K X : SSet.{u}} {U : K ⟶ X}
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) (hc : simplicialJoinInl K Δ[0] ≫ c = U) :
    (simplicialUndercategoryProjection U).app (op ⦋0⦌) (coneVertex c hc) =
      SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c) := by
  rw [coneVertex, simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
    simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]

private theorem isHFinal_of_isColimitDiagram {K X : SSet.{u}} [X.Quasicategory]
    {U : K ⟶ X} (hU : HasFinalColimit U)
    (c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (hc : simplicialJoinInl K Δ[0] ≫ c = U) (hCol : IsColimitDiagram c) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ c)) := by
  obtain ⟨b, hb, hbCol, hbFinal⟩ := hU
  let : (simplicialUndercategory U).Quasicategory := quasicategory_simplicialUndercategory U
  have hI (d : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
      (hd : simplicialJoinInl K Δ[0] ≫ d = U) (hLim : IsColimitDiagram d) :
      SimplicialMap.IsHInitial (coneVertex d hd) :=
    (isInfinityColimit_iff_isHInitial _ _).1 ((isInfinityColimit_iff_isColimitDiagram _ _).2
      (by simpa only [coneVertex, Equiv.apply_symm_apply] using hLim))
  obtain ⟨tb⟩ := (hI b hb hbCol).isInitial_homotopyCategory
  obtain ⟨tc⟩ := (hI c hc hCol).isInitial_homotopyCategory
  have hIso := (mapHomotopyCategory (simplicialUndercategoryProjection U)).mapIso (tb.uniqueUpToIso tc)
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, coneVertex_projection, coneVertex_projection] at hIso
  exact (SimplicialMap.isHFinal_iff_of_homotopyCategoryIso hIso).1 hbFinal

/-- The original semisimplicial retraction carries the final diagonal
realization back to the actual zero row. -/
theorem hasFinalColimit_cechZeroRow_of_diagonal {X : SSet.{u}} [X.Quasicategory]
    (s : functorSimplicialSet SemiSimplexIndex.{u} X ⟶ (colimitDiagrams SemiSimplexIndex.{u} X : SSet.{u}))
    (hs : s ≫ colimitDiagramRestriction SemiSimplexIndex.{u} X = 𝟙 _)
    (W : CechNerveIndex.{u} ⟶ X) (n : ℕ) (hU : IsCoskeletal n (cechZeroRow W))
    (hLow : ∀ m : ℕ, m < n → IsIso (HomotopyCategory.homMk
      ((nerve.edgeMk ((AsSmall.up.map (zeroRowAugmentation ⦋m⦌)).op)).map W)))
    (hD : HasFinalColimit (cechDiagonal W)) :
    HasFinalColimit (cechZeroRow W) := by
  let K := SemiSimplexIndex.{u}
  let a := functorSimplicialSetVertexEquiv K X
  let U := a.symm (semiSimplexInclusion ≫ cechZeroRow W)
  let D := a.symm (semiSimplexInclusion ≫ cechDiagonal W)
  have hD' := (hasFinalColimit_precomp_iff isCofinal_semiSimplexInclusion _).2 hD
  have hUeq : (diagramHo SemiSimplexOpposite.{u} W).obj semiZeroRow.{u} = HomotopyCategory.mk U := by
    rw [semiZeroRow_obj]
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hDeq : (diagramHo SemiSimplexOpposite.{u} W).obj semiDiagonal.{u} = HomotopyCategory.mk D := by
    rw [semiDiagonal_obj]
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  obtain ⟨r, hr⟩ := exists_rowToDiagonal_retraction_of_augmentation W n hU hLow
  have hR : Retract (HomotopyCategory.mk U) (HomotopyCategory.mk D) :=
    hUeq ▸ hDeq ▸ (⟨rowToDiagonal W, r, hr⟩ : Retract _ _)
  obtain ⟨hBase, hCol, hApex⟩ := colimitFunctorFromSection_vertex hs D
  have hChosen : SimplicialMap.IsHFinal ((colimitFunctorFromSection s).app (op ⦋0⦌) D) := by
    rw [hApex]
    exact isHFinal_of_isColimitDiagram hD' _ (hBase.trans (Equiv.apply_symm_apply a _)) hCol
  obtain ⟨c, hc, hCol, hFinal⟩ := exists_finalColimit_of_diagramRetract s hs hR hChosen
  exact (hasFinalColimit_precomp_iff isCofinal_semiSimplexInclusion _).1
    ⟨c, hc.trans (Equiv.apply_symm_apply a _), hCol, hFinal⟩

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
