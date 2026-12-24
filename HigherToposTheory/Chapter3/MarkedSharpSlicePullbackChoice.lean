module

public import HigherToposTheory.Chapter3.MarkedSharpSliceRestrictionPasting
public import HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality

public section

open CategoryTheory Limits MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- Postcomposition by an isomorphism gives an isomorphism of the
actual sharp mapping spaces. -/
def sharpMapOverPostcompIso {S : SSet.{u}} (X : MarkedSSetOver S)
    {Y Y' : MarkedSSetOver S} (e : Y ≅ Y') :
    (sharpMapOver X Y : SSet.{u}) ≅ (sharpMapOver X Y' : SSet.{u}) where
  hom := sharpMapOverPostcomp X e.hom
  inv := sharpMapOverPostcomp X e.inv
  hom_inv_id := by
    let K := (sharpMapOver X Y : SSet.{u})
    let f : K ⟶ K := 𝟙 _
    let E := sharpMapOverEquiv K X Y
    have h : e.hom.left ≫ e.inv.left = 𝟙 _ :=
      congrArg (fun k : Y ⟶ Y ↦ k.left) e.hom_inv_id
    apply E.injective
    apply Subtype.ext
    change (E (_ ≫ _)).val = (E f).val
    rw [show sharpMapOverPostcomp X e.hom = f ≫ sharpMapOverPostcomp X e.hom from
      (Category.id_comp _).symm, sharpMapOverEquiv_postcomp, sharpMapOverEquiv_postcomp,
      Category.assoc, h, Category.comp_id]
  inv_hom_id := by
    let K := (sharpMapOver X Y' : SSet.{u})
    let f : K ⟶ K := 𝟙 _
    let E := sharpMapOverEquiv K X Y'
    have h : e.inv.left ≫ e.hom.left = 𝟙 _ :=
      congrArg (fun k : Y' ⟶ Y' ↦ k.left) e.inv_hom_id
    apply E.injective
    apply Subtype.ext
    change (E (_ ≫ _)).val = (E f).val
    rw [show sharpMapOverPostcomp X e.inv = f ≫ sharpMapOverPostcomp X e.inv from
      (Category.id_comp _).symm, sharpMapOverEquiv_postcomp, sharpMapOverEquiv_postcomp,
      Category.assoc, h, Category.comp_id]

variable {S T : SSet.{u}} {g : T ⟶ S} (X Y : MarkedSSetOver S)
  {A B : MarkedSSetOver T} {a : A.left ⟶ X.left} {b : B.left ⟶ Y.left}

private def chosenPullbackComparison
    (ha : IsPullback a A.hom X.hom (sharp.map g)) : A ≅ sharpMappingPullback X g :=
  slicePullbackIso ha ≪≫ (slicePullbackIso (sharpMappingPullback_isPullback X g)).symm

private theorem chosenPullbackComparison_proj
    (ha : IsPullback a A.hom X.hom (sharp.map g)) :
    (chosenPullbackComparison X ha).hom.left ≫ sharpMappingPullbackToOriginal X g = a := by
  change ((slicePullbackIso ha).hom.left ≫
    (slicePullbackIso (sharpMappingPullback_isPullback X g)).inv.left) ≫
      sharpMappingPullbackToOriginal X g = a
  rw [Category.assoc]
  have h := (sharpMappingPullback_isPullback X g).isoPullback_inv_fst
  change (slicePullbackIso (sharpMappingPullback_isPullback X g)).inv.left ≫
    sharpMappingPullbackToOriginal X g = _ at h
  rw [h]
  exact ha.isoPullback_hom_fst

/-- The comparison isomorphism between sharp families on canonical
strict pullbacks and on other chosen actual pullbacks. -/
def sharpMapOverChosenPullbackIso
    (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g)) :
    (sharpMapOver (sharpMappingPullback X g) (sharpMappingPullback Y g) : SSet.{u}) ≅
      (sharpMapOver A B : SSet.{u}) :=
  sharpMapOverPrecompIso (chosenPullbackComparison X ha) (sharpMappingPullback Y g) ≪≫
    sharpMapOverPostcompIso A (chosenPullbackComparison Y hb).symm

/-- The direct restriction through any chosen source and target
pullbacks is the original canonical restriction followed by this
exact isomorphism. -/
theorem sharpMapOverRestriction_eq_chosenPullbackIso
    (ha : IsPullback a A.hom X.hom (sharp.map g))
    (hb : IsPullback b B.hom Y.hom (sharp.map g)) :
    sharpMapOverRestriction ha hb =
      sharpMapOverBaseRestriction X Y g ≫ (sharpMapOverChosenPullbackIso X Y ha hb).hom := by
  let K := (sharpMapOver X Y : SSet.{u})
  let f : K ⟶ K := 𝟙 _
  let e := sharpMapOverEquiv K A B
  let x := chosenPullbackComparison X ha
  let y := chosenPullbackComparison Y hb
  have hy : y.inv.left ≫ b = sharpMappingPullbackToOriginal Y g := by
    have h := chosenPullbackComparison_proj Y hb
    change y.hom.left ≫ sharpMappingPullbackToOriginal Y g = b at h
    have hy' : y.inv.left ≫ y.hom.left = 𝟙 _ :=
      congrArg (fun k : sharpMappingPullback Y g ⟶ sharpMappingPullback Y g ↦ k.left) y.inv_hom_id
    rw [← h, ← Category.assoc, hy', Category.id_comp]
  have hx : x.hom.left ≫ sharpMappingPullbackToOriginal X g = a := chosenPullbackComparison_proj X ha
  let F := (sharpMapOverEquiv K X Y f).val
  apply e.injective
  apply Subtype.ext
  apply hb.hom_ext
  · change (e (sharpMapOverRestriction ha hb)).val ≫ b =
      (e (sharpMapOverBaseRestriction X Y g ≫
        (sharpMapOverChosenPullbackIso X Y ha hb).hom)).val ≫ b
    have h₁ : (e (f ≫ sharpMapOverRestriction ha hb)).val ≫ b = sharp.obj K ◁ a ≫ F :=
      sharpMapOverRestriction_fst ha hb f
    rw [Category.id_comp] at h₁
    rw [h₁]
    change _ = (e (sharpMapOverBaseRestriction X Y g ≫
      sharpMapOverPrecomp x.hom (sharpMappingPullback Y g) ≫ sharpMapOverPostcomp A y.inv)).val ≫ b
    rw [← Category.assoc, sharpMapOverEquiv_postcomp, Category.assoc, hy, sharpMapOverEquiv_precomp,
      Category.assoc]
    have h₂ := sharpMapOverRestriction_fst (sharpMappingPullback_isPullback X g)
      (sharpMappingPullback_isPullback Y g) f
    change (sharpMapOverEquiv K (sharpMappingPullback X g) (sharpMappingPullback Y g)
      (f ≫ sharpMapOverBaseRestriction X Y g)).val ≫ sharpMappingPullbackToOriginal Y g =
        sharp.obj K ◁ (sharpMappingPullbackToOriginal X g) ≫ F at h₂
    rw [Category.id_comp] at h₂
    rw [h₂, ← Category.assoc, ← whiskerLeft_comp, hx]
  · exact (e _).property.trans (e _).property.symm

end
end HigherToposTheory.MarkedSSet
