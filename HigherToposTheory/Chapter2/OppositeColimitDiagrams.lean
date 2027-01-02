module

public import HigherToposTheory.Chapter2.InfinityColimits
public import LeanFormalizations.Quasicategories.ColimitConeOpposite

/-!
# Colimit and limit diagrams under simplicial opposite

The opposite of a specified colimit cocone is the limit cone of the opposite
diagram. This compares the Book's actual join diagrams and slice objects
for the duality used in
[HTT Remark 5.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=411)
(April 9, 2017, printed p. 393).
-/

@[expose] public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal joinExtensionsOpIso joinExtensionsOpIso_hom_app_right oppositeUnderJoinSimplexIso
    oppositeUnderJoinSimplexIso_fixed simplicialJoinUnderRightAdjunction
    simplicialJoinUnderRight_homEquiv_app_right)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

variable {K X Y : SSet.{u}}

/-- The opposite of the Book cocone category is the Book cone category of the opposite diagram. -/
noncomputable def simplicialUndercategoryOpIso (p : K ⟶ X) :
    (simplicialUndercategory p).op ≅ simplicialOvercategory (opFunctor.map p) :=
  opFunctor.mapIso (simplicialUndercategoryIsoShared p) ≪≫
    joinExtensionsOpIso p ≪≫ (simplicialOvercategoryIsoShared (opFunctor.map p)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The opposite slice isomorphism commutes with the actual projection to the ambient opposite. -/
theorem simplicialUndercategoryOpIso_hom_projection (p : K ⟶ X) :
    (simplicialUndercategoryOpIso p).hom ≫ simplicialOvercategoryProjection (opFunctor.map p) =
      opFunctor.map (simplicialUndercategoryProjection p) := by
  unfold simplicialUndercategoryOpIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← simplicialOvercategoryIsoShared_projection (opFunctor.map p), Iso.inv_hom_id_assoc,
    LeanFormalizations.Quasicategories.joinExtensionsOpIso_projection,
    ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]

/-- The actual opposite cone of a joined cocone, with the point as the left factor. -/
noncomputable def oppositeCoconeDiagram (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialJoin (Δ[0] : SSet.{u}) K.op ⟶ X.op :=
  (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map f

set_option backward.isDefEq.respectTransparency false in
/-- The opposite cone restricts to the opposite of the original cocone's fixed diagram. -/
@[reassoc]
theorem oppositeCoconeDiagram_restrict (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialJoinInr Δ[0] K.op ≫ oppositeCoconeDiagram f =
      opFunctor.map (simplicialJoinInl K Δ[0] ≫ f) := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K.op ≫
      ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map f) =
    opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] ≫ f)
  rw [← oppositeUnderJoinSimplexIso_fixed K ⦋0⦌, Category.assoc,
    Iso.hom_inv_id_assoc, opFunctor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Taking the opposite of a joined cocone commutes with postcomposition. -/
@[reassoc]
theorem oppositeCoconeDiagram_postcomp (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (q : X ⟶ Y) :
    oppositeCoconeDiagram (f ≫ q) = oppositeCoconeDiagram f ≫ opFunctor.map q := by
  rw [oppositeCoconeDiagram, opFunctor.map_comp, ← Category.assoc, oppositeCoconeDiagram]

set_option backward.isDefEq.respectTransparency false in
private theorem sharedOvercategoryVertex_right (p : K ⟶ X)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c).right =
      (simplicialOvercategoryVertexEquiv p c).val := by
  let P := (Δ[0] : SSet.{u})
  let f : P ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm c
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv P (Under.mk p)
  let g := f ≫ (simplicialOvercategoryIsoShared p).hom
  have h := simplicialJoinUnderRight_homEquiv_app_right (e.symm g)
    (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))
  change ((e (e.symm g)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P))).right = _ at h
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp] at h
  have hc : f.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P)) = c :=
    SSet.yonedaEquiv.apply_symm_apply c
  change ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌)
    (f.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 P)))).right = _ at h
  rw [hc] at h
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  exact h.trans (simplicialOvercategoryIsoShared_homEquiv p f)

private theorem sharedUndercategoryVertex_right (p : K ⟶ X)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    ((simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c).right =
      (simplicialUndercategoryVertexEquiv p c).val := by
  have h := simplicialUndercategoryHomEquiv_stdSimplex_right p ⦋0⦌ (SSet.yonedaEquiv.symm c)
  rw [Equiv.apply_symm_apply] at h
  rw [simplicialUndercategoryIsoShared_hom_app_right, simplicialUndercategoryVertexEquiv_apply_val]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The opposite slice comparison sends the specified cocone vertex to the actual opposite
of its whole join diagram. -/
theorem simplicialUndercategoryOpIso_coneDiagram (p : K ⟶ X)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (opFunctor.map p)
      ((simplicialUndercategoryOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm c))).val =
      oppositeCoconeDiagram (simplicialUndercategoryVertexEquiv p c).val := by
  rw [← sharedOvercategoryVertex_right]
  let h := (simplicialOvercategoryIsoShared (opFunctor.map p))
  let t := (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let s := (joinExtensionsOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm t)
  change (h.hom.app (op ⦋0⦌) (h.inv.app (op ⦋0⦌) s)).right = _
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app h.inv_hom_id (op ⦋0⦌)) s
  change h.hom.app (op ⦋0⦌) (h.inv.app (op ⦋0⦌) s) = s at hs
  rw [hs]
  unfold s
  rw [joinExtensionsOpIso_hom_app_right, Equiv.apply_symm_apply,
    sharedUndercategoryVertex_right, oppositeCoconeDiagram]

/-- A specified cocone vertex is a colimit exactly when its image under the actual
opposite slice comparison is a limit. -/
theorem isInfinityColimit_iff_isInfinityLimit_opposite (p : K ⟶ X)
    (c : (simplicialUndercategory p) _⦋0⦌) :
    IsInfinityColimit p c ↔ IsInfinityLimit (opFunctor.map p)
      ((simplicialUndercategoryOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm c)) := by
  let e := simplicialUndercategoryOpIso p
  let c' := opObjEquiv.symm c
  change IsFinal (simplicialUndercategory p).op c' ↔
    IsFinal (simplicialOvercategory (opFunctor.map p)) (e.hom.app (op ⦋0⦌) c')
  refine ⟨fun h ↦ h.map_iso e, fun h ↦ ?_⟩
  have h' := h.map_iso e.symm
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) c'
  change e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) c') = c' at he
  rwa [Iso.symm_hom, he] at h'

/-- A whole cocone is a colimit diagram exactly when its opposite is a limit diagram. -/
theorem isColimitDiagram_iff_isLimitDiagram_opposite
    (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    IsColimitDiagram f ↔ IsLimitDiagram (oppositeCoconeDiagram f) := by
  let p := simplicialJoinInl K Δ[0] ≫ f
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨f, rfl⟩
  change IsInfinityColimit p c ↔ _
  rw [isInfinityColimit_iff_isInfinityLimit_opposite, isInfinityLimit_iff_isLimitDiagram,
    simplicialUndercategoryOpIso_coneDiagram]
  unfold c
  rw [Equiv.apply_symm_apply]

end HigherToposTheory
