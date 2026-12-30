module

public import HigherToposTheory.Chapter6.SmallKanExtensionSections

import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

/-!
# Restriction of presheaves along an embedding of partially ordered sets

Let `f : Q ⟶ P` be an embedding of small partially ordered sets and `D` a quasicategory with small
colimits. We show that restriction of `D`-valued presheaves along `f` has a left adjoint. It is
given by pointwise left Kan extension, see
[HTT Proposition 4.3.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302), applied to the
full subcategory on the image of `f`.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet

universe u

namespace HigherToposTheory

variable {P Q : Type (u + 1)} [PartialOrder P] [PartialOrder Q] (f : Q →o P)
  (hf : ∀ a b, f a ≤ f b → a ≤ b)

private noncomputable def imageIso : nerve Qᵒᵖ ≅
    (fullSubcategory (nerve Pᵒᵖ) (posetObjProp (∃ q, f q = ·)) : SSet.{u + 1}) :=
  nerveOpOrderIso (P' := posetSub (∃ q, f q = ·))
    { toFun q := ⟨f q, q, rfl⟩
      invFun x := x.2.choose
      left_inv q := by
        have h := (⟨f q, q, rfl⟩ : posetSub (∃ q, f q = ·)).2.choose_spec
        exact le_antisymm (hf _ _ h.le) (hf _ _ h.ge)
      right_inv x := Subtype.ext x.2.choose_spec
      map_rel_iff' := ⟨hf _ _, fun h ↦ f.monotone h⟩ } ≪≫ posetFullIso _

private theorem imageIso_hom_ι : (imageIso f hf).hom ≫
    (fullSubcategory (nerve Pᵒᵖ) (posetObjProp (∃ q, f q = ·))).ι =
      nerveMap f.monotone.functor.op := by
  rw [imageIso, Iso.trans_hom, Category.assoc, posetFullIso_hom_ι]
  rfl

include hf in
/-- **Left Kan extension along an embedding.** Let `f : Q ⟶ P` be an embedding of partially ordered
sets, that is, `f a ≤ f b` if and only if `a ≤ b`. Let `P` be small, and let `D` be a quasicategory
with small colimits. Then the restriction of `D`-valued presheaves along `f` has a left adjoint. -/
theorem exists_leftAdjoint_pre_nerveMap [Small.{u} P] {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D) :
    ∃ E : (ihom (nerve Qᵒᵖ)).obj D ⟶ (ihom (nerve Pᵒᵖ)).obj D,
      IsQuasicategoryLeftAdjoint E ((pre (nerveMap f.monotone.functor.op)).app D) := by
  let M := nerve Pᵒᵖ
  let : FunctorToTypes.Small.{u} M := small_nerve_op
  let : ((ihom (nerve Qᵒᵖ)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom M).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨L, hL, -, -⟩ := exists_leftKanSection (posetObjProp (∃ q, f q = ·)) hD
  let e : (ihom (nerve Qᵒᵖ)).obj D ≅
      (ihom (fullSubcategory M (posetObjProp (∃ q, f q = ·)) : SSet.{u + 1})).obj D :=
    { hom := (pre (imageIso f hf).inv).app D
      inv := (pre (imageIso f hf).hom).app D
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app] }
  have hr : (pre (nerveMap f.monotone.functor.op)).app D =
      (pre (fullSubcategory M (posetObjProp (∃ q, f q = ·))).ι).app D ≫ e.inv := by
    rw [← imageIso_hom_ι f hf, pre_map, NatTrans.comp_app]
  exact ⟨e.hom ≫ L, hL.of_endpointIso e (Iso.refl _) (by simp)
    (by rw [hr, Category.assoc, Iso.inv_hom_id, Category.comp_id]; exact Category.id_comp _)⟩

end HigherToposTheory
