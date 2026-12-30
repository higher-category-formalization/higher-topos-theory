module

import HigherToposTheory.Chapter5.WallRelativeConeTransport
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
Attach the degree-one generator with coefficient `-1` to a target with
generators in degrees one and two. The actual cone differential has this signed
coefficient, and the degree-two generator survives the canonical inclusion.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallStalkBasisAttachmentHomology

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ

private abbrev stalk (n : ℕ) : ChainComplex (ModuleCat ℤ) ℕ :=
  (single (ModuleCat ℤ) (ComplexShape.down ℕ) n).obj Z

private abbrev target := stalk 1 ⊞ stalk 2

private def attach : stalk 1 ⟶ target :=
  -biprod.inl

private theorem step (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

private theorem attach_homology_iso : IsIso (homologyMap attach 1) := by
  let H := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 1
  let e := H.mapBiprod (stalk 1) (stalk 2)
  have hz : IsZero ((stalk 2).homology 1) :=
    isZero_single_obj_homology (ComplexShape.down ℕ) 2 Z 1 (by decide)
  let i : (stalk 1).homology 1 ≅ target.homology 1 := isoBiprodZero hz ≪≫ e.symm
  have hi : homologyMap (biprod.inl : stalk 1 ⟶ target) 1 = i.hom := by
    change H.map biprod.inl = biprod.inl ≫ e.inv
    rw [Functor.mapBiprod_inv, biprod.inl_desc]
  rw [attach, homologyMap_neg, hi]
  exact (-i).isIso_hom

/-- The shifted source generator has boundary with coefficient `-1` in the target. -/
private theorem signed_boundary :
    let e := singleObjXSelf (ComplexShape.down ℕ) 1 Z
    let p : target ⟶ stalk 1 := biprod.fst
    (e.inv ≫ homotopyCofiber.inlX attach 1 2 (step 1) ≫ (homotopyCofiber attach).d 2 1 ≫
      homotopyCofiber.sndX attach 1 ≫ p.f 1 ≫ e.hom) (1 : ℤ) = -1 := by
  dsimp only
  have hd : homotopyCofiber.inlX attach 1 2 (step 1) ≫ (homotopyCofiber attach).d 2 1 =
      attach.f 1 ≫ homotopyCofiber.inrX attach 1 := by
    change _ ≫ homotopyCofiber.d attach 2 1 = _
    rw [homotopyCofiber.inlX_d attach 2 1 0 (step 1) (step 0)]
    simp only [stalk, single_obj_d, zero_comp, neg_zero, zero_add]
  rw [reassoc_of% hd, homotopyCofiber.inrX_sndX_assoc]
  have h : attach.f 1 ≫ (biprod.fst : target ⟶ stalk 1).f 1 = -𝟙 ((stalk 1).X 1) := by
    rw [← comp_f, attach, Preadditive.neg_comp, biprod.inl_fst, neg_f_apply, id_f]
  rw [reassoc_of% h, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, Iso.inv_hom_id]
  rfl

private theorem attached_degree_homology_vanishes : IsZero ((homotopyCofiber attach).homology 1) :=
  isZero_homology_wallStalkCone attach attach_homology_iso

/-- The class of the degree-two generator has nonzero image under the actual cone inclusion. -/
private theorem next_generator_survives :
    homologyMap ((biprod.inr : stalk 2 ⟶ target) ≫ homotopyCofiber.inr attach) 2
      ((singleObjHomologySelfIso (ComplexShape.down ℕ) 2 Z).inv (1 : ℤ)) ≠ 0 := by
  let p := homologyMap (biprod.inr : stalk 2 ⟶ target) 2
  let q := homologyMap (homotopyCofiber.inr attach) 2
  let e := singleObjHomologySelfIso (ComplexShape.down ℕ) 2 Z
  have hp : p ≫ homologyMap (biprod.snd : target ⟶ stalk 2) 2 = 𝟙 _ := by
    rw [← homologyMap_comp, biprod.inr_snd, homologyMap_id]
  let : Mono p := mono_of_mono_fac hp
  let : IsIso q := isIso_homologyMap_inr_wallStalkCone attach attach_homology_iso 2 (by decide)
  rw [homologyMap_comp]
  intro h
  have hz : e.inv (1 : ℤ) = 0 := by
    apply (ModuleCat.mono_iff_injective (p ≫ q)).1 inferInstance
    change (p ≫ q).hom (e.inv (1 : ℤ)) = (p ≫ q).hom 0
    rw [map_zero]
    exact h
  have hOne := ConcreteCategory.congr_hom e.inv_hom_id (1 : ℤ)
  have hz' := congrArg (fun x ↦ e.hom x) hz
  change e.hom.hom (e.inv (1 : ℤ)) = e.hom.hom 0 at hz'
  rw [map_zero] at hz'
  exact one_ne_zero (hOne.symm.trans hz')

/-- The signed degree-zero basis attachment gives an acyclic cone. -/
private theorem degree_zero_attachment :
    (homotopyCofiber (-𝟙 (stalk 0))).Acyclic := by
  let e := -Iso.refl (stalk 0)
  let H := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 0
  exact acyclic_wallStalkCone e.hom (H.mapIso e).isIso_hom fun j hj ↦
    isZero_single_obj_homology (ComplexShape.down ℕ) 0 Z j hj

end

end HigherToposTheory.Examples.WallStalkBasisAttachmentHomology
