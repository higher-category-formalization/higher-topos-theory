module

public import HigherToposTheory.Chapter7.EtaleSimplicialCopower
public import HigherToposTheory.Chapter7.HypercoverIndex
public import Mathlib.CategoryTheory.Functor.Currying

/-! The degreewise copower presents the original tensor of a simplicial presheaf. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SimplicialCopower

open HypercoverFiniteRefinement

set_option backward.isDefEq.respectTransparency false

universe u

variable {C : Type u} [SmallCategory C]
variable (W : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u})

/-- The inclusion of the simplex-labeled copy into the presheaf tensor. -/
def tensorLeg {n : SimplexCategoryᵒᵖ} (t : K.obj n) :
    (levels W).obj n ⟶ (levels (presheafTensor W K)).obj n where
  app _ := TypeCat.ofHom fun w ↦ (w, t)
  naturality _ _ _ := rfl

/-- The map identifies the simplex-labeled copy by the original pair in the tensor. -/
def toTensor : copower (levels W) K ⟶ levels (presheafTensor W K) where
  app n := Sigma.desc fun t ↦ tensorLeg W K t
  naturality n m f := by
    apply Sigma.hom_ext
    intro t
    change leg (levels W) t ≫ (copower (levels W) K).map f ≫ _ = _
    rw [leg_map_assoc, Sigma.ι_comp_desc]
    rw [← Category.assoc (Sigma.ι _ t) (Sigma.desc _), Sigma.ι_comp_desc]
    rfl

@[reassoc (attr := simp)]
theorem leg_toTensor {n : SimplexCategoryᵒᵖ} (t : K.obj n) :
    leg (levels W) t ≫ (toTensor W K).app n = tensorLeg W K t := by
  unfold toTensor
  exact Sigma.ι_comp_desc _ t

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_toTensor_app (n : SimplexCategoryᵒᵖ) : IsIso ((toTensor W K).app n) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro V
  let F := (evaluation Cᵒᵖ (Type u)).obj V
  let U := fun _ : K.obj n ↦ (levels W).obj n
  let e := (PreservesCoproduct.iso F U) ≪≫ Types.coproductIso (fun t ↦ F.obj (U t))
  let e' : F.obj (∐ U) ≅ ((levels (presheafTensor W K)).obj n).obj V :=
    e ≪≫ Equiv.toIso ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _))
  have h : ((toTensor W K).app n).app V = e'.hom := by
    apply (cancel_epi e.inv).1
    apply ConcreteCategory.hom_ext
    rintro ⟨t, x⟩
    have he : e.inv ⟨t, x⟩ = (leg (levels W) t).app V x := by
      change (PreservesCoproduct.iso F U).inv ((Types.coproductIso _).inv ⟨t, x⟩) = _
      rw [Types.coproductIso_mk_comp_inv_apply, PreservesCoproduct.inv_hom]
      exact ConcreteCategory.congr_hom (ι_comp_sigmaComparison F U t) x
    change ((toTensor W K).app n).app V (e.inv ⟨t, x⟩) = e'.hom (e.inv ⟨t, x⟩)
    rw [he]
    calc
      _ = (x, t) := ConcreteCategory.congr_hom
        (NatTrans.congr_app (leg_toTensor W K t) V) x
      _ = _ := by rw [← he]; simp [e', ← CategoryTheory.comp_apply]; rfl
  rw [h]
  infer_instance

/-- The copower is isomorphic to the original pointwise tensor, in every degree. -/
def tensorIso : copower (levels W) K ≅ levels (presheafTensor W K) :=
  letI : IsIso (toTensor W K) := (NatTrans.isIso_iff_isIso_app _).2 (isIso_toTensor_app W K)
  asIso (toTensor W K)

/-- Restriction to a parameter vertex in the original presheaf. -/
@[expose]
def atTensorVertex (x : K _⦋0⦌) : W ⟶ presheafTensor W K where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun w ↦ (w, K.map (n.unop.const _ 0).op x)
      naturality n m f := by
        ext w
        change (_, K.map (m.unop.const _ 0).op x) =
          (_, K.map f (K.map (n.unop.const _ 0).op x))
        rw [← CategoryTheory.comp_apply, ← K.map_comp]
        rfl }
  naturality _ _ _ := rfl

/-- Flipping the variables gives the original degreewise presheaf functor. -/
abbrev flipLevels : (Cᵒᵖ ⥤ SSet.{u}) ⥤ (SimplexCategoryᵒᵖ ⥤ Cᵒᵖ ⥤ Type u) :=
  (Functor.flipping : (Cᵒᵖ ⥤ SSet.{u}) ≌
    (SimplexCategoryᵒᵖ ⥤ Cᵒᵖ ⥤ Type u)).functor

/-- The parameter vertex in the copower is the original parameter vertex in the tensor. -/
@[reassoc]
theorem atVertex_tensorIso (x : K _⦋0⦌) :
    atVertex (levels W) x ≫ (tensorIso W K).hom = (flipLevels (C := C)).map (atTensorVertex W K x) := by
  change atVertex (levels W) x ≫ toTensor W K = _
  ext n V w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (leg_toTensor W K _) V) w

@[reassoc]
theorem mapParameter_tensorIso {L : SSet.{u}} (i : K ⟶ L) :
    mapParameter (levels W) i ≫ (tensorIso W L).hom =
      (tensorIso W K).hom ≫ (flipLevels (C := C)).map (presheafTensorMapRight W i) := by
  ext n : 1
  apply Sigma.hom_ext
  intro t
  change leg (levels W) t ≫ (mapParameter (levels W) i).app n ≫ (toTensor W L).app n =
    leg (levels W) t ≫ (toTensor W K).app n ≫ _
  rw [leg_mapParameter_assoc, leg_toTensor, leg_toTensor_assoc]
  rfl

end HigherToposTheory.SimplicialCopower
