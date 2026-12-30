module

public import HigherToposTheory.Chapter5.IndAmbientCones
import all LeanFormalizations.Quasicategories.FilteredUniverseJoin
import all LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# Composing universe lifts of cones

Lifting a simplicial set to a larger universe in two steps agrees with lifting it in one step,
by the evident isomorphism `uliftCompIso`. This module checks that the lift of cones
`IndAmbient.liftCone`, which uses the comparison of joins `uliftJoinIso`, is compatible with this
isomorphism (`liftCone_liftCone`). The comparison of joins is characterized by its values on the
unit of the left Kan extension defining the join, so it suffices to compare the units.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u v w

namespace HigherToposTheory.ColimitCompletion

noncomputable section

/-! The join of the formalization library, which the comparisons `uliftJoinIso` use. -/
local notation "lfJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "lfJoinBifunctor" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor
local notation "ordinalSum" => LeanFormalizations.Quasicategories.augmentedOrdinalSum
local notation "augmentation" => LeanFormalizations.Quasicategories.terminalAugmentation

/-- Lifting in two steps agrees with lifting in one step. -/
def uliftCompIso (X : SSet.{u}) :
    (SSet.uliftFunctor.{w, max u v}).obj ((SSet.uliftFunctor.{v, u}).obj X) ≅
      (SSet.uliftFunctor.{max v w, u}).obj X :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso (Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift.symm)))
    (fun _ ↦ rfl)

@[reassoc]
theorem uliftCompIso_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (SSet.uliftFunctor.{w, max u v}).map ((SSet.uliftFunctor.{v, u}).map f) ≫
        (uliftCompIso.{u, v, w} Y).hom =
      (uliftCompIso.{u, v, w} X).hom ≫ (SSet.uliftFunctor.{max v w, u}).map f :=
  rfl

/-! ### Left Kan extensions of types -/

section LanLift

variable {A B : Type} [SmallCategory A] [SmallCategory B] (D : A ⥤ B)

/-- The lift of a left Kan extension of types in two steps agrees with the lift in one step. -/
private theorem lanLiftIso_trans {F : A ⥤ Type u} {G₁ : A ⥤ Type (max u v)}
    {G₂ : A ⥤ Type (max u v w)} (e₁ : F ⋙ CategoryTheory.uliftFunctor.{v, u} ≅ G₁)
    (e₂ : G₁ ⋙ CategoryTheory.uliftFunctor.{w, max u v} ≅ G₂)
    (e₃ : F ⋙ CategoryTheory.uliftFunctor.{max v w, u} ≅ G₂)
    (h : ∀ a x, e₃.hom.app a x = e₂.hom.app a (ULift.up (e₁.hom.app a (ULift.up x.down))))
    (b : B) (y : (D.lan.obj F ⋙ CategoryTheory.uliftFunctor.{max v w, u}).obj b) :
    (lanLiftIso D e₃).hom.app b y =
      (lanLiftIso D e₂).hom.app b (ULift.up ((lanLiftIso D e₁).hom.app b (ULift.up y.down))) := by
  let U := CategoryTheory.uliftFunctor.{max v w, u}
  let κ : D.lan.obj F ⋙ U ⟶
      (D.lan.obj F ⋙ CategoryTheory.uliftFunctor.{v, u}) ⋙
        CategoryTheory.uliftFunctor.{w, max u v} :=
    { app := fun _ ↦ ↾fun y ↦ ULift.up (ULift.up y.down)
      naturality := fun _ _ _ ↦ rfl }
  let φ : D.lan.obj F ⋙ U ⟶ D.lan.obj G₂ :=
    κ ≫ whiskerRight (lanLiftIso D e₁).hom CategoryTheory.uliftFunctor.{w, max u v} ≫
      (lanLiftIso D e₂).hom
  suffices hφ : (lanLiftIso D e₃).hom = φ from congrArg (fun t ↦ t.app b y) hφ
  let : (D.lan.obj F ⋙ U).IsLeftKanExtension
      (whiskerRight (D.lanUnit.app F) U ≫ (Functor.associator _ _ _).hom) :=
    PreservesLeftKanExtension.preserves (D.lan.obj F) (D.lanUnit.app F)
  apply hom_ext_of_isLeftKanExtension _
    (whiskerRight (D.lanUnit.app F) U ≫ (Functor.associator _ _ _).hom)
  rw [Category.assoc, lanLiftIso_fac]
  ext a x
  have h₁ := ConcreteCategory.congr_hom (CC := fun T : Type (max u v) ↦ T)
    (NatTrans.congr_app (lanLiftIso_fac D e₁) a) (ULift.up x.down)
  have h₂ := ConcreteCategory.congr_hom (CC := fun T : Type (max u v w) ↦ T)
    (NatTrans.congr_app (lanLiftIso_fac D e₂) a)
    (ULift.up (e₁.hom.app a (ULift.up x.down)))
  change (D.lanUnit.app G₂).app a (e₃.hom.app a x) =
    (lanLiftIso D e₂).hom.app (D.obj a)
      (ULift.up ((lanLiftIso D e₁).hom.app (D.obj a) (ULift.up ((D.lanUnit.app F).app a x.down))))
  change (lanLiftIso D e₁).hom.app (D.obj a) (ULift.up ((D.lanUnit.app F).app a x.down)) =
    (D.lanUnit.app G₁).app a (e₁.hom.app a (ULift.up x.down)) at h₁
  change (lanLiftIso D e₂).hom.app (D.obj a)
      (ULift.up ((D.lanUnit.app G₁).app a (e₁.hom.app a (ULift.up x.down)))) =
    (D.lanUnit.app G₂).app a (e₂.hom.app a (ULift.up (e₁.hom.app a (ULift.up x.down)))) at h₂
  rw [h₁, h₂, h]

end LanLift

/-! ### Joins -/

section Join

/-- The comparison of external products under the two-step lift. -/
private def compProductIso (X Y : SSet.{u}) :
    uliftJoinProduct ((SSet.uliftFunctor.{w, max u v}).obj ((SSet.uliftFunctor.{v, u}).obj X))
        ((SSet.uliftFunctor.{w, max u v}).obj ((SSet.uliftFunctor.{v, u}).obj Y)) ≅
      uliftJoinProduct ((SSet.uliftFunctor.{max v w, u}).obj X)
        ((SSet.uliftFunctor.{max v w, u}).obj Y) :=
  (externalProductBifunctor _ _ _).mapIso
    (((augmentation).mapIso (uliftCompIso.{u, v, w} X)).prod
      ((augmentation).mapIso (uliftCompIso.{u, v, w} Y)))

private theorem augJoinLift_comp (X Y : SSet.{u}) :
    let X₁ := (SSet.uliftFunctor.{v, u}).obj X
    let Y₁ := (SSet.uliftFunctor.{v, u}).obj Y
    let e : uliftJoinProduct X₁ Y₁ ⋙ CategoryTheory.uliftFunctor.{w, max u v} ≅
        uliftJoinProduct ((SSet.uliftFunctor.{max v w, u}).obj X)
          ((SSet.uliftFunctor.{max v w, u}).obj Y) :=
      prodLift.{max u v, w} X₁ Y₁ ≪≫ compProductIso.{u, v, w} X Y
    (lanLiftIso ordinalSum e).hom =
      (lanLiftIso ordinalSum (prodLift.{max u v, w} X₁ Y₁)).hom ≫
        (Functor.lan (H := Type (max u v w)) ordinalSum).map
          (compProductIso.{u, v, w} X Y).hom := by
  intro X₁ Y₁ e
  have h := lanLiftIso_naturality ordinalSum (prodLift.{max u v, w} X₁ Y₁) e
    (𝟙 _) (compProductIso.{u, v, w} X Y).hom (by simp [e])
  simpa only [CategoryTheory.Functor.map_id, Functor.whiskerRight_id', Category.id_comp] using h

/-- The comparison of joins under the two-step lift agrees with the comparison under the one-step
lift. -/
theorem uliftJoinIso_comp (X Y : SSet.{u}) :
    (uliftCompIso.{u, v, w} (lfJoin X Y)).inv ≫
        (SSet.uliftFunctor.{w, max u v}).map (uliftJoinIso.{u, v} X Y).hom ≫
        (uliftJoinIso.{max u v, w} _ _).hom ≫
        (lfJoinBifunctor).map ((uliftCompIso.{u, v, w} X).hom ×ₘ (uliftCompIso.{u, v, w} Y).hom) =
      (uliftJoinIso.{u, max v w} X Y).hom := by
  ext d z
  let X₁ := (SSet.uliftFunctor.{v, u}).obj X
  let Y₁ := (SSet.uliftFunctor.{v, u}).obj Y
  let e : uliftJoinProduct X₁ Y₁ ⋙ CategoryTheory.uliftFunctor.{w, max u v} ≅
      uliftJoinProduct ((SSet.uliftFunctor.{max v w, u}).obj X)
        ((SSet.uliftFunctor.{max v w, u}).obj Y) :=
    prodLift.{max u v, w} X₁ Y₁ ≪≫ compProductIso.{u, v, w} X Y
  have h := lanLiftIso_trans.{u, v, w}
    (A := AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ) (B := AugmentedSimplexCategoryᵒᵖ)
    ordinalSum (F := uliftJoinProduct X Y)
    (G₁ := uliftJoinProduct X₁ Y₁)
    (G₂ := uliftJoinProduct ((SSet.uliftFunctor.{max v w, u}).obj X)
      ((SSet.uliftFunctor.{max v w, u}).obj Y))
    (prodLift.{u, v} X Y) e (prodLift.{u, max v w} X Y) (by
      rintro ⟨⟨a⟩, ⟨b⟩⟩ x
      cases a <;> cases b <;> rfl)
    (AugmentedSimplexCategory.inclusion.op.obj d) z
  rw [augJoinLift_comp] at h
  exact h.symm

/-- The comparison of joins with a standard simplex under the two-step lift agrees with the
comparison under the one-step lift. -/
theorem uliftJoinStdIso_comp (X : SSet.{u}) (d : SimplexCategory) :
    (uliftCompIso.{u, v, w} (lfJoin X (SSet.stdSimplex.obj d))).inv ≫
        (SSet.uliftFunctor.{w, max u v}).map (uliftJoinStdIso.{u, v} X d).hom ≫
        (uliftJoinStdIso.{max u v, w} _ d).hom ≫
        (lfJoinBifunctor).map ((uliftCompIso.{u, v, w} X).hom ×ₘ 𝟙 (SSet.stdSimplex.obj d)) =
      (uliftJoinStdIso.{u, max v w} X d).hom := by
  have n := uliftJoinIso_naturality.{max u v, w} (𝟙 ((SSet.uliftFunctor.{v, u}).obj X))
    (uliftStdIso.{u, v} d).hom
  unfold uliftJoinStdIso
  conv_rhs => rw [Iso.trans_hom, ← uliftJoinIso_comp.{u, v, w}]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% n]
  simp only [← Functor.map_comp]
  congr 4

end Join

/-! ### Cones -/

/-- Lifting a cone in two steps agrees with lifting it in one step. -/
theorem liftCone_liftCone {K B : SSet.{u}} (c : simplicialRightCone K ⟶ B) :
    IndAmbient.liftCone.{max u v, w} (IndAmbient.liftCone.{u, v} c) ≫
        (uliftCompIso.{u, v, w} B).hom =
      simplicialRightConeFunctor.map (uliftCompIso.{u, v, w} K).hom ≫
        IndAmbient.liftCone.{u, max v w} c := by
  have L := uliftJoinStdIso_comp.{u, v, w} K ⦋0⦌
  have h : (uliftJoinStdIso.{max u v, w} ((SSet.uliftFunctor.{v, u}).obj K) ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{w, max u v}).map (uliftJoinStdIso.{u, v} K ⦋0⦌).inv ≫
        (uliftCompIso.{u, v, w} (lfJoin K Δ[0])).hom =
      (lfJoinBifunctor).map ((uliftCompIso.{u, v, w} K).hom ×ₘ 𝟙 Δ[0]) ≫
        (uliftJoinStdIso.{u, max v w} K ⦋0⦌).inv := by
    rw [Iso.inv_comp_eq, ← Functor.mapIso_inv, Iso.inv_comp_eq, Functor.mapIso_hom]
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv, ← L]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h2 := h =≫ (SSet.uliftFunctor.{max v w, u}).map c
  simp only [Category.assoc] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · rfl

end

end HigherToposTheory.ColimitCompletion
