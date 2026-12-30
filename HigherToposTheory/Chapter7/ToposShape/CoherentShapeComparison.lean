module

public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter7.ToposShape.CanonicalFiberTransport
public import HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor
public import HigherToposTheory.Chapter7.ToposShape.ShapeFunctorRTop
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.AdjointFunctorCategories.InitialRowPrism
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.LeftAdjointUniqueness
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter6.AdjunctionUniverseLift
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter7.ToposShape.BicategoryCalculus
import HigherToposTheory.Chapter7.ToposShape.HomotopyBicategory
import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor
import all HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration
import all HigherToposTheory.Chapter7.ToposShape.ShapeMorphism

/-!
# Homotopy-category comparison for the coherent shape functor (HTT Remark 7.1.6.6)

This file completes [HTT Remark 7.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732)
by proving that the coherent ∞-functors

* `shapeOverSpaces : rTopOverSpaces.{u} ⟶ proSpacesLifted.{u}`
* `coherentShapeFunctor : (rTop.{u} : SSet.{u + 2}) ⟶ proSpacesLifted.{u}`

constructed in `HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor` agree naturally on
homotopy categories with `shapeFunctor` and `shapeFunctorRTop` (HTT Remarks 7.1.6.3–7.1.6.6).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open Bicategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial Bicategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : spaces.{u}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces

local instance (X : HoQCat.{u + 1}) : X.obj.Quasicategory := X.property

private abbrev L : SSet.{u + 1} ⥤ SSet.{u + 2} := SSet.uliftFunctor.{u + 2, u + 1}

private local instance (X : HoQCat.{u + 1}) : (L.obj X.obj).Quasicategory :=
  (quasicategory_ulift_iff X.obj).2 X.property

/-! ### Section 1: Universe-lifting 2-functor on `HoQCat` -/

section ULiftHoQCat

private theorem uncurry_comp_pre {X Y Z W : SSet.{u}} (f : X ⟶ Y) (u : W ⟶ (ihom Y).obj Z) :
    uncurry (u ≫ (pre f).app Z) = (f ▷ W) ≫ uncurry u := by
  rw [uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hPre : (X ◁ (pre f).app Z) ≫ (ihom.ev X).app Z = (f ▷ (ihom Y).obj Z) ≫ (ihom.ev Y).app Z :=
    MonoidalClosed.uncurry_pre f Z
  rw [hPre, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, ← uncurry_eq]

private theorem uliftIhomIso_pre_naturality {A B C : SSet.{u + 1}} (k : A ⟶ B) :
    (uliftIhomIso.{u + 1, u + 2} B C).hom ≫ L.map ((pre k).app C) =
      (pre (L.map k)).app (L.obj C) ≫ (uliftIhomIso.{u + 1, u + 2} A C).hom := by
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply congrArg ULift.up
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  change uncurry (SSet.yonedaEquiv.symm (((pre k).app C).app (op d) (SSet.yonedaEquiv
      (curry (ff.preimage ((uliftProdIso B (stdSimplex.obj d)).hom ≫
        (L.obj B ◁ (uliftStdIso d).hom) ≫ uncurry (SSet.yonedaEquiv.symm s))))))) =
    uncurry (curry (ff.preimage ((uliftProdIso A (stdSimplex.obj d)).hom ≫
      (L.obj A ◁ (uliftStdIso d).hom) ≫
      uncurry (SSet.yonedaEquiv.symm (((pre (L.map k)).app (L.obj C)).app (op d) s)))))
  rw [uncurry_curry]
  have hPreApp1 {X Y Z : SSet.{u + 1}} (f : X ⟶ Y) (t : ((ihom Y).obj Z).obj (op d)) :
      SSet.yonedaEquiv.symm (((pre f).app Z).app (op d) t) =
        SSet.yonedaEquiv.symm t ≫ (pre f).app Z := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hPreApp2 {X Y Z : SSet.{u + 2}} (f : X ⟶ Y) (t : ((ihom Y).obj Z).obj (op d)) :
      SSet.yonedaEquiv.symm (((pre f).app Z).app (op d) t) =
        SSet.yonedaEquiv.symm t ≫ (pre f).app Z := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hPreApp1, hPreApp2, Equiv.symm_apply_apply, uncurry_comp_pre, uncurry_comp_pre, uncurry_curry]
  apply ff.map_injective
  rw [Functor.map_comp, ff.map_preimage, ff.map_preimage]
  have hComm : L.map (k ▷ stdSimplex.obj d) ≫ (uliftProdIso B (stdSimplex.obj d)).hom ≫
      (L.obj B ◁ (uliftStdIso d).hom) =
      (uliftProdIso A (stdSimplex.obj d)).hom ≫ (L.obj A ◁ (uliftStdIso d).hom) ≫
      (L.map k ▷ stdSimplex.obj d) := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro p; rfl
  simpa only [Category.assoc] using congrArg (· ≫ uncurry (SSet.yonedaEquiv.symm s)) hComm

private theorem uliftIhomIso_post_naturality {A B C : SSet.{u + 1}} (h : B ⟶ C) :
    (uliftIhomIso.{u + 1, u + 2} A B).hom ≫ L.map ((ihom A).map h) =
      (ihom (L.obj A)).map (L.map h) ≫ (uliftIhomIso.{u + 1, u + 2} A C).hom := by
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply congrArg ULift.up
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  change uncurry (SSet.yonedaEquiv.symm (((ihom A).map h).app (op d) (SSet.yonedaEquiv
      (curry (ff.preimage ((uliftProdIso A (stdSimplex.obj d)).hom ≫
        (L.obj A ◁ (uliftStdIso d).hom) ≫ uncurry (SSet.yonedaEquiv.symm s))))))) =
    uncurry (curry (ff.preimage ((uliftProdIso A (stdSimplex.obj d)).hom ≫
      (L.obj A ◁ (uliftStdIso d).hom) ≫
      uncurry (SSet.yonedaEquiv.symm (((ihom (L.obj A)).map (L.map h)).app (op d) s)))))
  rw [uncurry_curry]
  have hPost1 {X Y Z : SSet.{u + 1}} (f : Y ⟶ Z) (t : ((ihom X).obj Y).obj (op d)) :
      SSet.yonedaEquiv.symm (((ihom X).map f).app (op d) t) =
        SSet.yonedaEquiv.symm t ≫ (ihom X).map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hPost2 {X Y Z : SSet.{u + 2}} (f : Y ⟶ Z) (t : ((ihom X).obj Y).obj (op d)) :
      SSet.yonedaEquiv.symm (((ihom X).map f).app (op d) t) =
        SSet.yonedaEquiv.symm t ≫ (ihom X).map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hPost1, hPost2, Equiv.symm_apply_apply, uncurry_natural_right, uncurry_natural_right,
    uncurry_curry]
  apply ff.map_injective
  rw [Functor.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, Category.assoc]

/-- The equivalence `Ho(Fun(A, B)) ⥤ Ho(Fun(A↑, B↑))` induced by `SSet.uliftFunctor` and
`uliftIhomIso`. -/
private def uliftFunUp (A B : SSet.{u + 1}) :
    ((ihom A).obj B).HomotopyCategory ⥤ ((ihom (L.obj A)).obj (L.obj B)).HomotopyCategory :=
  homotopyCategoryULiftUp.{u + 2} ((ihom A).obj B) ⋙
    mapHomotopyCategory (uliftIhomIso.{u + 1, u + 2} A B).inv

private def uliftFunUpEquivalence (A B : SSet.{u + 1}) :
    ((ihom A).obj B).HomotopyCategory ≌ ((ihom (L.obj A)).obj (L.obj B)).HomotopyCategory :=
  (homotopyCategoryULiftEquivalence.{u + 2} ((ihom A).obj B)).symm.trans
    (CategoryTheory.Equivalence.mk
      (mapHomotopyCategory (uliftIhomIso.{u + 1, u + 2} A B).inv)
      (mapHomotopyCategory (uliftIhomIso.{u + 1, u + 2} A B).hom)
      (eqToIso (by
        change 𝟭 _ = (SSet.hoFunctor.map (uliftIhomIso.{u + 1, u + 2} A B).inv).toFunctor ⋙
          (SSet.hoFunctor.map (uliftIhomIso.{u + 1, u + 2} A B).hom).toFunctor
        rw [← Cat.Hom.comp_toFunctor, ← SSet.hoFunctor.map_comp, Iso.inv_hom_id,
          SSet.hoFunctor.map_id]; rfl))
      (eqToIso (by
        change (SSet.hoFunctor.map (uliftIhomIso.{u + 1, u + 2} A B).hom).toFunctor ⋙
          (SSet.hoFunctor.map (uliftIhomIso.{u + 1, u + 2} A B).inv).toFunctor = 𝟭 _
        rw [← Cat.Hom.comp_toFunctor, ← SSet.hoFunctor.map_comp, Iso.hom_inv_id,
          SSet.hoFunctor.map_id]; rfl)))

private instance uliftFunUp_isEquivalence (A B : SSet.{u + 1}) :
    (uliftFunUp A B).IsEquivalence :=
  (uliftFunUpEquivalence A B).isEquivalence_functor

private theorem uliftFunUp_obj_functorClass {A B : SSet.{u + 1}} (f : A ⟶ B) :
    (uliftFunUp A B).obj (functorClass f) = functorClass (L.map f) := by
  change HomotopyCategory.mk ((uliftIhomIso.{u + 1, u + 2} A B).inv.app (op ⦋0⦌)
    (ULift.up (functionSpaceVertexEquiv A B f))) = _
  rw [uliftIhomIso_inv_app_vertex]

private theorem mapHo_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g := by
  change (SSet.hoFunctor.map (f ≫ g)).toFunctor = _
  rw [SSet.hoFunctor.map_comp]; rfl

private theorem uliftFunUp_map_pre {A B C : SSet.{u + 1}} [C.Quasicategory]
    (k : A ⟶ B) {g h : B ⟶ C} (α : functorClass g ⟶ functorClass h) :
    (uliftFunUp A C).map ((mapHomotopyCategory ((pre k).app C)).map α) =
      eqToHom (uliftFunUp_obj_functorClass (k ≫ g)) ≫
        (mapHomotopyCategory ((pre (L.map k)).app (L.obj C))).map
          (eqToHom (uliftFunUp_obj_functorClass g).symm ≫ (uliftFunUp B C).map α ≫
            eqToHom (uliftFunUp_obj_functorClass h)) ≫
        eqToHom (uliftFunUp_obj_functorClass (k ≫ h)).symm := by
  have hNat : L.map ((pre k).app C) ≫ (uliftIhomIso.{u + 1, u + 2} A C).inv =
      (uliftIhomIso.{u + 1, u + 2} B C).inv ≫ (pre (L.map k)).app (L.obj C) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact uliftIhomIso_pre_naturality k
  have hUp : mapHomotopyCategory ((pre k).app C) ⋙ homotopyCategoryULiftUp.{u + 2} _ =
      homotopyCategoryULiftUp.{u + 2} _ ⋙ mapHomotopyCategory (L.map ((pre k).app C)) := by
    have : ((ihom B).obj C).Quasicategory := quasicategory_ihom _ _
    refine CategoryTheory.Functor.ext (fun x ↦ by
      induction x using HomotopyCategory.rec with | mk x => rfl) (fun x y β ↦ ?_)
    induction x using HomotopyCategory.rec with | mk x =>
    induction y using HomotopyCategory.rec with | mk y =>
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom β
    simp only [Functor.comp_map, mapHomotopyCategory_map_homMk, homotopyCategoryULiftUp_map,
      eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  have hF : mapHomotopyCategory ((pre k).app C) ⋙ uliftFunUp A C =
      uliftFunUp B C ⋙ mapHomotopyCategory ((pre (L.map k)).app (L.obj C)) := by
    dsimp only [uliftFunUp]
    rw [← Functor.assoc, hUp, Functor.assoc, Functor.assoc, ← mapHo_comp, ← mapHo_comp, hNat]
  have hEq := Functor.congr_hom hF α
  dsimp only [Functor.comp_map] at hEq
  have hMapEq : ∀ {X Y X' Y' : ((ihom (L.obj B)).obj (L.obj C)).HomotopyCategory}
      (hx : X = X') (hy : Y = Y') (m : X ⟶ Y),
      (mapHomotopyCategory ((pre (L.map k)).app (L.obj C))).map (eqToHom hx.symm ≫ m ≫ eqToHom hy) =
        eqToHom (congrArg _ hx.symm) ≫
          (mapHomotopyCategory ((pre (L.map k)).app (L.obj C))).map m ≫
          eqToHom (congrArg _ hy) := by
    rintro X Y _ _ rfl rfl m; simp
  rw [hMapEq (uliftFunUp_obj_functorClass g) (uliftFunUp_obj_functorClass h) ((uliftFunUp B C).map α)]
  rw [hEq]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem uliftFunUp_map_post {A B C : SSet.{u + 1}} [B.Quasicategory] [C.Quasicategory]
    {f g : A ⟶ B} (h : B ⟶ C) (α : functorClass f ⟶ functorClass g) :
    (uliftFunUp A C).map ((mapHomotopyCategory ((ihom A).map h)).map α) =
      eqToHom (uliftFunUp_obj_functorClass (f ≫ h)) ≫
        (mapHomotopyCategory ((ihom (L.obj A)).map (L.map h))).map
          (eqToHom (uliftFunUp_obj_functorClass f).symm ≫ (uliftFunUp A B).map α ≫
            eqToHom (uliftFunUp_obj_functorClass g)) ≫
        eqToHom (uliftFunUp_obj_functorClass (g ≫ h)).symm := by
  have hNat : L.map ((ihom A).map h) ≫ (uliftIhomIso.{u + 1, u + 2} A C).inv =
      (uliftIhomIso.{u + 1, u + 2} A B).inv ≫ (ihom (L.obj A)).map (L.map h) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact uliftIhomIso_post_naturality h
  have hUp : mapHomotopyCategory ((ihom A).map h) ⋙ homotopyCategoryULiftUp.{u + 2} _ =
      homotopyCategoryULiftUp.{u + 2} _ ⋙ mapHomotopyCategory (L.map ((ihom A).map h)) := by
    have : ((ihom A).obj B).Quasicategory := quasicategory_ihom _ _
    refine CategoryTheory.Functor.ext (fun x ↦ by
      induction x using HomotopyCategory.rec with | mk x => rfl) (fun x y β ↦ ?_)
    induction x using HomotopyCategory.rec with | mk x =>
    induction y using HomotopyCategory.rec with | mk y =>
    obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom β
    simp only [Functor.comp_map, mapHomotopyCategory_map_homMk, homotopyCategoryULiftUp_map,
      eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  have hF : mapHomotopyCategory ((ihom A).map h) ⋙ uliftFunUp A C =
      uliftFunUp A B ⋙ mapHomotopyCategory ((ihom (L.obj A)).map (L.map h)) := by
    dsimp only [uliftFunUp]
    rw [← Functor.assoc, hUp, Functor.assoc, Functor.assoc, ← mapHo_comp, ← mapHo_comp, hNat]
  have hEq := Functor.congr_hom hF α
  dsimp only [Functor.comp_map] at hEq
  have hMapEq : ∀ {X Y X' Y' : ((ihom (L.obj A)).obj (L.obj B)).HomotopyCategory}
      (hx : X = X') (hy : Y = Y') (m : X ⟶ Y),
      (mapHomotopyCategory ((ihom (L.obj A)).map (L.map h))).map (eqToHom hx.symm ≫ m ≫ eqToHom hy) =
        eqToHom (congrArg _ hx.symm) ≫
          (mapHomotopyCategory ((ihom (L.obj A)).map (L.map h))).map m ≫
          eqToHom (congrArg _ hy) := by
    rintro X Y _ _ rfl rfl m; simp
  rw [hMapEq (uliftFunUp_obj_functorClass f) (uliftFunUp_obj_functorClass g) ((uliftFunUp A B).map α)]
  rw [hEq]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

local instance quasicategory_ulift_L (A : SSet.{u + 1}) [A.Quasicategory] :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj A).Quasicategory :=
  (quasicategory_ulift_iff A).2 inferInstance

/-- The action of `SSet.uliftFunctor` on 2-cells of `HoQCat`. -/
private def uliftTwoCell {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    {f g : A ⟶ B} (α : oneCell f ⟶ oneCell g) :
    oneCell (L.map f) ⟶ oneCell (L.map g) :=
  (twoCellEquiv (L.map f) (L.map g)).symm
    (eqToHom (uliftFunUp_obj_functorClass f).symm ≫
      (uliftFunUp A B).map (twoCellEquiv f g α) ≫
      eqToHom (uliftFunUp_obj_functorClass g))

private theorem uliftTwoCell_id {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) :
    uliftTwoCell (𝟙 (oneCell f)) = 𝟙 (oneCell (L.map f)) := by
  apply (twoCellEquiv (L.map f) (L.map f)).injective
  simp [uliftTwoCell]

private theorem uliftTwoCell_comp {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    {f g h : A ⟶ B} (α : oneCell f ⟶ oneCell g) (β : oneCell g ⟶ oneCell h) :
    uliftTwoCell (α ≫ β) = uliftTwoCell α ≫ uliftTwoCell β := by
  apply (twoCellEquiv (L.map f) (L.map h)).injective
  simp [uliftTwoCell, twoCellEquiv_comp]

private theorem uliftTwoCell_whiskerLeft {A B C : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (k : A ⟶ B) {g h : B ⟶ C} (α : oneCell g ⟶ oneCell h) :
    uliftTwoCell (f := k ≫ g) (g := k ≫ h) (oneCell k ◁ α) =
      oneCell (L.map k) ◁ uliftTwoCell α := by
  apply (twoCellEquiv (L.map k ≫ L.map g) (L.map k ≫ L.map h)).injective
  rw [twoCellEquiv_whiskerLeft]
  dsimp only [uliftTwoCell]
  change (twoCellEquiv (L.map (k ≫ g)) (L.map (k ≫ h)))
      ((twoCellEquiv (L.map (k ≫ g)) (L.map (k ≫ h))).symm _) =
    (mapHomotopyCategory ((pre (L.map k)).app (L.obj C))).map
      ((twoCellEquiv (L.map g) (L.map h)) ((twoCellEquiv (L.map g) (L.map h)).symm _))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, twoCellEquiv_whiskerLeft, uliftFunUp_map_pre]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem uliftTwoCell_whiskerRight {A B C : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {f g : A ⟶ B} (α : oneCell f ⟶ oneCell g) (h : B ⟶ C) :
    uliftTwoCell (f := f ≫ h) (g := g ≫ h) (α ▷ oneCell h) =
      uliftTwoCell α ▷ oneCell (L.map h) := by
  apply (twoCellEquiv (L.map f ≫ L.map h) (L.map g ≫ L.map h)).injective
  rw [twoCellEquiv_whiskerRight]
  dsimp only [uliftTwoCell]
  change (twoCellEquiv (L.map (f ≫ h)) (L.map (g ≫ h)))
      ((twoCellEquiv (L.map (f ≫ h)) (L.map (g ≫ h))).symm _) =
    (mapHomotopyCategory ((ihom (L.obj A)).map (L.map h))).map
      ((twoCellEquiv (L.map f) (L.map g)) ((twoCellEquiv (L.map f) (L.map g)).symm _))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, twoCellEquiv_whiskerRight, uliftFunUp_map_post]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private def uliftTwoCellIso {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    {f g : A ⟶ B} (e : oneCell f ≅ oneCell g) :
    oneCell (L.map f) ≅ oneCell (L.map g) :=
  { hom := uliftTwoCell e.hom
    inv := uliftTwoCell e.inv
    hom_inv_id := by rw [← uliftTwoCell_comp, e.hom_inv_id, uliftTwoCell_id]
    inv_hom_id := by rw [← uliftTwoCell_comp, e.inv_hom_id, uliftTwoCell_id] }

private theorem twoCellEquiv_uliftTwoCell {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    {f g : A ⟶ B} (α : oneCell f ⟶ oneCell g) :
    twoCellEquiv (L.map f) (L.map g) (uliftTwoCell α) =
      eqToHom (uliftFunUp_obj_functorClass f).symm ≫
        (uliftFunUp A B).map (twoCellEquiv f g α) ≫
        eqToHom (uliftFunUp_obj_functorClass g) := by
  dsimp only [uliftTwoCell]; rw [Equiv.apply_symm_apply]

private theorem conj_comp_eq {C : Type*} [Category C] {a b c a' b' c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') (f : a ⟶ b) (g : b ⟶ c) :
    (eqToHom ha.symm ≫ f ≫ eqToHom hb) ≫ (eqToHom hb.symm ≫ g ≫ eqToHom hc) =
      eqToHom ha.symm ≫ (f ≫ g) ≫ eqToHom hc := by
  subst ha hb hc; simp

private theorem conj_id_eq {C : Type*} [Category C] {a a' : C} (ha : a = a') :
    eqToHom ha.symm ≫ 𝟙 a ≫ eqToHom ha = 𝟙 a' := by
  subst ha; simp

private theorem action_eq_explicit {B : Type*} [Bicategory B] {S' X' Y' : B}
    {lX' : S' ⟶ X'} {rX' : X' ⟶ S'} (aX : lX' ⊣ rX')
    {lY' : S' ⟶ Y'} (h' : X' ⟶ Y') (γ' : lX' ≫ h' ≅ lY') :
    action aX h' γ' =
      (lX' ≫ rX') ◁ γ'.inv ≫ (α_ lX' rX' (lX' ≫ h')).hom ≫
        lX' ◁ (α_ rX' lX' h').inv ≫ lX' ◁ aX.counit ▷ h' ≫
        lX' ◁ (Bicategory.leftUnitor h').hom ≫ γ'.hom := by
  dsimp only [action]; bicategory

private def uliftBicategoryAdjunction {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    {l : A ⟶ B} {r : B ⟶ A} (adj : oneCell l ⊣ oneCell r) :
    oneCell (L.map l) ⊣ oneCell (L.map r) :=
  let uL : 𝟙 (HoQCat.of (L.obj A)) ⟶ oneCell (L.map l) ≫ oneCell (L.map r) :=
    uliftTwoCell (f := 𝟙 A) (g := l ≫ r) adj.unit
  let cL : oneCell (L.map r) ≫ oneCell (L.map l) ⟶ 𝟙 (HoQCat.of (L.obj B)) :=
    uliftTwoCell (f := r ≫ l) (g := 𝟙 B) adj.counit
  { unit := uL
    counit := cL
    left_triangle := by
      have h1 := uliftTwoCell_whiskerRight (f := 𝟙 A) (g := l ≫ r) adj.unit l
      have h2 := uliftTwoCell_whiskerLeft l (g := r ≫ l) (h := 𝟙 B) adj.counit
      have hOrig := congrArg (twoCellEquiv (𝟙 A ≫ l) (l ≫ 𝟙 B)) adj.left_triangle
      change twoCellEquiv (𝟙 A ≫ l) (l ≫ r ≫ l) (adj.unit ▷ oneCell l) ≫ 𝟙 _ ≫
          twoCellEquiv (l ≫ r ≫ l) (l ≫ 𝟙 B) (oneCell l ◁ adj.counit) = 𝟙 _ ≫ 𝟙 _ at hOrig
      rw [Category.id_comp (twoCellEquiv (l ≫ r ≫ l) (l ≫ 𝟙 B) _),
        Category.comp_id (𝟙 (functorClass (𝟙 A ≫ l)))] at hOrig
      apply (twoCellEquiv (L.map (𝟙 A ≫ l)) (L.map (l ≫ 𝟙 B))).injective
      change twoCellEquiv (L.map (𝟙 A ≫ l)) (L.map (l ≫ r ≫ l))
            (uliftTwoCell (f := 𝟙 A) (g := l ≫ r) adj.unit ▷ oneCell (L.map l)) ≫ 𝟙 _ ≫
          twoCellEquiv (L.map (l ≫ r ≫ l)) (L.map (l ≫ 𝟙 B))
            (oneCell (L.map l) ◁ uliftTwoCell (f := r ≫ l) (g := 𝟙 B) adj.counit) = 𝟙 _ ≫ 𝟙 _
      rw [Category.id_comp (twoCellEquiv (L.map (l ≫ r ≫ l)) (L.map (l ≫ 𝟙 B)) _),
        Category.comp_id (𝟙 (functorClass (L.map (𝟙 A ≫ l)))),
        ← h1, ← h2, twoCellEquiv_uliftTwoCell, twoCellEquiv_uliftTwoCell,
        conj_comp_eq (uliftFunUp_obj_functorClass (𝟙 A ≫ l))
          (uliftFunUp_obj_functorClass (l ≫ r ≫ l))
          (uliftFunUp_obj_functorClass (l ≫ 𝟙 B)),
        ← CategoryTheory.Functor.map_comp, hOrig, CategoryTheory.Functor.map_id,
        conj_id_eq (uliftFunUp_obj_functorClass (𝟙 A ≫ l))]
    right_triangle := by
      have h1 := uliftTwoCell_whiskerLeft r (g := 𝟙 A) (h := l ≫ r) adj.unit
      have h2 := uliftTwoCell_whiskerRight (f := r ≫ l) (g := 𝟙 B) adj.counit r
      have hOrig := congrArg (twoCellEquiv (r ≫ 𝟙 A) (𝟙 B ≫ r)) adj.right_triangle
      change twoCellEquiv (r ≫ 𝟙 A) (r ≫ l ≫ r) (oneCell r ◁ adj.unit) ≫ 𝟙 _ ≫
          twoCellEquiv (r ≫ l ≫ r) (𝟙 B ≫ r) (adj.counit ▷ oneCell r) = 𝟙 _ ≫ 𝟙 _ at hOrig
      rw [Category.id_comp (twoCellEquiv (r ≫ l ≫ r) (𝟙 B ≫ r) _),
        Category.comp_id (𝟙 (functorClass (r ≫ 𝟙 A)))] at hOrig
      apply (twoCellEquiv (L.map (r ≫ 𝟙 A)) (L.map (𝟙 B ≫ r))).injective
      change twoCellEquiv (L.map (r ≫ 𝟙 A)) (L.map (r ≫ l ≫ r))
            (oneCell (L.map r) ◁ uliftTwoCell (f := 𝟙 A) (g := l ≫ r) adj.unit) ≫ 𝟙 _ ≫
          twoCellEquiv (L.map (r ≫ l ≫ r)) (L.map (𝟙 B ≫ r))
            (uliftTwoCell (f := r ≫ l) (g := 𝟙 B) adj.counit ▷ oneCell (L.map r)) = 𝟙 _ ≫ 𝟙 _
      rw [Category.id_comp (twoCellEquiv (L.map (r ≫ l ≫ r)) (L.map (𝟙 B ≫ r)) _),
        Category.comp_id (𝟙 (functorClass (L.map (r ≫ 𝟙 A)))),
        ← h1, ← h2, twoCellEquiv_uliftTwoCell, twoCellEquiv_uliftTwoCell,
        conj_comp_eq (uliftFunUp_obj_functorClass (r ≫ 𝟙 A))
          (uliftFunUp_obj_functorClass (r ≫ l ≫ r))
          (uliftFunUp_obj_functorClass (𝟙 B ≫ r)),
        ← CategoryTheory.Functor.map_comp, hOrig, CategoryTheory.Functor.map_id,
        conj_id_eq (uliftFunUp_obj_functorClass (r ≫ 𝟙 A))] }

private theorem twoCellEquiv_action {S' X' Y' : SSet.{v}} [S'.Quasicategory] [X'.Quasicategory]
    [Y'.Quasicategory] {lX' : S' ⟶ X'} {rX' : X' ⟶ S'} (aX : oneCell lX' ⊣ oneCell rX')
    {lY' : S' ⟶ Y'} (h' : X' ⟶ Y') (γ' : oneCell lX' ≫ oneCell h' ≅ oneCell lY') :
    twoCellEquiv ((lX' ≫ rX') ≫ lY') lY'
        ((oneCell lX' ≫ oneCell rX') ◁ γ'.inv ≫
          (α_ (oneCell lX') (oneCell rX') (oneCell lX' ≫ oneCell h')).hom ≫
          oneCell lX' ◁ (α_ (oneCell rX') (oneCell lX') (oneCell h')).inv ≫
          oneCell lX' ◁ aX.counit ▷ oneCell h' ≫
          oneCell lX' ◁ (Bicategory.leftUnitor (oneCell h')).hom ≫ γ'.hom) =
      twoCellEquiv ((lX' ≫ rX') ≫ lY') ((lX' ≫ rX') ≫ lX' ≫ h')
          ((oneCell lX' ≫ oneCell rX') ◁ γ'.inv) ≫
      twoCellEquiv (lX' ≫ (rX' ≫ lX') ≫ h') (lX' ≫ 𝟙 X' ≫ h')
          (oneCell lX' ◁ aX.counit ▷ oneCell h') ≫
      twoCellEquiv (lX' ≫ h') lY' γ'.hom := by
  change twoCellEquiv ((lX' ≫ rX') ≫ lY') ((lX' ≫ rX') ≫ lX' ≫ h')
        ((oneCell lX' ≫ oneCell rX') ◁ γ'.inv) ≫
      𝟙 (functorClass ((lX' ≫ rX') ≫ lX' ≫ h')) ≫
      twoCellEquiv (lX' ≫ rX' ≫ lX' ≫ h') (lX' ≫ (rX' ≫ lX') ≫ h')
        (oneCell lX' ◁ (α_ (oneCell rX') (oneCell lX') (oneCell h')).inv) ≫
      twoCellEquiv (lX' ≫ (rX' ≫ lX') ≫ h') (lX' ≫ 𝟙 X' ≫ h')
        (oneCell lX' ◁ aX.counit ▷ oneCell h') ≫
      twoCellEquiv (lX' ≫ 𝟙 X' ≫ h') (lX' ≫ h')
        (oneCell lX' ◁ (Bicategory.leftUnitor (oneCell h')).hom) ≫
      twoCellEquiv (lX' ≫ h') lY' γ'.hom = _
  rw [twoCellEquiv_whiskerLeft lX' (g := rX' ≫ lX' ≫ h'),
    twoCellEquiv_whiskerLeft lX' (g := 𝟙 X' ≫ h'),
    twoCellEquiv_associator_inv, twoCellEquiv_leftUnitor, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  have hId {a b : ((ihom S').obj Y').HomotopyCategory} (m : a ⟶ b) : 𝟙 a ≫ m = m :=
    Category.id_comp m
  change _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
  rw [hId, hId, hId]

private theorem uliftTwoCell_comparison {S X Y : SSet.{u + 1}}
    [S.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    {lX : S ⟶ X} {rX : X ⟶ S} (adjX : oneCell lX ⊣ oneCell rX)
    {lY : S ⟶ Y} {rY : Y ⟶ S} (adjY : oneCell lY ⊣ oneCell rY)
    (h : X ⟶ Y) (γ : oneCell lX ≫ oneCell h ≅ oneCell lY) :
    (uliftTwoCell (A := S) (B := S) (f := lX ≫ rX) (g := lY ≫ rY)
        (comparison adjX adjY (oneCell h) γ) :
        oneCell (L.map lX) ≫ oneCell (L.map rX) ⟶ oneCell (L.map lY) ≫ oneCell (L.map rY)) =
      comparison (uliftBicategoryAdjunction adjX) (uliftBicategoryAdjunction adjY)
        (oneCell (L.map h)) (uliftTwoCellIso (f := lX ≫ h) (g := lY) γ) := by
  refine (eq_comparison_iff (uliftBicategoryAdjunction adjX) (uliftBicategoryAdjunction adjY)
    (oneCell (L.map h)) (uliftTwoCellIso (f := lX ≫ h) (g := lY) γ) _).2 ?_
  have hOrig := congrArg (twoCellEquiv ((lX ≫ rX) ≫ lY) lY)
    ((eq_comparison_iff adjX adjY (oneCell h) γ _).1 rfl)
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply, action_eq_explicit] at hOrig
  rw [Bicategory.Adjunction.homEquiv₂_symm_apply, action_eq_explicit]
  have hLHS1 : twoCellEquiv ((lX ≫ rX) ≫ lY) lY
        (comparison adjX adjY (oneCell h) γ ▷ oneCell lY ≫
          (Bicategory.associator (oneCell lY) (oneCell rY) (oneCell lY)).hom ≫
          oneCell lY ◁ adjY.counit ≫ (Bicategory.rightUnitor (oneCell lY)).hom) =
      twoCellEquiv ((lX ≫ rX) ≫ lY) ((lY ≫ rY) ≫ lY)
          (comparison adjX adjY (oneCell h) γ ▷ oneCell lY) ≫
        twoCellEquiv (lY ≫ rY ≫ lY) (lY ≫ 𝟙 Y) (oneCell lY ◁ adjY.counit) := by
    change twoCellEquiv ((lX ≫ rX) ≫ lY) (lY ≫ rY ≫ lY)
          (comparison adjX adjY (oneCell h) γ ▷ oneCell lY) ≫ 𝟙 _ ≫
      twoCellEquiv (lY ≫ rY ≫ lY) (lY ≫ 𝟙 Y) (oneCell lY ◁ adjY.counit) ≫ 𝟙 _ = _
    rw [Category.comp_id (twoCellEquiv (lY ≫ rY ≫ lY) (lY ≫ 𝟙 Y) _),
      Category.id_comp (twoCellEquiv (lY ≫ rY ≫ lY) (lY ≫ 𝟙 Y) _)]
    rfl
  rw [hLHS1, twoCellEquiv_action (aX := adjX) (h' := h) (γ' := γ)] at hOrig
  apply (twoCellEquiv (L.map ((lX ≫ rX) ≫ lY)) (L.map lY)).injective
  have hW1 := uliftTwoCell_whiskerRight (A := S) (B := S) (C := Y)
    (f := lX ≫ rX) (g := lY ≫ rY) (comparison adjX adjY (oneCell h) γ) lY
  have hW2 := uliftTwoCell_whiskerLeft (A := S) (B := Y) (C := Y) lY
    (g := rY ≫ lY) (h := 𝟙 Y) adjY.counit
  have h1 := uliftTwoCell_whiskerLeft (A := S) (B := S) (C := Y) (lX ≫ rX) γ.inv
  have h2 : uliftTwoCell (A := S) (B := Y) (f := lX ≫ (rX ≫ lX) ≫ h) (g := lX ≫ 𝟙 X ≫ h)
        (oneCell lX ◁ adjX.counit ▷ oneCell h) =
      oneCell (L.map lX) ◁ uliftTwoCell (A := X) (B := X) (f := rX ≫ lX) (g := 𝟙 X) adjX.counit ▷
        oneCell (L.map h) := by
    rw [uliftTwoCell_whiskerLeft (A := S) (B := X) (C := Y),
      uliftTwoCell_whiskerRight (A := X) (B := X) (C := Y)]
  have hLHS2 : twoCellEquiv (L.map ((lX ≫ rX) ≫ lY)) (L.map lY)
        (uliftTwoCell (A := S) (B := S) (f := lX ≫ rX) (g := lY ≫ rY)
            (comparison adjX adjY (oneCell h) γ) ▷ oneCell (L.map lY) ≫
          (Bicategory.associator (oneCell (L.map lY)) (oneCell (L.map rY))
            (oneCell (L.map lY))).hom ≫
          oneCell (L.map lY) ◁ (uliftBicategoryAdjunction adjY).counit ≫
          (Bicategory.rightUnitor (oneCell (L.map lY))).hom) =
      twoCellEquiv (L.map ((lX ≫ rX) ≫ lY)) (L.map ((lY ≫ rY) ≫ lY))
          (uliftTwoCell (A := S) (B := S) (f := lX ≫ rX) (g := lY ≫ rY)
            (comparison adjX adjY (oneCell h) γ) ▷ oneCell (L.map lY)) ≫
        twoCellEquiv (L.map (lY ≫ rY ≫ lY)) (L.map (lY ≫ 𝟙 Y))
          (oneCell (L.map lY) ◁ uliftTwoCell (A := Y) (B := Y) (f := rY ≫ lY) (g := 𝟙 Y)
            adjY.counit) := by
    change twoCellEquiv (L.map ((lX ≫ rX) ≫ lY)) (L.map (lY ≫ rY ≫ lY))
          (uliftTwoCell (A := S) (B := S) (f := lX ≫ rX) (g := lY ≫ rY)
            (comparison adjX adjY (oneCell h) γ) ▷ oneCell (L.map lY)) ≫ 𝟙 _ ≫
      twoCellEquiv (L.map (lY ≫ rY ≫ lY)) (L.map (lY ≫ 𝟙 Y))
          (oneCell (L.map lY) ◁ uliftTwoCell (A := Y) (B := Y) (f := rY ≫ lY) (g := 𝟙 Y)
            adjY.counit) ≫ 𝟙 _ = _
    rw [Category.comp_id (twoCellEquiv (L.map (lY ≫ rY ≫ lY)) (L.map (lY ≫ 𝟙 Y)) _),
      Category.id_comp (twoCellEquiv (L.map (lY ≫ rY ≫ lY)) (L.map (lY ≫ 𝟙 Y)) _)]
    rfl
  have hRHS2 := twoCellEquiv_action (S' := L.obj S) (X' := L.obj X) (Y' := L.obj Y)
    (lX' := L.map lX) (rX' := L.map rX) (aX := uliftBicategoryAdjunction adjX)
    (lY' := L.map lY) (h' := L.map h) (γ' := uliftTwoCellIso (f := lX ≫ h) (g := lY) γ)
  rw [hLHS2]
  change _ = twoCellEquiv ((L.map lX ≫ L.map rX) ≫ L.map lY) (L.map lY) _
  rw [hRHS2]
  change twoCellEquiv (L.map ((lX ≫ rX) ≫ lY)) (L.map ((lY ≫ rY) ≫ lY))
        (uliftTwoCell (A := S) (B := S) (f := lX ≫ rX) (g := lY ≫ rY)
          (comparison adjX adjY (oneCell h) γ) ▷ oneCell (L.map lY)) ≫
      twoCellEquiv (L.map (lY ≫ rY ≫ lY)) (L.map (lY ≫ 𝟙 Y))
        (oneCell (L.map lY) ◁ uliftTwoCell (A := Y) (B := Y) (f := rY ≫ lY) (g := 𝟙 Y)
          adjY.counit) =
    twoCellEquiv (L.map ((lX ≫ rX) ≫ lY)) (L.map ((lX ≫ rX) ≫ lX ≫ h))
        (oneCell (L.map (lX ≫ rX)) ◁ uliftTwoCell γ.inv) ≫
    twoCellEquiv (L.map (lX ≫ (rX ≫ lX) ≫ h)) (L.map (lX ≫ 𝟙 X ≫ h))
        (oneCell (L.map lX) ◁ uliftTwoCell (A := X) (B := X) (f := rX ≫ lX) (g := 𝟙 X)
          adjX.counit ▷ oneCell (L.map h)) ≫
    twoCellEquiv (L.map (lX ≫ h)) (L.map lY) (uliftTwoCell γ.hom)
  rw [← hW1, ← hW2, ← h1, ← h2, twoCellEquiv_uliftTwoCell, twoCellEquiv_uliftTwoCell,
    twoCellEquiv_uliftTwoCell, twoCellEquiv_uliftTwoCell, twoCellEquiv_uliftTwoCell,
    conj_comp_eq (uliftFunUp_obj_functorClass ((lX ≫ rX) ≫ lY))
      (uliftFunUp_obj_functorClass (lY ≫ rY ≫ lY))
      (uliftFunUp_obj_functorClass lY),
    conj_comp_eq (uliftFunUp_obj_functorClass (lX ≫ (rX ≫ lX) ≫ h))
      (uliftFunUp_obj_functorClass (lX ≫ h))
      (uliftFunUp_obj_functorClass lY),
    conj_comp_eq (uliftFunUp_obj_functorClass ((lX ≫ rX) ≫ lY))
      (uliftFunUp_obj_functorClass ((lX ≫ rX) ≫ lX ≫ h))
      (uliftFunUp_obj_functorClass lY),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, hOrig]
  rfl

end ULiftHoQCat

/-! ### Section 2: Cartesian edge cancellation over `Δ[2]` and coCartesian 2-out-of-3 -/

section SimplicialFibrationTools

private abbrev twoSimplexVertex (i : Fin 3) : (Δ[0] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private abbrev twoSimplexFiber {M : SSet.{u}} (f : M ⟶ (Δ[2] : SSet.{u})) (i : Fin 3) : SSet.{u} :=
  pullback f (twoSimplexVertex i)

private abbrev twoSimplexFiberIncl {M : SSet.{u}} (f : M ⟶ (Δ[2] : SSet.{u})) (i : Fin 3) :
    twoSimplexFiber f i ⟶ M :=
  pullback.fst f (twoSimplexVertex i)

private def baseZeroZeroZeroTwo : (Δ[3] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) :=
  stdSimplex.σ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3)

private theorem twoSimplex_edge_eq_δ1 {e : (Δ[1] : SSet.{u}) ⟶ (Δ[2] : SSet.{u})}
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ e = twoSimplexVertex 0)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ e = twoSimplexVertex 2) :
    e = stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  fin_cases k
  · have := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv u)) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at this
    exact this
  · have := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv u)) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at this
    exact this

private theorem twoSimplex_two_eq_σ0_δ1 {τ : (Δ[2] : SSet.{u}) ⟶ (Δ[2] : SSet.{u})}
    (h2 : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)))
    (h0 : stdSimplex.δ (0 : Fin 3) ≫ τ = stdSimplex.δ (1 : Fin 3)) :
    τ = stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  fin_cases k
  · have h := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ u))) h2
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
    exact h
  · have h := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u))) h2
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
    exact h
  · have h := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u))) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
    exact h

/-- **Injectivity of postcomposition with a Cartesian edge over `0 → 2` in `Δ[2]`.** -/
private theorem injective_postcomp_cartesianEdge_twoSimplex {M : SSet.{u}}
    (f : M ⟶ (Δ[2] : SSet.{u})) [InnerFibration f]
    {x : (twoSimplexFiber f 0) _⦋0⦌} {y : (twoSimplexFiber f 2) _⦋0⦌}
    (e : M.Edge ((twoSimplexFiberIncl f 0).app (op ⦋0⦌) x)
      ((twoSimplexFiberIncl f 2).app (op ⦋0⦌) y))
    (he : IsCartesianEdge f (SSet.yonedaEquiv.symm e.edge))
    (z : (twoSimplexFiber f 0) _⦋0⦌) :
    Function.Injective (fun α : HomotopyCategory.mk z ⟶ HomotopyCategory.mk x ↦
      (mapHomotopyCategory (twoSimplexFiberIncl f 0)).map α ≫ HomotopyCategory.homMk e) := by
  let : M.Quasicategory := quasicategory_of_innerFibration f
  let : (twoSimplexFiber f 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd f (twoSimplexVertex 0))
  let i0 := twoSimplexFiberIncl f 0
  let i2 := twoSimplexFiberIncl f 2
  have hi0_proj : i0 ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
    change pullback.fst f (twoSimplexVertex 0) ≫ f = _
    rw [pullback.condition, SSet.comp_const]
  have hi2_proj : i2 ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
    change pullback.fst f (twoSimplexVertex 2) ≫ f = _
    rw [pullback.condition, SSet.comp_const]
  have edge_proj {a : (twoSimplexFiber f 0) _⦋0⦌} {b : (twoSimplexFiber f 2) _⦋0⦌}
      (w : M.Edge (i0.app (op ⦋0⦌) a) (i2.app (op ⦋0⦌) b)) :
      SSet.yonedaEquiv.symm w.edge ≫ f = stdSimplex.δ (1 : Fin 3) := by
    apply twoSimplex_edge_eq_δ1
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      have hsrc := congrArg (f.app (op ⦋0⦌)) w.src_eq
      change f.app (op ⦋0⦌) (M.δ 1 w.edge) = f.app (op ⦋0⦌) (i0.app (op ⦋0⦌) a) at hsrc
      have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op) w.edge
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hi0_proj (op ⦋0⦌)) a
      exact hnat.symm.trans (hsrc.trans h0)
    · apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      have htgt := congrArg (f.app (op ⦋0⦌)) w.tgt_eq
      change f.app (op ⦋0⦌) (M.δ 0 w.edge) = f.app (op ⦋0⦌) (i2.app (op ⦋0⦌) b) at htgt
      have hnat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op) w.edge
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hi2_proj (op ⦋0⦌)) b
      exact hnat.symm.trans (htgt.trans h2)
  have heProj : SSet.yonedaEquiv.symm e.edge ≫ f = stdSimplex.δ (1 : Fin 3) := edge_proj e
  intro α₁ α₂ hEq
  obtain ⟨u, rfl⟩ := homMk_surjective α₁
  obtain ⟨v, rfl⟩ := homMk_surjective α₂
  dsimp only at hEq
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hEq
  obtain ⟨w, hw⟩ := homMk_surjective
    (HomotopyCategory.homMk (u.map i0) ≫ HomotopyCategory.homMk e)
  obtain ⟨tu⟩ := exists_compStruct_of_homMk_comp_eq hw.symm
  obtain ⟨tv⟩ := exists_compStruct_of_homMk_comp_eq (hEq.symm.trans hw.symm)
  let faces : ∀ j : Fin 4, j ≠ Fin.last 3 → ((Δ[2] : SSet.{u}) ⟶ M) :=
    fun j _ ↦ if j = 0 then compStructMap tv
      else if j = 1 then compStructMap tu
      else compStructMap (Edge.CompStruct.idComp w)
  have hCompat : horn.IsCompatible faces := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b
    all_goals try contradiction
    · change stdSimplex.δ (0 : Fin 3) ≫ compStructMap tv =
        stdSimplex.δ (0 : Fin 3) ≫ compStructMap tu
      rw [compStructMap_δ₀, compStructMap_δ₀]
    · change stdSimplex.δ (1 : Fin 3) ≫ compStructMap tv =
        stdSimplex.δ (0 : Fin 3) ≫ compStructMap (Edge.CompStruct.idComp w)
      rw [compStructMap_δ₁, compStructMap_δ₀]
    · change stdSimplex.δ (1 : Fin 3) ≫ compStructMap tu =
        stdSimplex.δ (1 : Fin 3) ≫ compStructMap (Edge.CompStruct.idComp w)
      rw [compStructMap_δ₁, compStructMap_δ₁]
  let d : (Λ[3, Fin.last 3] : SSet.{u}) ⟶ M := hCompat.desc
  have hProjFace (j : Fin 4) (hj : j ≠ Fin.last 3) :
      faces j hj ≫ f = stdSimplex.δ j ≫ baseZeroZeroZeroTwo := by
    have hBase (k : Fin 4) (hk : k ≠ Fin.last 3) :
        stdSimplex.δ k ≫ baseZeroZeroZeroTwo =
          stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ ?_
      fin_cases k <;> fin_cases t <;> first | contradiction | rfl
    rw [hBase j hj]
    fin_cases j
    · change compStructMap tv ≫ f = _
      apply twoSimplex_two_eq_σ0_δ1
      · rw [← Category.assoc, compStructMap_δ₂, yonedaEquiv_symm_edge_map, Category.assoc,
          hi0_proj, SSet.comp_const]
      · rw [← Category.assoc, compStructMap_δ₀]; exact heProj
    · change compStructMap tu ≫ f = _
      apply twoSimplex_two_eq_σ0_δ1
      · rw [← Category.assoc, compStructMap_δ₂, yonedaEquiv_symm_edge_map, Category.assoc,
          hi0_proj, SSet.comp_const]
      · rw [← Category.assoc, compStructMap_δ₀]; exact heProj
    · change compStructMap (Edge.CompStruct.idComp w) ≫ f = _
      apply twoSimplex_two_eq_σ0_δ1
      · rw [← Category.assoc, compStructMap_δ₂]
        have hid : SSet.yonedaEquiv.symm (Edge.id (i0.app (op ⦋0⦌) z)).edge =
            SSet.yonedaEquiv.symm (Edge.id z).edge ≫ i0 := by
          rw [edge_id_map_edge i0 z, yonedaEquiv_symm_edge_map]
        rw [hid, Category.assoc, hi0_proj, SSet.comp_const]
      · rw [← Category.assoc, compStructMap_δ₀]; exact edge_proj w
    · contradiction
  have hSq : CommSq d (horn 3 (Fin.last 3)).ι f baseZeroZeroZeroTwo := ⟨by
    apply horn.hom_ext
    intro j hj
    rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    rw [← Category.assoc, hCompat.ι_desc j hj, ← Category.assoc, horn.ι_ι, hProjFace j hj]⟩
  have hLast : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge 1 ≫ d =
      SSet.yonedaEquiv.symm e.edge := by
    have hFact : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} 1 =
        stdSimplex.δ (0 : Fin 3) ≫ horn.ι (Fin.last 3) 0 (by decide) := by
      apply (cancel_mono (horn 3 (Fin.last 3)).ι).1
      rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion,
        Category.assoc, horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    rw [hFact, Category.assoc, hCompat.ι_desc 0 (by decide)]
    exact compStructMap_δ₀ tv
  obtain ⟨L⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn f _).1 he 1 hSq hLast).exists_lift
  have hFace (j : Fin 4) (hj : j ≠ Fin.last 3) : stdSimplex.δ j ≫ L.l = faces j hj := by
    rw [← horn.ι_ι (Fin.last 3) j hj, Category.assoc, L.fac_left]
    exact hCompat.ι_desc j hj
  let σ₃ : (Δ[2] : SSet.{u}) ⟶ M := stdSimplex.δ (3 : Fin 4) ≫ L.l
  have hσ₃_proj : σ₃ ≫ f = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
    dsimp only [σ₃]
    rw [Category.assoc, L.fac_right]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  let σ₃F : (Δ[2] : SSet.{u}) ⟶ twoSimplexFiber f 0 :=
    pullback.lift σ₃ (stdSimplex.isTerminalObj₀.from _) (by rw [hσ₃_proj, SSet.comp_const])
  have hδ₂ : (twoSimplexFiber f 0).δ 2 (SSet.yonedaEquiv σ₃F) = (Edge.id z).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have hSimp : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₃]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 2 (by decide)]
      change stdSimplex.δ (2 : Fin 3) ≫ compStructMap (Edge.CompStruct.idComp w) = _
      rw [compStructMap_δ₂, edge_id_map_edge i0 z, yonedaEquiv_symm_edge_map]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hδ₀ : (twoSimplexFiber f 0).δ 0 (SSet.yonedaEquiv σ₃F) = v.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have hSimp : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₃]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 0 (by decide)]
      change stdSimplex.δ (2 : Fin 3) ≫ compStructMap tv = _
      rw [compStructMap_δ₂, yonedaEquiv_symm_edge_map]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hδ₁ : (twoSimplexFiber f 0).δ 1 (SSet.yonedaEquiv σ₃F) = u.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have hSimp : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) := by
        apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      dsimp only [σ₃]
      rw [← Category.assoc, hSimp, Category.assoc, hFace 1 (by decide)]
      change stdSimplex.δ (2 : Fin 3) ≫ compStructMap tu = _
      rw [compStructMap_δ₂, yonedaEquiv_symm_edge_map]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hComp : Edge.CompStruct (Edge.id z) v u := ⟨SSet.yonedaEquiv σ₃F, hδ₂, hδ₀, hδ₁⟩
  have h1 := HomotopyCategory.homMk_comp_homMk hComp
  rw [HomotopyCategory.homMk_id, Category.id_comp] at h1
  exact h1.symm

private theorem opIso_two_δ (i : Fin 3) :
    stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋2⦌).inv =
      (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ i.rev) := by
  apply (cancel_mono (stdSimplex.opIso ⦋2⦌).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ by fin_cases i <;> fin_cases k <;> rfl

/-- **2-out-of-3 for coCartesian edges (HTT Proposition 2.4.1.7, dual).** -/
private theorem isCocartesianEdge_last_iff_long {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (h2 : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ σ)) :
    IsCocartesianEdge p (stdSimplex.δ (0 : Fin 3) ≫ σ) ↔
      IsCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := by
    rw [isCartesianFibration_iff_shared, ←
      LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations,
      ← isCocartesianFibration_iff_shared]
    exact hp
  let σOp : (Δ[2] : SSet.{u}) ⟶ X.op := (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ
  have hFace (i : Fin 3) :
      stdSimplex.δ i ≫ σOp = opEdgeMap (stdSimplex.δ i.rev ≫ σ) := by
    dsimp only [σOp, opEdgeMap]
    rw [SSet.opFunctor.map_comp, ← Category.assoc, opIso_two_δ i, Category.assoc]
  have hConv (e : (Δ[1] : SSet.{u}) ⟶ X) :
      IsCocartesianEdge p e ↔ IsCartesianEdge (SSet.opFunctor.map p) (opEdgeMap e) := by
    rw [isCocartesianEdge_iff_shared, isCartesianEdge_iff_shared,
      LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
  have h0Op : IsCartesianEdge (SSet.opFunctor.map p) (stdSimplex.δ (0 : Fin 3) ≫ σOp) := by
    rw [hFace 0]
    exact (hConv _).1 h2
  have h := hpOp.isCartesianEdge_first_iff_long σOp h0Op
  rw [hFace 2, hFace 1] at h
  exact (hConv _).trans (h.trans (hConv _).symm)

private theorem yonedaEquiv_symm_opEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    SSet.yonedaEquiv.symm (opEdge e).edge =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, opEdge_edge, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hInv : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  symm
  change (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌)
    (SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋1⦌).inv)) = e.edge
  rw [hInv]
  exact Equiv.apply_symm_apply SSet.yonedaEquiv e.edge

/-- Naturality square of a right cylinder `G` along any edge `α` of `(ihom K).obj D` in the
exponential correspondence `Z_M ⟶ Δ[1]`. -/
private theorem rightCylinder_naturality_in_exp {K C D : SSet.{u}}
    (M : IntervalCorrespondence C D) [IsIso M.source] [IsIso M.target]
    [InnerFibration M.projection] {g : D ⟶ C}
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    {f₁ f₂ : K ⟶ D}
    (α : Edge (functionSpaceVertexEquiv K D f₁) (functionSpaceVertexEquiv K D f₂)) :
    let ZM := pullback ((ihom K).map M.projection) (curry (snd K (Δ[1] : SSet.{u})))
    let πM : ZM ⟶ (Δ[1] : SSet.{u}) := pullback.snd _ _
    let liftCyl (f : K ⟶ D) : (Δ[1] : SSet.{u}) ⟶ ZM :=
      pullback.lift (curry ((f ▷ Δ[1]) ≫ G.hom)) (𝟙 Δ[1]) (by
        rw [← curry_natural_right, Category.assoc, G.over, whiskerRight_snd, Category.id_comp])
    let i0 : (ihom K).obj C ⟶ ZM :=
      pullback.lift ((ihom K).map M.sourceInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (by
          have hSrcProj : M.sourceInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
            dsimp [IntervalCorrespondence.sourceInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom K).map M.sourceInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hSrcProj, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    let i1 : (ihom K).obj D ⟶ ZM :=
      pullback.lift ((ihom K).map M.targetInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (by
          have hTgtProj : M.targetInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
            dsimp [IntervalCorrespondence.targetInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom K).map M.targetInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hTgtProj, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    have : ZM.Quasicategory := quasicategory_of_innerFibration πM
    let eCyl (f : K ⟶ D) :
        ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C (f ≫ g)))
          (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f)) :=
      { edge := SSet.yonedaEquiv (liftCyl f)
        src_eq := by
          change ZM.δ 1 (SSet.yonedaEquiv (liftCyl f)) = _
          apply SSet.yonedaEquiv.symm.injective
          rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, SSet.yonedaEquiv_symm_zero,
              ← SSet.const_comp, Category.assoc, pullback.lift_fst]
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
            have h0 : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ (f ▷ Δ[1]) ≫ G.hom =
                fst K Δ[0] ≫ f ≫ g ≫ M.sourceInclusion := by
              have hF : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ (f ▷ Δ[1]) =
                  fst K Δ[0] ≫ f ≫ IntervalCorrespondence.intervalFace D 0 := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [IntervalCorrespondence.intervalFace]
                · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const,
                    SSet.comp_const]
              rw [← Category.assoc, hF, Category.assoc, Category.assoc, G.atSource]
            rw [h0]
            have hV : uncurry (SSet.const (functionSpaceVertexEquiv K C (f ≫ g))) =
                fst K Δ[0] ≫ (f ≫ g) := by
              rw [← SSet.yonedaEquiv_symm_zero]
              exact uncurry_functionSpaceVertexEquiv (f ≫ g)
            rw [hV, Category.assoc, Category.assoc]
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
              ← SSet.const_comp, Category.assoc, pullback.lift_snd, SSet.comp_const,
              stdSimplex.δ_one_eq_const]
        tgt_eq := by
          change ZM.δ 0 (SSet.yonedaEquiv (liftCyl f)) = _
          apply SSet.yonedaEquiv.symm.injective
          rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, SSet.yonedaEquiv_symm_zero,
              ← SSet.const_comp, Category.assoc, pullback.lift_fst]
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
            have h1 : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (f ▷ Δ[1]) ≫ G.hom =
                fst K Δ[0] ≫ f ≫ M.targetInclusion := by
              have hF : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ (f ▷ Δ[1]) =
                  fst K Δ[0] ≫ f ≫ IntervalCorrespondence.intervalFace D 1 := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [IntervalCorrespondence.intervalFace]
                · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const,
                    SSet.comp_const]
              rw [← Category.assoc, hF, Category.assoc, Category.assoc, G.atTarget]
            rw [h1]
            have hV : uncurry (SSet.const (functionSpaceVertexEquiv K D f)) = fst K Δ[0] ≫ f := by
              rw [← SSet.yonedaEquiv_symm_zero]
              exact uncurry_functionSpaceVertexEquiv f
            rw [hV, Category.assoc]
          · rw [Category.assoc, pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
              ← SSet.const_comp, Category.assoc, pullback.lift_snd, SSet.comp_const,
              stdSimplex.δ_zero_eq_const] }
    (mapHomotopyCategory i0).map (HomotopyCategory.homMk (α.map ((ihom K).map g))) ≫
        HomotopyCategory.homMk (eCyl f₂) =
      HomotopyCategory.homMk (eCyl f₁) ≫ (mapHomotopyCategory i1).map (HomotopyCategory.homMk α) := by
  intro ZM πM liftCyl i0 i1 _ eCyl
  let H : K ⊗ ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶ M.total :=
    (α_ K (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
      (uncurry (SSet.yonedaEquiv.symm α.edge) ▷ (Δ[1] : SSet.{u})) ≫ G.hom
  let sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ ZM :=
    pullback.lift (curry H) (snd Δ[1] Δ[1]) (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry]
      dsimp only [H]
      rw [Category.assoc, Category.assoc, G.over, whiskerRight_snd]
      simp)
  let σL : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let σU : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  have hdiag : stdSimplex.δ (1 : Fin 3) ≫ σL = stdSimplex.δ (1 : Fin 3) ≫ σU := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
      apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
      apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  have hL2 : stdSimplex.δ (2 : Fin 3) ≫ σL ≫ sq =
      SSet.yonedaEquiv.symm (α.map ((ihom K).map g)).edge ≫ i0 := by
    have hFace : stdSimplex.δ (2 : Fin 3) ≫ σL =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    apply pullback.hom_ext
    · rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), hFace, Category.assoc, pullback.lift_fst,
        Category.assoc, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
      dsimp only [H]
      have h1 : (K ◁ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
          (α_ K Δ[1] Δ[1]).inv ≫ (uncurry (SSet.yonedaEquiv.symm α.edge) ▷ Δ[1]) =
          uncurry (SSet.yonedaEquiv.symm α.edge) ≫ IntervalCorrespondence.intervalFace D 0 := by
        apply CartesianMonoidalCategory.hom_ext
        · have hId : (K ◁ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫
              (α_ K Δ[1] Δ[1]).inv ≫ fst (K ⊗ Δ[1]) Δ[1] = 𝟙 (K ⊗ Δ[1]) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalFace, lift_fst,
            Category.comp_id]
          rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), hId, Category.id_comp]
        · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
      rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), h1, Category.assoc,
        G.atSource]
      have hMap : SSet.yonedaEquiv.symm (α.map ((ihom K).map g)).edge =
          SSet.yonedaEquiv.symm α.edge ≫ (ihom K).map g := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hMap, uncurry_natural_right, Category.assoc]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc, hFace, lift_snd,
        Category.assoc, pullback.lift_snd, SSet.comp_const]
  have hL0 : stdSimplex.δ (0 : Fin 3) ≫ σL ≫ sq = liftCyl f₂ := by
    have hFace : stdSimplex.δ (0 : Fin 3) ≫ σL =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    apply pullback.hom_ext
    · rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), hFace, Category.assoc, pullback.lift_fst,
        pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
      dsimp only [H]
      have hF2 : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
          (α_ K Δ[1] Δ[1]).inv ≫ (uncurry (SSet.yonedaEquiv.symm α.edge) ▷ Δ[1]) = f₂ ▷ Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst]
          have hA : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
              (α_ K Δ[1] Δ[1]).inv ≫ fst (K ⊗ Δ[1]) Δ[1] =
              (K ◁ (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2))) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), hA,
            ← uncurry_natural_left]
          have hEnd : (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) ≫
              SSet.yonedaEquiv.symm α.edge =
              stdSimplex.isTerminalObj₀.from Δ[1] ≫
                SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K D f₂) := by
            rw [Category.assoc]; congr 1
            apply SSet.yonedaEquiv.injective
            rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact α.tgt_eq
          rw [hEnd, uncurry_natural_left, uncurry_functionSpaceVertexEquiv]
          simp
        · simp
      rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), hF2]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc, hFace, lift_snd,
        pullback.lift_snd]
  have hU2 : stdSimplex.δ (2 : Fin 3) ≫ σU ≫ sq = liftCyl f₁ := by
    have hFace : stdSimplex.δ (2 : Fin 3) ≫ σU =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    apply pullback.hom_ext
    · rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), hFace, Category.assoc, pullback.lift_fst,
        pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
      dsimp only [H]
      have hF1 : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
          (α_ K Δ[1] Δ[1]).inv ≫ (uncurry (SSet.yonedaEquiv.symm α.edge) ▷ Δ[1]) = f₁ ▷ Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst]
          have hA : (K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫
              (α_ K Δ[1] Δ[1]).inv ≫ fst (K ⊗ Δ[1]) Δ[1] =
              (K ◁ (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2))) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), hA,
            ← uncurry_natural_left]
          have hEnd : (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2)) ≫
              SSet.yonedaEquiv.symm α.edge =
              stdSimplex.isTerminalObj₀.from Δ[1] ≫
                SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K D f₁) := by
            rw [Category.assoc]; congr 1
            apply SSet.yonedaEquiv.injective
            rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact α.src_eq
          rw [hEnd, uncurry_natural_left, uncurry_functionSpaceVertexEquiv]
          simp
        · simp
      rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), hF1]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc, hFace, lift_snd,
        pullback.lift_snd]
  have hU0 : stdSimplex.δ (0 : Fin 3) ≫ σU ≫ sq = SSet.yonedaEquiv.symm α.edge ≫ i1 := by
    have hFace : stdSimplex.δ (0 : Fin 3) ≫ σU =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    apply pullback.hom_ext
    · rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), hFace, Category.assoc, pullback.lift_fst,
        Category.assoc, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
      dsimp only [H]
      have h1 : (K ◁ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
          (α_ K Δ[1] Δ[1]).inv ≫ (uncurry (SSet.yonedaEquiv.symm α.edge) ▷ Δ[1]) =
          uncurry (SSet.yonedaEquiv.symm α.edge) ≫ IntervalCorrespondence.intervalFace D 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · have hId : (K ◁ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) ≫
              (α_ K Δ[1] Δ[1]).inv ≫ fst (K ⊗ Δ[1]) Δ[1] = 𝟙 (K ⊗ Δ[1]) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalFace, lift_fst,
            Category.comp_id]
          rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), hId, Category.id_comp]
        · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
      rw [← Category.assoc ((α_ K Δ[1] Δ[1]).inv), ← Category.assoc (K ◁ _), h1, Category.assoc,
        G.atTarget]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, ← Category.assoc, hFace, lift_snd,
        Category.assoc, pullback.lift_snd, SSet.comp_const]
  let diag : ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C (f₁ ≫ g)))
      (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₂)) :=
    { edge := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL ≫ sq)
      src_eq := by
        change ZM.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL ≫ sq)) = _
        have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h0, Category.assoc, hL2,
          ← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply]
        exact congrArg (i0.app (op ⦋0⦌)) (α.map ((ihom K).map g)).src_eq
      tgt_eq := by
        change ZM.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL ≫ sq)) = _
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h1, Category.assoc, hL0,
          stdSimplex.yonedaEquiv_δ_comp]
        exact (eCyl f₂).tgt_eq }
  have hLower : Edge.CompStruct ((α.map ((ihom K).map g)).map i0) (eCyl f₂) diag := by
    refine ⟨SSet.yonedaEquiv (σL ≫ sq), ?_, ?_, ?_⟩
    · change ZM.δ 2 (SSet.yonedaEquiv (σL ≫ sq)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, hL2, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    · change ZM.δ 0 (SSet.yonedaEquiv (σL ≫ sq)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, hL0]; rfl
    · change ZM.δ 1 (SSet.yonedaEquiv (σL ≫ sq)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
  have hUpper : Edge.CompStruct (eCyl f₁) (α.map i1) diag := by
    refine ⟨SSet.yonedaEquiv (σU ≫ sq), ?_, ?_, ?_⟩
    · change ZM.δ 2 (SSet.yonedaEquiv (σU ≫ sq)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, hU2]; rfl
    · change ZM.δ 0 (SSet.yonedaEquiv (σU ≫ sq)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, hU0, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    · change ZM.δ 1 (SSet.yonedaEquiv (σU ≫ sq)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hdiag, Category.assoc]; rfl
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    HomotopyCategory.homMk_comp_homMk hLower, HomotopyCategory.homMk_comp_homMk hUpper]

end SimplicialFibrationTools

/-! ### Section 3: The 2-simplex of `RTopᵒᵖ` induced by an edge of `RTop_{/𝒮}` -/

section OverSpacesEdgeTwoSimplex

/-- The 2-simplex `Δ[2] ⟶ RTop` corresponding to an edge `e : Edge v w` of `RTop_{/𝒮}`,
with vertices `0 = proj v`, `1 = proj w`, `2 = 𝒮`. -/
private def overSpacesEdgeTwoSimplex {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
    (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[1] (SSet.yonedaEquiv.symm e.edge)).val

private theorem overSpacesEdgeTwoSimplex_δ2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (2 : Fin 3) ≫ overSpacesEdgeTwoSimplex e =
      SSet.yonedaEquiv.symm (e.map rTopOverSpacesProjection.{u}).edge := by
  dsimp only [overSpacesEdgeTwoSimplex]
  rw [← Category.assoc]
  have hInl : stdSimplex.δ (2 : Fin 3) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
  rw [hInl]
  change simplicialJoinInl Δ[1] Δ[0] ≫
    (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[1] (SSet.yonedaEquiv.symm e.edge)).val = _
  rw [← simplicialOvercategoryProjection_homEquiv spacesRTopPoint.{u} (SSet.yonedaEquiv.symm e.edge)]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl

private theorem join_stdSimplex_δ_comp {i : Fin 2} :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom =
      stdSimplex.δ i.castSucc := by
  have hInl0 : stdSimplex.δ (1 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  have hInr0 : stdSimplex.δ (0 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  have h0 : stdSimplex.δ (1 : Fin 2) ≫
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ i.castSucc := by
    rw [← Category.assoc, ← Category.assoc, hInl0,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases i <;> fin_cases k <;> rfl
  have h1 : stdSimplex.δ (0 : Fin 2) ≫
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ i.castSucc := by
    rw [← Category.assoc, ← Category.assoc, hInr0,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ by fin_cases i <;> fin_cases k <;> rfl
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  fin_cases k
  · have := congrArg (fun f ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h0
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at this
    exact this
  · have := congrArg (fun f ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h1
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at this
    exact this

private theorem overSpacesEdgeTwoSimplex_δ1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (1 : Fin 3) ≫ overSpacesEdgeTwoSimplex e = overSpacesVertexEdge v := by
  dsimp only [overSpacesEdgeTwoSimplex, overSpacesVertexEdge]
  have hNat := simplicialOvercategoryHomEquiv_naturality spacesRTopPoint.{u}
    (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
  have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.src_eq
  rw [hSrc] at hNat
  have hNat' : (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[0] (SSet.const v)).val =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[1] (SSet.yonedaEquiv.symm e.edge)).val := hNat
  rw [hNat', ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  exact (join_stdSimplex_δ_comp (i := (1 : Fin 2))).symm

private theorem overSpacesEdgeTwoSimplex_δ0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (0 : Fin 3) ≫ overSpacesEdgeTwoSimplex e = overSpacesVertexEdge w := by
  dsimp only [overSpacesEdgeTwoSimplex, overSpacesVertexEdge]
  have hNat := simplicialOvercategoryHomEquiv_naturality spacesRTopPoint.{u}
    (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm e.edge)
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const w := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact e.tgt_eq
  rw [hTgt] at hNat
  have hNat' : (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[0] (SSet.const w)).val =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[1] (SSet.yonedaEquiv.symm e.edge)).val := hNat
  rw [hNat', ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  exact (join_stdSimplex_δ_comp (i := (0 : Fin 2))).symm

/-- The opposite 2-simplex `Δ[2] ⟶ RTopᵒᵖ` induced by `e : Edge v w`, with
`0 = 𝒮`, `1 = proj w`, `2 = proj v`, `δ 2 = e_wᵒᵖ`, `δ 1 = e_vᵒᵖ`, `δ 0 = e_RTopᵒᵖ`. -/
private def overSpacesEdgeOpTwoSimplex {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (overSpacesEdgeTwoSimplex e)

private theorem overSpacesEdgeOpTwoSimplex_δ2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (2 : Fin 3) ≫ overSpacesEdgeOpTwoSimplex e =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (overSpacesVertexEdge w) := by
  dsimp only [overSpacesEdgeOpTwoSimplex]
  rw [← Category.assoc, opIso_two_δ 2, Category.assoc, ← SSet.opFunctor.map_comp]
  exact congrArg ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map ·) (overSpacesEdgeTwoSimplex_δ0 e)

private theorem overSpacesEdgeOpTwoSimplex_δ1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (1 : Fin 3) ≫ overSpacesEdgeOpTwoSimplex e =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (overSpacesVertexEdge v) := by
  dsimp only [overSpacesEdgeOpTwoSimplex]
  rw [← Category.assoc, opIso_two_δ 1, Category.assoc, ← SSet.opFunctor.map_comp]
  exact congrArg ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map ·) (overSpacesEdgeTwoSimplex_δ1 e)

private theorem overSpacesEdgeOpTwoSimplex_δ0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (0 : Fin 3) ≫ overSpacesEdgeOpTwoSimplex e =
      SSet.yonedaEquiv.symm (opEdge (e.map rTopOverSpacesProjection.{u})).edge := by
  dsimp only [overSpacesEdgeOpTwoSimplex]
  rw [← Category.assoc, opIso_two_δ 0, Category.assoc, ← SSet.opFunctor.map_comp]
  change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map
    (stdSimplex.δ (2 : Fin 3) ≫ overSpacesEdgeTwoSimplex e) = _
  rw [overSpacesEdgeTwoSimplex_δ2 e, ← yonedaEquiv_symm_opEdge]

/-- The canonical poset map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` sending `(0,0) ↦ 0, (0,1) ↦ 0, (1,0) ↦ 1, (1,1) ↦ 2`. -/
private def squareToTwoSimplex : (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}) :=
  cylinderToPrefixJoin (Δ[1] : SSet.{u + 2}) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom

/-- Restricting `rTopOverSpacesOpCylinder` along `opEdge e` factors strictly through the 2-simplex
`overSpacesEdgeOpTwoSimplex e` via `squareToTwoSimplex`. -/
private theorem edge_rTopOverSpacesOpCylinder {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    ((Δ[1] : SSet.{u + 2}) ◁ SSet.yonedaEquiv.symm (opEdge e).edge) ≫
      rTopOverSpacesOpCylinder.{u} =
      squareToTwoSimplex.{u} ≫ overSpacesEdgeOpTwoSimplex e := by
  let eOp : (Δ[1] : SSet.{u + 2}) ⟶ rTopOverSpaces.{u}.op := SSet.yonedaEquiv.symm (opEdge e).edge
  have heOp : eOp = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge) :=
    yonedaEquiv_symm_opEdge e
  unfold rTopOverSpacesOpCylinder
  rw [← Category.assoc ((Δ[1] : SSet.{u + 2}) ◁ eOp),
    ← Category.assoc (((Δ[1] : SSet.{u + 2}) ◁ eOp) ≫ _),
    ← Category.assoc ((((Δ[1] : SSet.{u + 2}) ◁ eOp) ≫ _) ≫ _),
    cylinderToPrefixJoin_naturality eOp]
  simp only [Category.assoc]
  have hJoinComp : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eOp) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 _ ×ₘ SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (Prod.ext (by simp) (by rw [heOp]; simp))
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 Δ[0] ×ₘ eOp)), hJoinComp, Category.assoc]
  have hOpNat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso rTopOverSpaces.{u}
        (Δ[0] : SSet.{u + 2})).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso
        (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm e.edge ×ₘ 𝟙 Δ[0])) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2})).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have hn := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
      (SSet.yonedaEquiv.symm e.edge) (𝟙 (Δ[0] : SSet.{u + 2}))
    rw [SSet.opFunctor.map_id] at hn
    rw [hn, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ SSet.opFunctor.map (SSet.yonedaEquiv.symm e.edge))),
    hOpNat, Category.assoc, ← SSet.opFunctor.map_comp]
  have hEv : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (SSet.yonedaEquiv.symm e.edge ×ₘ 𝟙 Δ[0]) ≫ rTopOverSpacesEval.{u} =
      (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[1] (SSet.yonedaEquiv.symm e.edge)).val := by
    have h := simplicialOvercategoryHomEquiv_naturality spacesRTopPoint.{u}
      (SSet.yonedaEquiv.symm e.edge) (𝟙 _)
    rw [Category.comp_id] at h
    exact h.symm
  rw [hEv]
  dsimp only [squareToTwoSimplex, overSpacesEdgeOpTwoSimplex, overSpacesEdgeTwoSimplex]
  rw [SSet.opFunctor.map_comp, Category.assoc (cylinderToPrefixJoin Δ[1])]
  congr 1
  have hKey : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso
        (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫
      (stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv := by
    apply (cancel_mono (SSet.opFunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom)).1
    rw [Category.assoc, Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp, Iso.inv_hom_id,
      SSet.opFunctor.map_id, Category.comp_id]
    apply (cancel_epi (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv).1
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    let lhs : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}).op :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom
    change lhs = (stdSimplex.opIso ⦋2⦌).inv
    have hInl : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[1] := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
    have hInr : stdSimplex.δ (0 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    have h0 : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) ≫ lhs =
        SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) ≫
          (stdSimplex.opIso ⦋2⦌).inv := by
      dsimp only [lhs]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hInl,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
      have hOpInl : LeanFormalizations.Quasicategories.simplicialJoinInl
          (Δ[0] : SSet.{u + 2}).op (Δ[1] : SSet.{u + 2}).op ≫
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso
            (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv =
          SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr
            (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})) := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr]
      rw [Category.assoc (stdSimplex.opIso ⦋0⦌).inv, ← Category.assoc
        (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
        hOpInl, ← SSet.opFunctor.map_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply SSet.opObjEquiv.injective
      refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
    have h12 : stdSimplex.δ (0 : Fin 3) ≫ lhs = stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv := by
      dsimp only [lhs]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hInr,
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
      have hOpInr : LeanFormalizations.Quasicategories.simplicialJoinInr
          (Δ[0] : SSet.{u + 2}).op (Δ[1] : SSet.{u + 2}).op ≫
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso
            (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv =
          SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl
            (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})) := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl]
      rw [Category.assoc (stdSimplex.opIso ⦋1⦌).inv, ← Category.assoc
        (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
        hOpInr, ← SSet.opFunctor.map_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply SSet.opObjEquiv.injective
      refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl
    have hEvalPt (a b : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}).op) (j : Fin 3)
        (hj : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm j) ≫ a =
          SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm j) ≫ b) :
        SSet.opObjEquiv (SSet.yonedaEquiv a) j.rev = SSet.opObjEquiv (SSet.yonedaEquiv b) j.rev := by
      have hval (f : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[2] : SSet.{u + 2}).op) :
          stdSimplex.obj₀Equiv (SSet.opObjEquiv (SSet.yonedaEquiv
            (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm j) ≫ f))) =
          SSet.opObjEquiv (SSet.yonedaEquiv f) j.rev := by
        have h1 : SSet.yonedaEquiv (SSet.const (X := (Δ[0] : SSet.{u + 2}))
            (stdSimplex.obj₀Equiv.symm j) ≫ f) =
            (Δ[2] : SSet.{u + 2}).op.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op (SSet.yonedaEquiv f) := by
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          exact ConcreteCategory.congr_hom
            (f.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
        rw [h1]
        fin_cases j <;> rfl
      rw [← hval a, ← hval b]
      exact congrArg (fun f ↦ stdSimplex.obj₀Equiv (SSet.opObjEquiv (SSet.yonedaEquiv f))) hj
    apply SSet.yonedaEquiv.injective
    apply SSet.opObjEquiv.injective
    refine stdSimplex.ext _ _ fun k ↦ ?_
    fin_cases k
    · have h2 : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫ lhs =
          SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫
            (stdSimplex.opIso ⦋2⦌).inv := by
        have hc : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
        rw [hc, Category.assoc, Category.assoc, h12]
      exact hEvalPt lhs (stdSimplex.opIso ⦋2⦌).inv 2 h2
    · have h1 : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) ≫ lhs =
          SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) ≫
            (stdSimplex.opIso ⦋2⦌).inv := by
        have hc : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
        rw [hc, Category.assoc, Category.assoc, h12]
      exact hEvalPt lhs (stdSimplex.opIso ⦋2⦌).inv 1 h1
    · exact hEvalPt lhs (stdSimplex.opIso ⦋2⦌).inv 0 h0
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
    hKey]
  simp only [Category.assoc]

end OverSpacesEdgeTwoSimplex

/-! ### Section 4: Canonical vertex data and vertex isomorphisms -/

section VertexData

private abbrev rTopFiber (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) : SSet.{u + 2} :=
  pullback rTopUniversalProjection.{u}
    (SSet.const (X := (Δ[0] : SSet.{u + 2})) (opObjEquiv.symm x))

private instance quasicategory_rTopFiber (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (rTopFiber x).Quasicategory :=
  have : InnerFibration rTopUniversalProjection.{u} :=
    isCartesianFibration_rTopUniversalProjection.{u}.innerFibration
  quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} _)

private def chosenAdjunctionU {C D : SSet.{u + 2}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    oneCell f ⊣ oneCell g :=
  have h' := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  (exists_adjunction_oneCell h'.choose h'.choose_spec).choose

private theorem edgeEndpointPoint_zero_eq_const (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op) :
    SSet.const (X := (Δ[0] : SSet.{u + 2})) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      edgeEndpointPoint e 0 := by
  rw [edgeEndpointPoint_zero, stdSimplex.δ_one_eq_const, SSet.const_comp]

private theorem edgeEndpointPoint_one_eq_const (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op) :
    SSet.const (X := (Δ[0] : SSet.{u + 2})) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      edgeEndpointPoint e 1 := by
  rw [edgeEndpointPoint_one, stdSimplex.δ_zero_eq_const, SSet.const_comp]

private def edgeCorrEndpointIso (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    (k : Fin 2) {p : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (hk : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm k) ≫ e = p) :
    pullback rTopUniversalProjection.{u} p ≅
      pullback (pullback.snd rTopUniversalProjection.{u} e)
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm k)) := by
  have hPb1 := IsPullback.of_hasPullback rTopUniversalProjection.{u} e
  have hPb2 := IsPullback.of_hasPullback (pullback.snd rTopUniversalProjection.{u} e)
    (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm k))
  have hPaste := hPb2.paste_horiz hPb1
  rw [hk] at hPaste
  exact (IsPullback.of_hasPullback rTopUniversalProjection.{u} p).isoIsPullback _ _ hPaste

private theorem edgeCorrEndpointIso_hom_fst (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    (k : Fin 2) {p : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (hk : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm k) ≫ e = p) :
    (edgeCorrEndpointIso e k hk).hom ≫
      pullback.fst (pullback.snd rTopUniversalProjection.{u} e)
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm k)) ≫
      pullback.fst rTopUniversalProjection.{u} e =
      pullback.fst rTopUniversalProjection.{u} p := by
  dsimp only [edgeCorrEndpointIso]
  exact (IsPullback.of_hasPullback rTopUniversalProjection.{u} p).isoIsPullback_hom_fst _ _ _

/-- The interval correspondence over an edge `e : Δ[1] ⟶ RTopᵒᵖ` with strict endpoints `p₀, p₁`. -/
private def edgeCorr (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    IntervalCorrespondence (pullback rTopUniversalProjection.{u} p₀)
      (pullback rTopUniversalProjection.{u} p₁) where
  total := pullback rTopUniversalProjection.{u} e
  projection := pullback.snd rTopUniversalProjection.{u} e
  source := (edgeCorrEndpointIso e 0 (by rw [← stdSimplex.δ_one_eq_const, ← edgeEndpointPoint_zero, h₀])).hom
  target := (edgeCorrEndpointIso e 1 (by rw [← stdSimplex.δ_zero_eq_const, ← edgeEndpointPoint_one, h₁])).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

private instance edgeCorr_isIso_source (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    IsIso (edgeCorr e h₀ h₁).source := by
  dsimp only [edgeCorr]; infer_instance

private instance edgeCorr_isIso_target (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    IsIso (edgeCorr e h₀ h₁).target := by
  dsimp only [edgeCorr]; infer_instance

private theorem edgeCorr_isCartesianFibration (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    IsCartesianFibration (edgeCorr e h₀ h₁).projection :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback rTopUniversalProjection.{u} e)
    isCartesianFibration_rTopUniversalProjection.{u}

private theorem edgeCorr_isCocartesianFibration (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    IsCocartesianFibration (edgeCorr e h₀ h₁).projection :=
  isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback rTopUniversalProjection.{u} e)
    isCocartesianFibration_rTopUniversalProjection.{u}

private instance edgeCorr_innerFibration (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    InnerFibration (edgeCorr e h₀ h₁).projection :=
  (edgeCorr_isCartesianFibration e h₀ h₁).innerFibration

private theorem edgeCorr_sourceInclusion_fst (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    (edgeCorr e h₀ h₁).sourceInclusion ≫ pullback.fst rTopUniversalProjection.{u} e =
      pullback.fst rTopUniversalProjection.{u} p₀ := by
  dsimp only [IntervalCorrespondence.sourceInclusion, edgeCorr]
  rw [Category.assoc]
  exact edgeCorrEndpointIso_hom_fst e 0 _

private theorem edgeCorr_targetInclusion_fst (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    (edgeCorr e h₀ h₁).targetInclusion ≫ pullback.fst rTopUniversalProjection.{u} e =
      pullback.fst rTopUniversalProjection.{u} p₁ := by
  dsimp only [IntervalCorrespondence.targetInclusion, edgeCorr]
  rw [Category.assoc]
  exact edgeCorrEndpointIso_hom_fst e 1 _

private theorem edgeCorr_source_eq_ofEdge (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    (eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
        pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_zero_eq_const e).trans h₀))).hom ≫
      (edgeCorr e h₀ h₁).sourceInclusion =
      (IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e).sourceInclusion := by
  have h₀' := (edgeEndpointPoint_zero_eq_const e).trans h₀
  apply pullback.hom_ext
  · rw [Category.assoc, edgeCorr_sourceInclusion_fst]
    have hEq : (eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
          pullback rTopUniversalProjection.{u} q) h₀')).hom ≫
        pullback.fst rTopUniversalProjection.{u} p₀ =
        pullback.fst rTopUniversalProjection.{u}
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
      cases h₀'; simp
    rw [hEq]
    dsimp only [IntervalCorrespondence.sourceInclusion, IntervalCorrespondence.ofEdge]
    rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  · change _ ≫ (edgeCorr e h₀ h₁).projection = _ ≫ (IntervalCorrespondence.ofEdge _ e).projection
    dsimp only [IntervalCorrespondence.sourceInclusion]
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, pullback.condition,
      SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]

private theorem edgeCorr_target_eq_ofEdge (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁) :
    (eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
        pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_one_eq_const e).trans h₁))).hom ≫
      (edgeCorr e h₀ h₁).targetInclusion =
      (IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e).targetInclusion := by
  have h₁' := (edgeEndpointPoint_one_eq_const e).trans h₁
  apply pullback.hom_ext
  · rw [Category.assoc, edgeCorr_targetInclusion_fst]
    have hEq : (eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
          pullback rTopUniversalProjection.{u} q) h₁')).hom ≫
        pullback.fst rTopUniversalProjection.{u} p₁ =
        pullback.fst rTopUniversalProjection.{u}
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
      cases h₁'; simp
    rw [hEq]
    dsimp only [IntervalCorrespondence.targetInclusion, IntervalCorrespondence.ofEdge]
    rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  · change _ ≫ (edgeCorr e h₀ h₁).projection = _ ≫ (IntervalCorrespondence.ofEdge _ e).projection
    dsimp only [IntervalCorrespondence.targetInclusion]
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, pullback.condition,
      SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]

private theorem edgeCorr_isAssociatedLeft_to_ofEdge
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    {p₀ p₁ : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op}
    (h₀ : edgeEndpointPoint e 0 = p₀) (h₁ : edgeEndpointPoint e 1 = p₁)
    {f : pullback rTopUniversalProjection.{u} p₀ ⟶ pullback rTopUniversalProjection.{u} p₁}
    (hf : (edgeCorr e h₀ h₁).IsAssociatedLeft f) :
    (IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e).IsAssociatedLeft
      ((eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
          pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_zero_eq_const e).trans h₀))).hom ≫
        f ≫
        (eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
          pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_one_eq_const e).trans h₁))).inv) := by
  obtain ⟨F, hF⟩ := hf
  let c₀ := eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
    pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_zero_eq_const e).trans h₀))
  let c₁ := eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
    pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_one_eq_const e).trans h₁))
  refine ⟨{
    hom := (c₀.hom ▷ Δ[1]) ≫ F.hom
    over := by
      change (c₀.hom ▷ Δ[1] ≫ F.hom) ≫ (edgeCorr e h₀ h₁).projection = _
      rw [Category.assoc, F.over, whiskerRight_snd]
    atSource := by
      have hFace : IntervalCorrespondence.intervalFace _ 0 ≫ c₀.hom ▷ Δ[1] =
          c₀.hom ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
      rw [← Category.assoc, hFace, Category.assoc, F.atSource]
      exact edgeCorr_source_eq_ofEdge e h₀ h₁
    atTarget := by
      have hFace : IntervalCorrespondence.intervalFace _ 1 ≫ c₀.hom ▷ Δ[1] =
          c₀.hom ≫ IntervalCorrespondence.intervalFace _ 1 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
      rw [← Category.assoc, hFace, Category.assoc, F.atTarget]
      have hT : (edgeCorr e h₀ h₁).targetInclusion =
          c₁.inv ≫ (IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e).targetInclusion := by
        rw [← edgeCorr_target_eq_ofEdge e h₀ h₁, Iso.inv_hom_id_assoc]
      rw [hT]; dsimp only [c₀, c₁]; simp only [Category.assoc] }, fun x ↦ ?_⟩
  have hk : IntervalCorrespondence.intervalEdge x ≫ c₀.hom ▷ Δ[1] =
      IntervalCorrespondence.intervalEdge (c₀.hom.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
    · simp [IntervalCorrespondence.intervalEdge]
  rw [← Category.assoc, hk]
  exact hF _

private theorem areHomotopic_rTopFiberComparison_edgeCorr_left
    {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e₀ : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (hp : AreHomotopic p.pushforward (edgePushforward e₀))
    (hPt0 : edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge e₀).edge) 0 =
      SSet.const (opObjEquiv.symm y))
    (hPt1 : edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge e₀).edge) 1 =
      SSet.const (opObjEquiv.symm x))
    (f : rTopFiber y ⟶ rTopFiber x)
    (hf : (edgeCorr (SSet.yonedaEquiv.symm (opEdge e₀).edge) hPt0 hPt1).IsAssociatedLeft f) :
    AreHomotopic (rTopFiberComparison y ≫ f) (L.map p.inverseImage ≫ rTopFiberComparison x) := by
  let e := SSet.yonedaEquiv.symm (opEdge e₀).edge
  let c₀ := eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
    pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_zero_eq_const e).trans hPt0))
  let c₁ := eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
    pullback rTopUniversalProjection.{u} q) ((edgeEndpointPoint_one_eq_const e).trans hPt1))
  let d₀ := eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
    pullback rTopUniversalProjection.{u} q) (edgeEndpointPoint_zero_eq_const e))
  let d₁ := eqToIso (congrArg (fun q : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦
    pullback rTopUniversalProjection.{u} q) (edgeEndpointPoint_one_eq_const e))
  have hfOf := edgeCorr_isAssociatedLeft_to_ofEdge e hPt0 hPt1 hf
  have h := areHomotopic_rTopFiberComparison_edgePushout e₀ p hp
    (d₀.inv ≫ c₀.hom ≫ f ≫ c₁.inv ≫ d₁.hom) (by
      have hd₀ : edgeEndpointPoint e 0 = SSet.const (X := (Δ[0] : SSet.{u + 2}))
          (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := (edgeEndpointPoint_zero_eq_const e).symm
      have hd₁ : edgeEndpointPoint e 1 = SSet.const (X := (Δ[0] : SSet.{u + 2}))
          (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := (edgeEndpointPoint_one_eq_const e).symm
      obtain ⟨F, hF⟩ := hfOf
      refine ⟨{
        hom := (d₀.inv ▷ Δ[1]) ≫ F.hom
        over := by rw [Category.assoc, F.over, whiskerRight_snd]
        atSource := by
          have hFace : IntervalCorrespondence.intervalFace _ 0 ≫ d₀.inv ▷ Δ[1] =
              d₀.inv ≫ IntervalCorrespondence.intervalFace _ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, hFace, Category.assoc, F.atSource]
          cases hd₀; simp only [d₀, eqToIso_refl, Iso.refl_inv]; rfl
        atTarget := by
          have hFace : IntervalCorrespondence.intervalFace _ 1 ≫ d₀.inv ▷ Δ[1] =
              d₀.inv ≫ IntervalCorrespondence.intervalFace _ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, hFace, Category.assoc, F.atTarget]
          cases hd₁; simp only [d₁, eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
          rfl }, fun a ↦ ?_⟩
      have hk : IntervalCorrespondence.intervalEdge a ≫ d₀.inv ▷ Δ[1] =
          IntervalCorrespondence.intervalEdge (d₀.inv.app (op ⦋0⦌) a) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
          rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc, hk]; exact hF _)
  have hEq : eqToHom (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt0.symm) ≫
      (d₀.inv ≫ c₀.hom ≫ f ≫ c₁.inv ≫ d₁.hom) ≫
      eqToHom (congrArg (fun q ↦ pullback rTopUniversalProjection.{u} q) hPt1) = f := by
    dsimp only [c₀, c₁, d₀, d₁]
    simp only [eqToIso.hom, eqToIso.inv, Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simpa only [hEq] using h

private abbrev vertexBase (v : rTopOverSpaces.{u} _⦋0⦌) : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v

private def vertexOpEdge (v : rTopOverSpaces.{u} _⦋0⦌) :
    (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (overSpacesVertexEdge v)

private theorem vertexOpEdge_zero (v : rTopOverSpaces.{u} _⦋0⦌) :
    edgeEndpointPoint (vertexOpEdge v) 0 = spacesRTopOpPoint.{u} := by
  rw [edgeEndpointPoint_zero]
  dsimp only [vertexOpEdge]
  have hδ : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
    apply (cancel_mono (stdSimplex.opIso ⦋1⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  rw [← Category.assoc, hδ, Category.assoc, ← SSet.opFunctor.map_comp, overSpacesVertexEdge_tgt]
  apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
  rfl

private theorem vertexOpEdge_one (v : rTopOverSpaces.{u} _⦋0⦌) :
    edgeEndpointPoint (vertexOpEdge v) 1 = SSet.const (opObjEquiv.symm (vertexBase v)) := by
  rw [edgeEndpointPoint_one]
  dsimp only [vertexOpEdge]
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    apply (cancel_mono (stdSimplex.opIso ⦋1⦌).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  rw [← Category.assoc, hδ, Category.assoc, ← SSet.opFunctor.map_comp, overSpacesVertexEdge_src]
  apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
  rfl

private def vertexCorr (v : rTopOverSpaces.{u} _⦋0⦌) :
    IntervalCorrespondence rTopSpacesFiber.{u} (rTopFiber (vertexBase v)) :=
  edgeCorr (vertexOpEdge v) (vertexOpEdge_zero v) (vertexOpEdge_one v)

private def vertexSlice (v : rTopOverSpaces.{u} _⦋0⦌) : spacesLifted.{u} ⟶ shapeParam.{u} :=
  lift (𝟙 spacesLifted.{u}) (SSet.const (opObjEquiv.symm v))

private theorem vertexSlice_shapeBaseCylinder (v : rTopOverSpaces.{u} _⦋0⦌) :
    ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) ≫ shapeBaseCylinder.{u} =
      fst (Δ[1] : SSet.{u + 2}) spacesLifted.{u} ≫ vertexOpEdge v := by
  have h := vertex_rTopOverSpacesOpCylinder v
  dsimp only [shapeBaseCylinder, vertexSlice, vertexOpEdge]
  have h1 : ((Δ[1] : SSet.{u + 2}) ◁ lift (𝟙 spacesLifted.{u}) (SSet.const (opObjEquiv.symm v))) ≫
      ((Δ[1] : SSet.{u + 2}) ◁ snd spacesLifted.{u} rTopOverSpaces.{u}.op) =
      fst Δ[1] spacesLifted.{u} ≫ lift (𝟙 Δ[1]) (SSet.const (opObjEquiv.symm v)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  rw [← Category.assoc, h1, Category.assoc, h]

/-- The `t = 0` fiber map `r_v : 𝒮↑ ⟶ F_𝒮` of `shapeOverSpacesFiberMap` at `v`. -/
private def vertexFiberMap (v : rTopOverSpaces.{u} _⦋0⦌) :
    spacesLifted.{u} ⟶ rTopSpacesFiber.{u} :=
  vertexSlice v ≫ shapeOverSpacesFiberMap.{u}

private theorem vertexFiberMap_comp_inverse (v : rTopOverSpaces.{u} _⦋0⦌) :
    vertexFiberMap v ≫ rTopSpacesFiberInverse.{u} = shapeOverSpacesLiftedFun v := by
  dsimp only [vertexFiberMap, vertexSlice, shapeOverSpacesLiftedFun, shapeOverSpacesBifunctor]
  rw [Category.assoc]

/-- The `t = 1` map `ℓ_v : 𝒮↑ ⟶ F_{x_v}` of `shapeCocartesianLift` at `v`. -/
private def vertexLeftFun (v : rTopOverSpaces.{u} _⦋0⦌) :
    spacesLifted.{u} ⟶ rTopFiber (vertexBase v) :=
  pullback.lift
    (leftCylinderEndpoint 1 spacesLifted.{u} ≫ ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) ≫
      shapeCocartesianLift.{u})
    (stdSimplex.isTerminalObj₀.from spacesLifted.{u})
    (by
      rw [Category.assoc, Category.assoc, shapeCocartesianLift_proj,
        vertexSlice_shapeBaseCylinder, ← Category.assoc]
      have h1 : leftCylinderEndpoint 1 spacesLifted.{u} ≫ fst Δ[1] spacesLifted.{u} =
          stdSimplex.isTerminalObj₀.from spacesLifted.{u} ≫ stdSimplex.δ (0 : Fin 2) := by
        simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      rw [h1, Category.assoc, ← edgeEndpointPoint_one, vertexOpEdge_one, SSet.comp_const])

private def vertexCylSwap : spacesLifted.{u} ⊗ (Δ[1] : SSet.{u + 2}) ⟶
    (Δ[1] : SSet.{u + 2}) ⊗ spacesLifted.{u} :=
  lift (snd spacesLifted.{u} Δ[1]) (fst spacesLifted.{u} Δ[1])

private def vertexLeftCyl (v : rTopOverSpaces.{u} _⦋0⦌) :
    (vertexCorr v).Cylinder (rTopSpacesFiberComparison.{u} ≫ (vertexCorr v).sourceInclusion)
      (vertexLeftFun v ≫ (vertexCorr v).targetInclusion) where
  hom := pullback.lift
    (vertexCylSwap ≫ ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) ≫ shapeCocartesianLift.{u})
    (snd spacesLifted.{u} Δ[1])
    (by
      rw [Category.assoc, Category.assoc, shapeCocartesianLift_proj, vertexSlice_shapeBaseCylinder,
        ← Category.assoc]
      dsimp only [vertexCylSwap]; rw [lift_fst])
  over := pullback.lift_snd _ _ _
  atSource := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [vertexCorr]
      rw [edgeCorr_sourceInclusion_fst]
      have hSw : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ vertexCylSwap ≫
          ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) =
          vertexSlice v ≫ leftCylinderEndpoint 0 shapeParam.{u} := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalFace, vertexCylSwap, leftCylinderEndpoint,
            SSet.comp_const]
        · simp [IntervalCorrespondence.intervalFace, vertexCylSwap, leftCylinderEndpoint]
      rw [← Category.assoc, ← Category.assoc,
        Category.assoc (IntervalCorrespondence.intervalFace _ 0), hSw, Category.assoc,
        leftCylinderEndpoint_zero_shapeCocartesianLift]
      simp [vertexSlice]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      change _ = (rTopSpacesFiberComparison.{u} ≫ (vertexCorr v).sourceInclusion) ≫
        (vertexCorr v).projection
      dsimp only [IntervalCorrespondence.sourceInclusion, vertexCorr, edgeCorr]
      rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]
  atTarget := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [vertexCorr]
      rw [edgeCorr_targetInclusion_fst]
      dsimp only [vertexLeftFun]; rw [pullback.lift_fst]
      have hSw : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ vertexCylSwap =
          leftCylinderEndpoint 1 spacesLifted.{u} := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalFace, vertexCylSwap, leftCylinderEndpoint]
      rw [← Category.assoc, hSw]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      change _ = (vertexLeftFun v ≫ (vertexCorr v).targetInclusion) ≫ (vertexCorr v).projection
      dsimp only [IntervalCorrespondence.targetInclusion, vertexCorr, edgeCorr]
      rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]

private theorem vertexLeftCyl_cocart (v : rTopOverSpaces.{u} _⦋0⦌) (k : spacesLifted.{u} _⦋0⦌) :
    IsCocartesianEdge (vertexCorr v).projection
      (IntervalCorrespondence.intervalEdge k ≫ (vertexLeftCyl v).hom) := by
  have hPb := IsPullback.of_hasPullback rTopUniversalProjection.{u} (vertexOpEdge v)
  refine (isCocartesianEdge_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback hPb _ ?_)
  refine (isCocartesianEdge_iff_shared _ _).1 ?_
  dsimp only [vertexLeftCyl]
  rw [Category.assoc, pullback.lift_fst]
  have hk : IntervalCorrespondence.intervalEdge k ≫ vertexCylSwap ≫
      ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (k, opObjEquiv.symm v)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, vertexCylSwap]
    · apply CartesianMonoidalCategory.hom_ext <;>
        (simp [IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice, SSet.comp_const]; rfl)
  rw [← Category.assoc, ← Category.assoc, Category.assoc (IntervalCorrespondence.intervalEdge k), hk]
  exact isCocartesianEdge_shapeCocartesianLift (k, opObjEquiv.symm v)

private def vertexRightCyl (v : rTopOverSpaces.{u} _⦋0⦌) :
    (vertexCorr v).Cylinder (vertexFiberMap v ≫ (vertexCorr v).sourceInclusion)
      (vertexLeftFun v ≫ (vertexCorr v).targetInclusion) where
  hom := pullback.lift
    (vertexCylSwap ≫ ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) ≫ shapeCartesianLift.{u})
    (snd spacesLifted.{u} Δ[1])
    (by
      rw [Category.assoc, Category.assoc, shapeCartesianLift_proj, vertexSlice_shapeBaseCylinder,
        ← Category.assoc]
      dsimp only [vertexCylSwap]; rw [lift_fst])
  over := pullback.lift_snd _ _ _
  atSource := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [vertexCorr]
      rw [edgeCorr_sourceInclusion_fst]
      have hSw : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ vertexCylSwap ≫
          ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) =
          vertexSlice v ≫ leftCylinderEndpoint 0 shapeParam.{u} := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalFace, vertexCylSwap, leftCylinderEndpoint,
            SSet.comp_const]
        · simp [IntervalCorrespondence.intervalFace, vertexCylSwap, leftCylinderEndpoint]
      rw [← Category.assoc, ← Category.assoc,
        Category.assoc (IntervalCorrespondence.intervalFace _ 0), hSw, Category.assoc,
        ← shapeOverSpacesFiberMap_fst]
      rfl
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      change _ = (vertexFiberMap v ≫ (vertexCorr v).sourceInclusion) ≫ (vertexCorr v).projection
      dsimp only [IntervalCorrespondence.sourceInclusion, vertexCorr, edgeCorr]
      rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]
  atTarget := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [vertexCorr]
      rw [edgeCorr_targetInclusion_fst]
      dsimp only [vertexLeftFun]; rw [pullback.lift_fst]
      have hSw : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ vertexCylSwap ≫
          ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) =
          vertexSlice v ≫ leftCylinderEndpoint 1 shapeParam.{u} := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalFace, vertexCylSwap, leftCylinderEndpoint,
            SSet.comp_const]
        · simp [IntervalCorrespondence.intervalFace, vertexCylSwap, leftCylinderEndpoint]
      have hSw' : leftCylinderEndpoint 1 spacesLifted.{u} ≫
          ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) =
          vertexSlice v ≫ leftCylinderEndpoint 1 shapeParam.{u} := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [leftCylinderEndpoint, SSet.comp_const]
        · simp [leftCylinderEndpoint]
      rw [← Category.assoc, ← Category.assoc,
        Category.assoc (IntervalCorrespondence.intervalFace _ 1), hSw, Category.assoc,
        leftCylinderEndpoint_one_shapeCartesianLift, ← Category.assoc, ← hSw', Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      change _ = (vertexLeftFun v ≫ (vertexCorr v).targetInclusion) ≫ (vertexCorr v).projection
      dsimp only [IntervalCorrespondence.targetInclusion, vertexCorr, edgeCorr]
      rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]

private theorem vertexRightCyl_cart (v : rTopOverSpaces.{u} _⦋0⦌) (k : spacesLifted.{u} _⦋0⦌) :
    IsCartesianEdge (vertexCorr v).projection
      (IntervalCorrespondence.intervalEdge k ≫ (vertexRightCyl v).hom) := by
  have hPb := IsPullback.of_hasPullback rTopUniversalProjection.{u} (vertexOpEdge v)
  refine isCartesianEdge_of_isPullback hPb _ ?_
  dsimp only [vertexRightCyl]
  rw [Category.assoc, pullback.lift_fst]
  have hk : IntervalCorrespondence.intervalEdge k ≫ vertexCylSwap ≫
      ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) =
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (k, opObjEquiv.symm v)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, vertexCylSwap]
    · apply CartesianMonoidalCategory.hom_ext <;>
        (simp [IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice, SSet.comp_const]; rfl)
  rw [← Category.assoc, ← Category.assoc, Category.assoc (IntervalCorrespondence.intervalEdge k), hk]
  exact isCartesianEdge_shapeCartesianLift (k, opObjEquiv.symm v)

private def vertexRightFun (v : rTopOverSpaces.{u} _⦋0⦌) :
    rTopFiber (vertexBase v) ⟶ rTopSpacesFiber.{u} :=
  ((vertexCorr v).exists_isAssociatedRight (edgeCorr_isCartesianFibration _ _ _)).choose

private def vertexRightAssocCyl (v : rTopOverSpaces.{u} _⦋0⦌) :
    (vertexCorr v).Cylinder (vertexRightFun v ≫ (vertexCorr v).sourceInclusion)
      (vertexCorr v).targetInclusion :=
  ((vertexCorr v).exists_isAssociatedRight (edgeCorr_isCartesianFibration _ _ _)).choose_spec.choose

private theorem vertexRightAssocCyl_cart (v : rTopOverSpaces.{u} _⦋0⦌)
    (y : (rTopFiber (vertexBase v)) _⦋0⦌) :
    IsCartesianEdge (vertexCorr v).projection
      (IntervalCorrespondence.intervalEdge y ≫ (vertexRightAssocCyl v).hom) :=
  ((vertexCorr v).exists_isAssociatedRight
    (edgeCorr_isCartesianFibration _ _ _)).choose_spec.choose_spec y

private theorem vertexRightFun_isAssociatedRight (v : rTopOverSpaces.{u} _⦋0⦌) :
    (vertexCorr v).IsAssociatedRight (vertexRightFun v) :=
  ⟨vertexRightAssocCyl v, vertexRightAssocCyl_cart v⟩

private theorem isQuasicategoryLeftAdjoint_vertexLeftFun (v : rTopOverSpaces.{u} _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (vertexLeftFun v)
      (vertexRightFun v ≫ rTopSpacesFiberInverse.{u}) := by
  obtain ⟨fM, F_M, hF_M⟩ := (vertexCorr v).exists_isAssociatedLeft
    (edgeCorr_isCocartesianFibration _ _ _)
  have hAdjM : IsQuasicategoryLeftAdjoint fM (vertexRightFun v) :=
    ⟨{ toIntervalCorrespondence := vertexCorr v
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := edgeCorr_isCartesianFibration _ _ _
       cocartesian := edgeCorr_isCocartesianFibration _ _ _ },
     ⟨F_M, hF_M⟩, vertexRightFun_isAssociatedRight v⟩
  have hAdj0 : IsQuasicategoryLeftAdjoint rTopSpacesFiberComparison.{u}
      rTopSpacesFiberInverse.{u} :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      areHomotopic_rTopSpacesFiberComparison_comp_inverse.{u}
      areHomotopic_rTopSpacesFiberInverse_comp_comparison.{u}
  have hComp : IsQuasicategoryLeftAdjoint (rTopSpacesFiberComparison.{u} ≫ fM)
      (vertexRightFun v ≫ rTopSpacesFiberInverse.{u}) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj0 hAdjM
  have hLHom : AreHomotopic (rTopSpacesFiberComparison.{u} ≫ fM) (vertexLeftFun v) := by
    let F₂ : (vertexCorr v).Cylinder (rTopSpacesFiberComparison.{u} ≫ (vertexCorr v).sourceInclusion)
        ((rTopSpacesFiberComparison.{u} ≫ fM) ≫ (vertexCorr v).targetInclusion) :=
      { hom := (rTopSpacesFiberComparison.{u} ▷ Δ[1]) ≫ F_M.hom
        over := by rw [Category.assoc, F_M.over, whiskerRight_snd]
        atSource := by
          have h0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫
              rTopSpacesFiberComparison.{u} ▷ Δ[1] =
              rTopSpacesFiberComparison.{u} ≫ IntervalCorrespondence.intervalFace _ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h0, Category.assoc, F_M.atSource]
        atTarget := by
          have h1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫
              rTopSpacesFiberComparison.{u} ▷ Δ[1] =
              rTopSpacesFiberComparison.{u} ≫ IntervalCorrespondence.intervalFace _ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h1, Category.assoc, F_M.atTarget, Category.assoc] }
    have hF₂ (k : spacesLifted.{u} _⦋0⦌) :
        IsCocartesianEdge (vertexCorr v).projection
          (IntervalCorrespondence.intervalEdge k ≫ F₂.hom) := by
      have hk : IntervalCorrespondence.intervalEdge k ≫ rTopSpacesFiberComparison.{u} ▷ Δ[1] =
          IntervalCorrespondence.intervalEdge (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) k) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
          rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc, hk]
      exact hF_M _
    exact areHomotopic_of_two_cocartesian_cylinders (edgeCorr_isCocartesianFibration _ _ _)
      F₂ hF₂ (vertexLeftCyl v) (vertexLeftCyl_cocart v)
  exact hComp.of_areHomotopic_left hLHom

private def vertexAdj (v : rTopOverSpaces.{u} _⦋0⦌) :
    oneCell (vertexLeftFun v) ⊣ oneCell (vertexRightFun v ≫ rTopSpacesFiberInverse.{u}) :=
  chosenAdjunctionU (isQuasicategoryLeftAdjoint_vertexLeftFun v)

private theorem uliftFunctor_eqToHom_comp {A B C : SSet.{u + 1}} (h : A = B) (f : B ⟶ C) :
    eqToHom (congrArg L.obj h) ≫ L.map f = L.map (eqToHom h ≫ f) := by
  subst h; simp

private theorem castCod_inverseImage {X S S' : SSet.{u + 1}} (h : S = S')
    (q : GeometricMorphism.{u, u + 1} X S) :
    (h ▸ q : GeometricMorphism.{u, u + 1} X S').inverseImage = eqToHom h.symm ≫ q.inverseImage := by
  subst h; simp

private theorem areHomotopic_vertexLeftFun (v : rTopOverSpaces.{u} _⦋0⦌) :
    AreHomotopic
      (L.map (overSpacesMorphism (vertexBase v)).inverseImage ≫ rTopFiberComparison (vertexBase v))
      (vertexLeftFun v) := by
  let x := vertexBase v
  have : (vertexCarrier x.1).Quasicategory := vertexCarrier_quasicategory x.1
  have : (vertexCarrier spacesRTopVertex.{u}.1).Quasicategory :=
    vertexCarrier_quasicategory spacesRTopVertex.{u}.1
  let eV : Edge x spacesRTopVertex.{u} :=
    { edge := SSet.yonedaEquiv (overSpacesVertexEdge v)
      src_eq := by
        change (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (overSpacesVertexEdge v)) = x
        rw [← stdSimplex.yonedaEquiv_δ_comp, overSpacesVertexEdge_src, SSet.yonedaEquiv_const]
      tgt_eq := by
        change (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (overSpacesVertexEdge v)) =
          spacesRTopVertex.{u}
        rw [← stdSimplex.yonedaEquiv_δ_comp, overSpacesVertexEdge_tgt, SSet.yonedaEquiv_const] }
  have heV : SSet.yonedaEquiv.symm (opEdge eV).edge = vertexOpEdge v := by
    rw [yonedaEquiv_symm_opEdge]
    change (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overSpacesVertexEdge v))) =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (overSpacesVertexEdge v)
    rw [Equiv.symm_apply_apply]
  obtain ⟨q_e, hq_e⟩ := exists_geometricMorphism_pushforward_eq eV
  obtain ⟨fM, F_M, hF_M⟩ := (vertexCorr v).exists_isAssociatedLeft
    (edgeCorr_isCocartesianFibration _ _ _)
  have hfM' : (edgeCorr (SSet.yonedaEquiv.symm (opEdge eV).edge)
      (by rw [heV]; exact vertexOpEdge_zero v) (by rw [heV]; exact vertexOpEdge_one v)).IsAssociatedLeft fM := by
    have hGen : ∀ (e' : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
        (h0 : edgeEndpointPoint e' 0 = spacesRTopOpPoint.{u})
        (h1 : edgeEndpointPoint e' 1 = SSet.const (opObjEquiv.symm x)),
        e' = vertexOpEdge v → (edgeCorr e' h0 h1).IsAssociatedLeft fM := by
      intro e' h0 h1 he'; subst he'; exact ⟨F_M, hF_M⟩
    exact hGen _ _ _ heV
  have hTrans := areHomotopic_rTopFiberComparison_edgeCorr_left eV q_e (hq_e ▸ .refl _)
    (by rw [heV]; exact vertexOpEdge_zero v) (by rw [heV]; exact vertexOpEdge_one v) fM hfM'
  -- Precompose with `eqToHom (congrArg L.obj vertexCarrier_spacesRTopVertex.symm)` to turn
  -- `rTopFiberComparison spacesRTopVertex` into `rTopSpacesFiberComparison`.
  let cS : spacesLifted.{u} ⟶ L.obj (vertexCarrier spacesRTopVertex.{u}.1) :=
    eqToHom (congrArg L.obj vertexCarrier_spacesRTopVertex.symm)
  have hPre := hTrans.comp_left cS
  have hLHS : cS ≫ rTopFiberComparison spacesRTopVertex.{u} ≫ fM =
      rTopSpacesFiberComparison.{u} ≫ fM := by
    rw [← Category.assoc, rTopFiberComparison_spaces]
  have hRHS : cS ≫ L.map q_e.inverseImage ≫ rTopFiberComparison x =
      L.map (eqToHom vertexCarrier_spacesRTopVertex.symm ≫ q_e.inverseImage) ≫
        rTopFiberComparison x := by
    rw [← Category.assoc, uliftFunctor_eqToHom_comp vertexCarrier_spacesRTopVertex.symm]
  rw [hLHS, hRHS] at hPre
  -- Compare `eqToHom ... ≫ q_e.inverseImage` with `(overSpacesMorphism x).inverseImage`
  let q_e' : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) spaces.{u} :=
    vertexCarrier_spacesRTopVertex ▸ q_e
  have hqInvEq : q_e'.inverseImage = eqToHom vertexCarrier_spacesRTopVertex.symm ≫ q_e.inverseImage :=
    castCod_inverseImage vertexCarrier_spacesRTopVertex q_e
  have hInvHom : AreHomotopic (overSpacesMorphism x).inverseImage
      (eqToHom vertexCarrier_spacesRTopVertex.symm ≫ q_e.inverseImage) := by
    rw [← hqInvEq]
    exact areHomotopic_inverseImage (overSpacesMorphism x) q_e'
  have hStep1 : AreHomotopic
      (L.map (overSpacesMorphism x).inverseImage ≫ rTopFiberComparison x)
      (L.map (eqToHom vertexCarrier_spacesRTopVertex.symm ≫ q_e.inverseImage) ≫
        rTopFiberComparison x) :=
    (areHomotopic_uliftFunctor_map hInvHom).comp_right (rTopFiberComparison x)
  have hStep2 : AreHomotopic (rTopSpacesFiberComparison.{u} ≫ fM) (vertexLeftFun v) := by
    let F₂ : (vertexCorr v).Cylinder (rTopSpacesFiberComparison.{u} ≫ (vertexCorr v).sourceInclusion)
        ((rTopSpacesFiberComparison.{u} ≫ fM) ≫ (vertexCorr v).targetInclusion) :=
      { hom := (rTopSpacesFiberComparison.{u} ▷ Δ[1]) ≫ F_M.hom
        over := by rw [Category.assoc, F_M.over, whiskerRight_snd]
        atSource := by
          have h0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫
              rTopSpacesFiberComparison.{u} ▷ Δ[1] =
              rTopSpacesFiberComparison.{u} ≫ IntervalCorrespondence.intervalFace _ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h0, Category.assoc, F_M.atSource]
        atTarget := by
          have h1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫
              rTopSpacesFiberComparison.{u} ▷ Δ[1] =
              rTopSpacesFiberComparison.{u} ≫ IntervalCorrespondence.intervalFace _ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h1, Category.assoc, F_M.atTarget, Category.assoc] }
    have hF₂ (k : spacesLifted.{u} _⦋0⦌) :
        IsCocartesianEdge (vertexCorr v).projection
          (IntervalCorrespondence.intervalEdge k ≫ F₂.hom) := by
      have hk : IntervalCorrespondence.intervalEdge k ≫ rTopSpacesFiberComparison.{u} ▷ Δ[1] =
          IntervalCorrespondence.intervalEdge (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) k) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
          rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc, hk]
      exact hF_M _
    exact areHomotopic_of_two_cocartesian_cylinders (edgeCorr_isCocartesianFibration _ _ _)
      F₂ hF₂ (vertexLeftCyl v) (vertexLeftCyl_cocart v)
  exact hStep1.trans (hPre.symm.trans hStep2)

private def vertexLeftIso (v : rTopOverSpaces.{u} _⦋0⦌) :
    have : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
    oneCell (L.map (overSpacesMorphism (vertexBase v)).inverseImage) ≫
        oneCell (rTopFiberComparison (vertexBase v)) ≅
      oneCell (vertexLeftFun v) :=
  let : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
  ((nonempty_oneCell_iso_iff _ _).2 (areHomotopic_vertexLeftFun v)).some

private instance subsingleton_vertexLeftFun_hom (v : rTopOverSpaces.{u} _⦋0⦌) :
    Subsingleton (oneCell (vertexLeftFun v) ⟶ oneCell (vertexLeftFun v)) := by
  let x := vertexBase v
  have : (vertexCarrier x.1).Quasicategory := vertexCarrier_quasicategory x.1
  let q := overSpacesMorphism x
  -- Transport `Subsingleton (functorClass q.inverseImage ⟶ functorClass q.inverseImage)` up via
  -- `uliftFunUp` (an equivalence) and postcomposition with `rTopFiberComparison x` (an equivalence).
  have hSubQ : Subsingleton (functorClass q.inverseImage ⟶ functorClass q.inverseImage) :=
    inferInstance
  have hSubUp : Subsingleton (functorClass (L.map q.inverseImage) ⟶
      functorClass (L.map q.inverseImage)) := by
    let eqv := uliftFunUpEquivalence spaces.{u} (vertexCarrier x.1)
    have hIso : (uliftFunUp spaces.{u} (vertexCarrier x.1)).obj (functorClass q.inverseImage) =
        functorClass (L.map q.inverseImage) :=
      uliftFunUp_obj_functorClass q.inverseImage
    have hF : Function.Bijective ((uliftFunUp spaces.{u} (vertexCarrier x.1)).map
        (X := functorClass q.inverseImage) (Y := functorClass q.inverseImage)) :=
      ⟨fun a b h ↦ eqv.fullyFaithfulFunctor.map_injective h,
       fun b ↦ ⟨eqv.fullyFaithfulFunctor.preimage b, eqv.fullyFaithfulFunctor.map_preimage b⟩⟩
    have hSub0 : Subsingleton ((uliftFunUp spaces.{u} (vertexCarrier x.1)).obj
        (functorClass q.inverseImage) ⟶
        (uliftFunUp spaces.{u} (vertexCarrier x.1)).obj (functorClass q.inverseImage)) :=
      (Equiv.ofBijective _ hF).symm.subsingleton
    rw [← hIso]
    exact hSub0
  have hSubCellUp : Subsingleton (oneCell (L.map q.inverseImage) ⟶
      oneCell (L.map q.inverseImage)) :=
    (twoCellEquiv (L.map q.inverseImage) (L.map q.inverseImage)).subsingleton
  obtain ⟨invX, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse
    (rTopFiberComparison x)).1 (categoricalEquivalences_rTopFiberComparison x)
  obtain ⟨e1⟩ := (nonempty_oneCell_iso_iff (rTopFiberComparison x ≫ invX) (𝟙 _)).2
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1)
  obtain ⟨e2⟩ := (nonempty_oneCell_iso_iff (invX ≫ rTopFiberComparison x) (𝟙 _)).2
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2)
  have hSubComp : Subsingleton (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x) ⟶
      oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x)) := by
    refine ⟨fun α β ↦ ?_⟩
    have hW : α ▷ oneCell invX = β ▷ oneCell invX := by
      let hIsoE : (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x)) ≫
          oneCell invX ≅ oneCell (L.map q.inverseImage) :=
        Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ e1 ≪≫ Bicategory.rightUnitor _
      have hSubMid : Subsingleton ((oneCell (L.map q.inverseImage) ≫
          oneCell (rTopFiberComparison x)) ≫ oneCell invX ⟶
          (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x)) ≫ oneCell invX) :=
        (hIsoE.homCongr hIsoE).subsingleton
      exact Subsingleton.elim _ _
    have hWW : (α ▷ oneCell invX) ▷ oneCell (rTopFiberComparison x) =
        (β ▷ oneCell invX) ▷ oneCell (rTopFiberComparison x) :=
      congrArg (· ▷ oneCell (rTopFiberComparison x)) hW
    let isoR : ((oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x)) ≫
        oneCell invX) ≫ oneCell (rTopFiberComparison x) ≅
        oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x) :=
      Bicategory.associator (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x))
        (oneCell invX) (oneCell (rTopFiberComparison x)) ≪≫
      Bicategory.whiskerLeftIso (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x))
        e2 ≪≫
      Bicategory.rightUnitor (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x))
    have hNat (γ : oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x) ⟶
        oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x)) :
        ((γ ▷ oneCell invX) ▷ oneCell (rTopFiberComparison x)) ≫ isoR.hom =
        isoR.hom ≫ γ := by
      dsimp only [isoR, Iso.trans_hom]
      rw [Bicategory.whiskerLeftIso_hom]
      have h1 := Bicategory.associator_naturality_left γ (oneCell invX) (oneCell (rTopFiberComparison x))
      have h2 : (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x)) ◁ e2.hom ≫
            γ ▷ 𝟙 (HoQCat.of (rTopFiber x)) =
          γ ▷ (oneCell invX ≫ oneCell (rTopFiberComparison x)) ≫
            (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x)) ◁ e2.hom :=
        Bicategory.whisker_exchange γ e2.hom
      have h3 := Bicategory.rightUnitor_naturality γ
      simp only [Category.assoc] at h1 ⊢
      rw [← Category.assoc _ (Bicategory.associator _ _ _).hom, h1, Category.assoc,
        ← Category.assoc _ (_ ◁ e2.hom), ← h2, Category.assoc, h3]
    exact (cancel_epi isoR.hom).1 ((hNat α).symm.trans ((congrArg (· ≫ isoR.hom) hWW).trans (hNat β)))
  exact ((vertexLeftIso v).homCongr (vertexLeftIso v)).symm.subsingleton

private theorem exists_vertexRho (v : rTopOverSpaces.{u} _⦋0⦌) :
    let M := vertexCorr v
    let ZM := pullback ((ihom spacesLifted.{u}).map M.projection)
      (curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2})))
    let πM : ZM ⟶ (Δ[1] : SSet.{u + 2}) := pullback.snd _ _
    have : InnerFibration πM :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCartesianFibration_ihom_map (edgeCorr_isCartesianFibration _ _ _) spacesLifted.{u})).innerFibration
    have : ZM.Quasicategory := quasicategory_of_innerFibration πM
    let i0 : (ihom spacesLifted.{u}).obj rTopSpacesFiber.{u} ⟶ ZM :=
      pullback.lift ((ihom spacesLifted.{u}).map M.sourceInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (by
          have hSrc : M.sourceInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
            dsimp [IntervalCorrespondence.sourceInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom spacesLifted.{u}).map M.sourceInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hSrc, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    let i1 : (ihom spacesLifted.{u}).obj (rTopFiber (vertexBase v)) ⟶ ZM :=
      pullback.lift ((ihom spacesLifted.{u}).map M.targetInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (by
          have hTgt : M.targetInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
            dsimp [IntervalCorrespondence.targetInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom spacesLifted.{u}).map M.targetInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hTgt, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    let liftR : (Δ[1] : SSet.{u + 2}) ⟶ ZM :=
      pullback.lift (curry (vertexRightCyl v).hom) (𝟙 Δ[1]) (by
        rw [← curry_natural_right, (vertexRightCyl v).over, Category.id_comp])
    let liftG : (Δ[1] : SSet.{u + 2}) ⟶ ZM :=
      pullback.lift (curry ((vertexLeftFun v ▷ Δ[1]) ≫ (vertexRightAssocCyl v).hom)) (𝟙 Δ[1]) (by
        rw [← curry_natural_right, Category.assoc, (vertexRightAssocCyl v).over, whiskerRight_snd,
          Category.id_comp])
    ∃ ρ : oneCell (vertexFiberMap v) ≅ oneCell (vertexLeftFun v ≫ vertexRightFun v),
      ∀ (eR : ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} (vertexFiberMap v)))
          (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase v)) (vertexLeftFun v))))
        (eG : ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} (vertexLeftFun v ≫ vertexRightFun v)))
          (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase v)) (vertexLeftFun v)))),
        eR.edge = SSet.yonedaEquiv liftR →
        eG.edge = SSet.yonedaEquiv liftG →
        (mapHomotopyCategory i0).map (twoCellEquiv _ _ ρ.hom) ≫
          HomotopyCategory.homMk eG = HomotopyCategory.homMk eR := by
  intro M ZM πM _ _ i0 i1 liftR liftG
  have hCartMap : IsCartesianFibration ((ihom spacesLifted.{u}).map M.projection) :=
    isCartesianFibration_ihom_map (edgeCorr_isCartesianFibration _ _ _) spacesLifted.{u}
  have hπM : IsCartesianFibration πM :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hCartMap
  let i0ZM : correspondenceFiber πM 0 ⟶ ZM :=
    pullback.fst πM (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0))
  let i1ZM : correspondenceFiber πM 1 ⟶ ZM :=
    pullback.fst πM (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 1))
  let toFib0 : (ihom spacesLifted.{u}).obj rTopSpacesFiber.{u} ⟶ correspondenceFiber πM 0 :=
    pullback.lift i0 (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [i0, πM]; rw [pullback.lift_snd, SSet.comp_const])
  let toFib1 : (ihom spacesLifted.{u}).obj (rTopFiber (vertexBase v)) ⟶ correspondenceFiber πM 1 :=
    pullback.lift i1 (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [i1, πM]; rw [pullback.lift_snd, SSet.comp_const])
  have hToFib0_isIso : IsIso toFib0 := by
    have hPb1 : IsPullback (pullback.fst ((ihom spacesLifted.{u}).map M.projection)
          (curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2})))) πM
          ((ihom spacesLifted.{u}).map M.projection)
          (curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2}))) :=
      IsPullback.of_hasPullback _ _
    have hPb2 : IsPullback i0ZM (pullback.snd πM _) πM
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0)) :=
      IsPullback.of_hasPullback _ _
    have hPbOut := hPb2.paste_horiz hPb1
    have hCompC : SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0) ≫
        curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2})) =
        curry (snd spacesLifted.{u} (Δ[0] : SSet.{u + 2}) ≫
          SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0)) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd]
    have hPbExp : IsPullback ((ihom spacesLifted.{u}).map M.sourceInclusion)
        (stdSimplex.isTerminalObj₀.from _)
        ((ihom spacesLifted.{u}).map M.projection)
        (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0) ≫
          curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2}))) := by
      have hBase : IsPullback M.sourceInclusion (stdSimplex.isTerminalObj₀.from _) M.projection
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0)) := by
        have : IsIso M.source := edgeCorr_isIso_source _ _ _
        have h0 := IsPullback.of_hasPullback M.projection
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm 0))
        exact h0.of_iso (asIso M.source).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp)
      have hMap := hBase.map (ihom spacesLifted.{u})
      have hIso0 : (ihom spacesLifted.{u}).obj (Δ[0] : SSet.{u + 2}) ≅ (Δ[0] : SSet.{u + 2}) :=
        { hom := stdSimplex.isTerminalObj₀.from _
          inv := curry (snd spacesLifted.{u} Δ[0])
          hom_inv_id := by
            apply uncurry_injective
            exact stdSimplex.isTerminalObj₀.hom_ext _ _
          inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
      refine hMap.of_iso (Iso.refl _) (Iso.refl _) hIso0 (Iso.refl _)
        (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) ?_
      rw [hCompC]
      simp only [Iso.refl_hom, Category.comp_id]
      apply uncurry_injective
      rw [← Category.id_comp ((ihom spacesLifted.{u}).map _), uncurry_natural_right,
        uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]
    have hEqIso : toFib0 = (hPbExp.isoIsPullback _ _ hPbOut).hom := by
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · change (toFib0 ≫ i0ZM) ≫ pullback.fst _ _ = _
          rw [pullback.lift_fst, pullback.lift_fst]
          exact (hPbExp.isoIsPullback_hom_fst _ _ hPbOut).symm
        · change (toFib0 ≫ i0ZM) ≫ πM = _
          rw [pullback.lift_fst, pullback.lift_snd]
          have hSnd : (hPbExp.isoIsPullback _ _ hPbOut).hom ≫ pullback.snd πM _ =
              stdSimplex.isTerminalObj₀.from _ :=
            hPbExp.isoIsPullback_hom_snd _ _ hPbOut
          rw [Category.assoc, pullback.condition, ← Category.assoc, hSnd, SSet.comp_const]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hEqIso]; infer_instance
  have hLiftR_cart : IsCartesianEdge πM liftR := by
    have hPb := IsPullback.of_hasPullback ((ihom spacesLifted.{u}).map M.projection)
      (curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2})))
    refine isCartesianEdge_of_isPullback hPb liftR ?_
    rw [pullback.lift_fst]
    refine (isCartesianEdge_ihom_map_iff (edgeCorr_isCartesianFibration _ _ _) spacesLifted.{u} _).2
      fun k ↦ ?_
    change IsCartesianEdge M.projection (curry (vertexRightCyl v).hom ≫ evalAtVertex k M.total)
    have hk : curry (vertexRightCyl v).hom ≫ evalAtVertex k M.total =
        IntervalCorrespondence.intervalEdge k ≫ (vertexRightCyl v).hom := by
      change lift (SSet.const k) (𝟙 Δ[1]) ≫ uncurry (curry (vertexRightCyl v).hom) = _
      rw [uncurry_curry]
    rw [hk]; exact vertexRightCyl_cart v k
  have hLiftG_cart : IsCartesianEdge πM liftG := by
    have hPb := IsPullback.of_hasPullback ((ihom spacesLifted.{u}).map M.projection)
      (curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2})))
    refine isCartesianEdge_of_isPullback hPb liftG ?_
    rw [pullback.lift_fst]
    refine (isCartesianEdge_ihom_map_iff (edgeCorr_isCartesianFibration _ _ _) spacesLifted.{u} _).2
      fun k ↦ ?_
    change IsCartesianEdge M.projection
      (curry ((vertexLeftFun v ▷ Δ[1]) ≫ (vertexRightAssocCyl v).hom) ≫ evalAtVertex k M.total)
    have hk : curry ((vertexLeftFun v ▷ Δ[1]) ≫ (vertexRightAssocCyl v).hom) ≫ evalAtVertex k M.total =
        IntervalCorrespondence.intervalEdge ((vertexLeftFun v).app (op ⦋0⦌) k) ≫
          (vertexRightAssocCyl v).hom := by
      change lift (SSet.const k) (𝟙 Δ[1]) ≫
        uncurry (curry ((vertexLeftFun v ▷ Δ[1]) ≫ (vertexRightAssocCyl v).hom)) = _
      rw [uncurry_curry, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
        rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [hk]; exact vertexRightAssocCyl_cart v _
  let xR : (correspondenceFiber πM 0) _⦋0⦌ :=
    toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} (vertexFiberMap v))
  let xG : (correspondenceFiber πM 0) _⦋0⦌ :=
    toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u}
      (vertexLeftFun v ≫ vertexRightFun v))
  let yL : (correspondenceFiber πM 1) _⦋0⦌ :=
    toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase v))
      (vertexLeftFun v))
  have hEdgeEnd {f₀ : spacesLifted.{u} ⟶ rTopSpacesFiber.{u}}
      {f₁ : spacesLifted.{u} ⟶ rTopFiber (vertexBase v)}
      (c : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion))
      (hL : (Δ[1] : SSet.{u + 2}) ⟶ ZM)
      (hFst : hL ≫ pullback.fst _ _ = curry c.hom)
      (hSnd : hL ≫ πM = 𝟙 Δ[1]) :
      ZM.δ 1 (SSet.yonedaEquiv hL) =
        i0ZM.app (op ⦋0⦌) (toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} f₀)) ∧
      ZM.δ 0 (SSet.yonedaEquiv hL) =
        i1ZM.app (op ⦋0⦌) (toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase v)) f₁)) := by
    constructor
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          ← SSet.const_comp, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h0 : (spacesLifted.{u} ◁ stdSimplex.δ (1 : Fin 2)) ≫ c.hom =
            fst spacesLifted.{u} Δ[0] ≫ f₀ ≫ M.sourceInclusion := by
          have hF : spacesLifted.{u} ◁ stdSimplex.δ (1 : Fin 2) =
              fst spacesLifted.{u} Δ[0] ≫ IntervalCorrespondence.intervalFace spacesLifted.{u} 0 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atSource]
        rw [h0]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} f₀)) =
            fst spacesLifted.{u} Δ[0] ≫ f₀ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv f₀
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, ← SSet.const_comp, Category.assoc, Category.assoc,
          pullback.lift_fst_assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_one_eq_const]
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          ← SSet.const_comp, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h1 : (spacesLifted.{u} ◁ stdSimplex.δ (0 : Fin 2)) ≫ c.hom =
            fst spacesLifted.{u} Δ[0] ≫ f₁ ≫ M.targetInclusion := by
          have hF : spacesLifted.{u} ◁ stdSimplex.δ (0 : Fin 2) =
              fst spacesLifted.{u} Δ[0] ≫ IntervalCorrespondence.intervalFace spacesLifted.{u} 1 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atTarget]
        rw [h1]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase v)) f₁)) =
            fst spacesLifted.{u} Δ[0] ≫ f₁ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv f₁
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, ← SSet.const_comp, Category.assoc, Category.assoc,
          pullback.lift_fst_assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  let cylG : M.Cylinder ((vertexLeftFun v ≫ vertexRightFun v) ≫ M.sourceInclusion)
      (vertexLeftFun v ≫ M.targetInclusion) :=
    { hom := (vertexLeftFun v ▷ Δ[1]) ≫ (vertexRightAssocCyl v).hom
      over := by rw [Category.assoc, (vertexRightAssocCyl v).over, whiskerRight_snd]
      atSource := by
        have h0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ vertexLeftFun v ▷ Δ[1] =
            vertexLeftFun v ≫ IntervalCorrespondence.intervalFace _ 0 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
        rw [← Category.assoc, h0, Category.assoc, (vertexRightAssocCyl v).atSource, Category.assoc]
      atTarget := by
        have h1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ vertexLeftFun v ▷ Δ[1] =
            vertexLeftFun v ≫ IntervalCorrespondence.intervalFace _ 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
        rw [← Category.assoc, h1, Category.assoc, (vertexRightAssocCyl v).atTarget] }
  let eR0 : ZM.Edge (i0ZM.app (op ⦋0⦌) xR) (i1ZM.app (op ⦋0⦌) yL) :=
    ⟨SSet.yonedaEquiv liftR,
      (hEdgeEnd (vertexRightCyl v) liftR (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEdgeEnd (vertexRightCyl v) liftR (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  let eG0 : ZM.Edge (i0ZM.app (op ⦋0⦌) xG) (i1ZM.app (op ⦋0⦌) yL) :=
    ⟨SSet.yonedaEquiv liftG,
      (hEdgeEnd cylG liftG (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEdgeEnd cylG liftG (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  have hBijG := bijective_postcomp_cartesianEdge πM eG0
    (by change IsCartesianEdge πM (SSet.yonedaEquiv.symm (SSet.yonedaEquiv liftG))
        rw [Equiv.symm_apply_apply]; exact hLiftG_cart)
  have hBijR := bijective_postcomp_cartesianEdge πM eR0
    (by change IsCartesianEdge πM (SSet.yonedaEquiv.symm (SSet.yonedaEquiv liftR))
        rw [Equiv.symm_apply_apply]; exact hLiftR_cart)
  obtain ⟨αFib, hαFib⟩ := (hBijG xR).2 (HomotopyCategory.homMk eR0)
  obtain ⟨βFib, hβFib⟩ := (hBijR xG).2 (HomotopyCategory.homMk eG0)
  dsimp only at hαFib hβFib
  have hαβ : αFib ≫ βFib = 𝟙 (HomotopyCategory.mk xR) := by
    apply (hBijR xR).1
    dsimp only
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hβFib, hαFib,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hβα : βFib ≫ αFib = 𝟙 (HomotopyCategory.mk xG) := by
    apply (hBijG xG).1
    dsimp only
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hαFib, hβFib,
      CategoryTheory.Functor.map_id, Category.id_comp]
  let isoFib : HomotopyCategory.mk xR ≅ HomotopyCategory.mk xG := ⟨αFib, βFib, hαβ, hβα⟩
  let invToFib0 := mapHomotopyCategory (inv toFib0)
  have hObjEq (f : spacesLifted.{u} ⟶ rTopSpacesFiber.{u}) :
      invToFib0.obj (HomotopyCategory.mk (toFib0.app (op ⦋0⦌)
        (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} f))) = functorClass f := by
    change HomotopyCategory.mk ((toFib0 ≫ inv toFib0).app (op ⦋0⦌) _) = _
    rw [IsIso.hom_inv_id]; rfl
  let isoClass : functorClass (vertexFiberMap v) ≅
      functorClass (vertexLeftFun v ≫ vertexRightFun v) :=
    eqToIso (hObjEq (vertexFiberMap v)).symm ≪≫ invToFib0.mapIso isoFib ≪≫
      eqToIso (hObjEq (vertexLeftFun v ≫ vertexRightFun v))
  let ρ : oneCell (vertexFiberMap v) ≅ oneCell (vertexLeftFun v ≫ vertexRightFun v) :=
    { hom := (twoCellEquiv _ _).symm isoClass.hom
      inv := (twoCellEquiv _ _).symm isoClass.inv
      hom_inv_id := (twoCellEquiv _ _).injective (by
        rw [twoCellEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, isoClass.hom_inv_id,
          twoCellEquiv_id])
      inv_hom_id := (twoCellEquiv _ _).injective (by
        rw [twoCellEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, isoClass.inv_hom_id,
          twoCellEquiv_id]) }
  refine ⟨ρ, fun eR eG heR heG ↦ ?_⟩
  have hInvI0 : inv toFib0 ≫ i0 = i0ZM := by
    have h1 : toFib0 ≫ i0ZM = i0 := pullback.lift_fst _ _ _
    rw [← h1, IsIso.inv_hom_id_assoc]
  have hToFib0I0 (f : spacesLifted.{u} ⟶ rTopSpacesFiber.{u}) :
      i0ZM.app (op ⦋0⦌) (toFib0.app (op ⦋0⦌)
        (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} f)) =
      i0.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} f) := by
    change (toFib0 ≫ i0ZM).app (op ⦋0⦌) _ = _
    rw [pullback.lift_fst]
  have hToFib1I1 (f : spacesLifted.{u} ⟶ rTopFiber (vertexBase v)) :
      i1ZM.app (op ⦋0⦌) (toFib1.app (op ⦋0⦌)
        (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase v)) f)) =
      i1.app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase v)) f) := by
    change (toFib1 ≫ i1ZM).app (op ⦋0⦌) _ = _
    rw [pullback.lift_fst]
  have hMapEq : ∀ {a b a' b' : ((ihom spacesLifted.{u}).obj rTopSpacesFiber.{u}).HomotopyCategory}
      (ha : a = a') (hb : b = b') (m : a ⟶ b),
      (mapHomotopyCategory i0).map (eqToHom ha.symm ≫ m ≫ eqToHom hb) =
        eqToHom (congrArg _ ha.symm) ≫ (mapHomotopyCategory i0).map m ≫ eqToHom (congrArg _ hb) := by
    rintro a b _ _ rfl rfl m; simp
  have hCompF : invToFib0 ⋙ mapHomotopyCategory i0 = mapHomotopyCategory i0ZM := by
    dsimp only [invToFib0]; rw [← mapHo_comp, hInvI0]
  have hCongrF := Functor.congr_hom hCompF αFib
  dsimp only [Functor.comp_map] at hCongrF
  have hRhoHom : twoCellEquiv (vertexFiberMap v) (vertexLeftFun v ≫ vertexRightFun v) ρ.hom =
      eqToHom (hObjEq (vertexFiberMap v)).symm ≫ invToFib0.map αFib ≫
        eqToHom (hObjEq (vertexLeftFun v ≫ vertexRightFun v)) := by
    change twoCellEquiv _ _ ((twoCellEquiv _ _).symm isoClass.hom) = _
    rw [Equiv.apply_symm_apply]; rfl
  rw [hRhoHom,
    hMapEq (hObjEq (vertexFiberMap v)) (hObjEq (vertexLeftFun v ≫ vertexRightFun v))
      (invToFib0.map αFib),
    hCongrF]
  -- Compare the endpoints of `eR0, eG0` with `eR, eG` using `hToFib0I0` and `hToFib1I1`.
  have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : ZM _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (u₁ : ZM.Edge a₁ b₁) (u₂ : ZM.Edge a₂ b₂), u₁.edge = u₂.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk u₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk u₂ := by
    rintro a₁ _ b₁ _ rfl rfl u₁ u₂ hu
    cases u₁; cases u₂; cases hu; simp
  have hR_eq := hEdgeCast (hToFib0I0 (vertexFiberMap v)) (hToFib1I1 (vertexLeftFun v)) eR0 eR heR.symm
  have hG_eq := hEdgeCast (hToFib0I0 (vertexLeftFun v ≫ vertexRightFun v))
    (hToFib1I1 (vertexLeftFun v)) eG0 eG heG.symm
  rw [← hG_eq, ← hR_eq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((mapHomotopyCategory i0ZM).map αFib), hαFib]

/-- The unique isomorphism `ρ_v : oneCell (vertexFiberMap v) ≅ oneCell (vertexLeftFun v ≫ vertexRightFun v)`
comparing the Cartesian lift `R_v` with the associated right cylinder `ℓ_v ◁ G_v`. -/
private def vertexRho (v : rTopOverSpaces.{u} _⦋0⦌) :
    oneCell (vertexFiberMap v) ≅ oneCell (vertexLeftFun v ≫ vertexRightFun v) :=
  (exists_vertexRho v).choose

/-- The vertex isomorphism `comparison : L(q_v^* q_{v*}) ≅ ℓ_v ≫ g_v ≫ v_0` (invertible because
`rTopFiberComparison (vertexBase v)` is a categorical equivalence). -/
private def vertexLeftCompIso (v : rTopOverSpaces.{u} _⦋0⦌) :
    have : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
    oneCell (L.map (overSpacesMorphism (vertexBase v)).inverseImage) ≫
        oneCell (L.map (overSpacesMorphism (vertexBase v)).pushforward) ≅
      oneCell (vertexLeftFun v) ≫ oneCell (vertexRightFun v ≫ rTopSpacesFiberInverse.{u}) := by
  let x := vertexBase v
  have : (vertexCarrier x.1).Quasicategory := vertexCarrier_quasicategory x.1
  let q := overSpacesMorphism x
  let adjQ := uliftBicategoryAdjunction (chosenAdjunction q.adjunction)
  let adjV := vertexAdj v
  let hInv := (categoricalEquivalences_iff_exists_inverse
    (rTopFiberComparison x)).1 (categoricalEquivalences_rTopFiberComparison x)
  let invX := hInv.choose
  let e1 : oneCell (rTopFiberComparison x ≫ invX) ≅ 𝟙 (HoQCat.of (L.obj (vertexCarrier x.1))) :=
    ((nonempty_oneCell_iso_iff (rTopFiberComparison x ≫ invX) (𝟙 _)).2
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hInv.choose_spec.1)).some
  let e2 : oneCell (invX ≫ rTopFiberComparison x) ≅ 𝟙 (HoQCat.of (rTopFiber x)) :=
    ((nonempty_oneCell_iso_iff (invX ≫ rTopFiberComparison x) (𝟙 _)).2
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hInv.choose_spec.2)).some
  let γInv : oneCell (vertexLeftFun v) ≫ oneCell invX ≅ oneCell (L.map q.inverseImage) :=
    Bicategory.whiskerRightIso (vertexLeftIso v).symm (oneCell invX) ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ e1 ≪≫ Bicategory.rightUnitor _
  have hSubQ : Subsingleton (oneCell (L.map q.inverseImage) ⟶ oneCell (L.map q.inverseImage)) := by
    have hSub : Subsingleton (functorClass q.inverseImage ⟶ functorClass q.inverseImage) :=
      inferInstance
    let eqv := uliftFunUpEquivalence spaces.{u} (vertexCarrier x.1)
    have hIso := uliftFunUp_obj_functorClass q.inverseImage
    have hF : Function.Bijective ((uliftFunUp spaces.{u} (vertexCarrier x.1)).map
        (X := functorClass q.inverseImage) (Y := functorClass q.inverseImage)) :=
      ⟨fun a b h ↦ eqv.fullyFaithfulFunctor.map_injective h,
       fun b ↦ ⟨eqv.fullyFaithfulFunctor.preimage b, eqv.fullyFaithfulFunctor.map_preimage b⟩⟩
    have hSub0 : Subsingleton ((uliftFunUp spaces.{u} (vertexCarrier x.1)).obj
        (functorClass q.inverseImage) ⟶
        (uliftFunUp spaces.{u} (vertexCarrier x.1)).obj (functorClass q.inverseImage)) :=
      (Equiv.ofBijective _ hF).symm.subsingleton
    rw [hIso] at hSub0
    exact (twoCellEquiv _ _).subsingleton
  refine
    { hom := comparison adjQ adjV (oneCell (rTopFiberComparison x)) (vertexLeftIso v)
      inv := comparison adjV adjQ (oneCell invX) γInv
      hom_inv_id := by
        rw [comparison_comp]
        refine (comparison_congr adjQ adjQ e1 _ (Bicategory.rightUnitor _) ?_).trans
          (comparison_id adjQ)
        have : Subsingleton (oneCell (L.map q.inverseImage) ≫ oneCell (rTopFiberComparison x ≫ invX) ⟶
            oneCell (L.map q.inverseImage)) :=
          (Bicategory.whiskerLeftIso (oneCell (L.map q.inverseImage)) e1 ≪≫
            Bicategory.rightUnitor (oneCell (L.map q.inverseImage))).homFromEquiv.subsingleton
        exact Subsingleton.elim _ _
      inv_hom_id := by
        rw [comparison_comp]
        refine (comparison_congr adjV adjV e2 _ (Bicategory.rightUnitor _) ?_).trans
          (comparison_id adjV)
        have : Subsingleton (oneCell (vertexLeftFun v) ≫ oneCell (invX ≫ rTopFiberComparison x) ⟶
            oneCell (vertexLeftFun v)) :=
          (Bicategory.whiskerLeftIso (oneCell (vertexLeftFun v)) e2 ≪≫
            Bicategory.rightUnitor (oneCell (vertexLeftFun v))).homFromEquiv.subsingleton
        exact Subsingleton.elim _ _ }

/-- The canonical vertex isomorphism `Ψ_v : L(q_v^* q_{v*}) ≅ shapeOverSpacesLiftedFun v` in
`HoQCat`. -/
private def vertexPsi (v : rTopOverSpaces.{u} _⦋0⦌) :
    oneCell (L.map ((overSpacesMorphism (vertexBase v)).inverseImage ≫
        (overSpacesMorphism (vertexBase v)).pushforward)) ≅
      oneCell (shapeOverSpacesLiftedFun v) :=
  let : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
  (vertexLeftCompIso v) ≪≫
    (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v))
      (oneCell rTopSpacesFiberInverse.{u})).symm ≪≫
    Bicategory.whiskerRightIso (vertexRho v).symm (oneCell rTopSpacesFiberInverse.{u}) ≪≫
    eqToIso (congrArg (fun f : spacesLifted.{u} ⟶ spacesLifted.{u} ↦ oneCell f)
      (vertexFiberMap_comp_inverse v))

end VertexData

/-! ### Section 5: Edge naturality of `vertexPsi` in `HoQCat` -/

section EdgeNaturality

/-- Pure bicategory formula: under `[Subsingleton (lV ⟶ lV)]`, `comparison adjW adjV f θ`
factors as the whiskered unit of `adjP : f ⊣ g` followed by the unique isomorphism `μ' : g ≫ rW ≅ rV`
and `θ ▷ rV`. -/
private theorem comparison_eq_unit_comp_mate {B : Type*} [Bicategory B] {S X Y : B}
    {lW : S ⟶ X} {rW : X ⟶ S} (adjW : lW ⊣ rW)
    {f : X ⟶ Y} {g : Y ⟶ X} (adjP : f ⊣ g)
    {lV : S ⟶ Y} {rV : Y ⟶ S} (adjV : lV ⊣ rV)
    (θ : lW ≫ f ≅ lV) (μ' : g ≫ rW ≅ rV) [Subsingleton (lV ⟶ lV)] :
    comparison adjW adjV f θ =
      lW ◁ ((Bicategory.leftUnitor rW).inv ≫ adjP.unit ▷ rW ≫ (Bicategory.associator f g rW).hom) ≫
        (Bicategory.associator lW f (g ≫ rW)).inv ≫
        ((lW ≫ f) ◁ μ'.hom) ≫ (θ.hom ▷ rV) := by
  let adjComp : (lW ≫ f) ⊣ (g ≫ rW) := adjW.comp adjP
  have hSubR : Subsingleton (rV ⟶ rV) := (Bicategory.conjugateEquiv adjV adjV).symm.subsingleton
  have hSubGR : Subsingleton (g ≫ rW ⟶ rV) := (μ'.homFromEquiv (Z := rV)).subsingleton
  have hSubLF : Subsingleton (lW ≫ (f ≫ 𝟙 Y) ⟶ lV) :=
    ((Bicategory.whiskerLeftIso lW (Bicategory.rightUnitor f) ≪≫ θ).homFromEquiv (Z := lV)).subsingleton
  let ν : g ≫ rW ⟶ rV :=
    (Bicategory.rightUnitor (g ≫ rW)).inv ≫
      (g ≫ rW) ◁ adjV.unit ≫
      (Bicategory.associator (g ≫ rW) lV rV).inv ≫
      (((g ≫ rW) ◁ θ.inv) ≫ adjComp.counit) ▷ rV ≫
      (Bicategory.leftUnitor rV).hom
  have hν_counit : ν ▷ lV ≫ adjV.counit = (g ≫ rW) ◁ θ.inv ≫ adjComp.counit := by
    let α : (g ≫ rW) ≫ lV ⟶ 𝟙 Y := ((g ≫ rW) ◁ θ.inv) ≫ adjComp.counit
    have hEx : (α ▷ rV) ▷ lV ≫ (Bicategory.associator (𝟙 Y) rV lV).hom ≫
        𝟙 Y ◁ adjV.counit =
        (Bicategory.associator ((g ≫ rW) ≫ lV) rV lV).hom ≫
        ((g ≫ rW) ≫ lV) ◁ adjV.counit ≫
        α ▷ 𝟙 Y := by
      have h1 := Bicategory.whisker_exchange α adjV.counit
      calc
        (α ▷ rV) ▷ lV ≫ (Bicategory.associator (𝟙 Y) rV lV).hom ≫ 𝟙 Y ◁ adjV.counit
            = (Bicategory.associator ((g ≫ rW) ≫ lV) rV lV).hom ≫
              (α ▷ (rV ≫ lV) ≫ 𝟙 Y ◁ adjV.counit) := by bicategory
        _ = (Bicategory.associator ((g ≫ rW) ≫ lV) rV lV).hom ≫
              (((g ≫ rW) ≫ lV) ◁ adjV.counit ≫ α ▷ 𝟙 Y) := by rw [h1]
        _ = _ := by bicategory
    have hZ := adjV.left_triangle
    calc
      ν ▷ lV ≫ adjV.counit
          = ((Bicategory.rightUnitor (g ≫ rW)).inv ≫ (g ≫ rW) ◁ adjV.unit ≫
              (Bicategory.associator (g ≫ rW) lV rV).inv) ▷ lV ≫
            ((α ▷ rV) ▷ lV ≫ (Bicategory.associator (𝟙 Y) rV lV).hom ≫ 𝟙 Y ◁ adjV.counit) ≫
            (Bicategory.leftUnitor (𝟙 Y)).hom := by
            dsimp only [ν, α]; bicategory
      _ = ((Bicategory.rightUnitor (g ≫ rW)).inv ≫ (g ≫ rW) ◁ adjV.unit ≫
              (Bicategory.associator (g ≫ rW) lV rV).inv) ▷ lV ≫
            ((Bicategory.associator ((g ≫ rW) ≫ lV) rV lV).hom ≫
              ((g ≫ rW) ≫ lV) ◁ adjV.counit ≫ α ▷ 𝟙 Y) ≫
            (Bicategory.leftUnitor (𝟙 Y)).hom := by rw [hEx]
      _ = (Bicategory.rightUnitor (g ≫ rW)).inv ▷ lV ≫
            (Bicategory.associator (g ≫ rW) (𝟙 S) lV).hom ≫
            (g ≫ rW) ◁ leftZigzag adjV.unit adjV.counit ≫
            (Bicategory.associator (g ≫ rW) lV (𝟙 Y)).inv ≫
            α ▷ 𝟙 Y ≫ (Bicategory.leftUnitor (𝟙 Y)).hom := by
            dsimp only [leftZigzag]; bicategory
      _ = α := by rw [hZ]; bicategory
  have hμ : μ'.hom = ν := Subsingleton.elim _ _
  have hStep2 : comparison adjComp adjV (𝟙 Y) (Bicategory.rightUnitor (lW ≫ f) ≪≫ θ) =
      ((lW ≫ f) ◁ μ'.hom) ≫ (θ.hom ▷ rV) := by
    symm
    rw [hμ, eq_comparison_iff, action, Adjunction.homEquiv₂_symm_apply]
    have hEx : (θ.hom ▷ rV) ▷ lV ≫ (Bicategory.associator lV rV lV).hom ≫ lV ◁ adjV.counit =
        (Bicategory.associator (lW ≫ f) rV lV).hom ≫
        (lW ≫ f) ◁ adjV.counit ≫ θ.hom ▷ 𝟙 Y := by
      have h1 := Bicategory.whisker_exchange θ.hom adjV.counit
      calc
        (θ.hom ▷ rV) ▷ lV ≫ (Bicategory.associator lV rV lV).hom ≫ lV ◁ adjV.counit
            = (Bicategory.associator (lW ≫ f) rV lV).hom ≫
              (θ.hom ▷ (rV ≫ lV) ≫ lV ◁ adjV.counit) := by bicategory
        _ = (Bicategory.associator (lW ≫ f) rV lV).hom ≫
              ((lW ≫ f) ◁ adjV.counit ≫ θ.hom ▷ 𝟙 Y) := by rw [h1]
        _ = _ := by bicategory
    calc
      (((lW ≫ f) ◁ ν ≫ θ.hom ▷ rV) ▷ lV) ≫ (Bicategory.associator lV rV lV).hom ≫
          lV ◁ adjV.counit ≫ (Bicategory.rightUnitor lV).hom
          = ((lW ≫ f) ◁ ν) ▷ lV ≫
              ((θ.hom ▷ rV) ▷ lV ≫ (Bicategory.associator lV rV lV).hom ≫ lV ◁ adjV.counit) ≫
              (Bicategory.rightUnitor lV).hom := by bicategory
      _ = ((lW ≫ f) ◁ ν) ▷ lV ≫
              ((Bicategory.associator (lW ≫ f) rV lV).hom ≫ (lW ≫ f) ◁ adjV.counit ≫
                θ.hom ▷ 𝟙 Y) ≫ (Bicategory.rightUnitor lV).hom := by rw [hEx]
      _ = (Bicategory.associator (lW ≫ f) (g ≫ rW) lV).hom ≫
              (lW ≫ f) ◁ (ν ▷ lV ≫ adjV.counit) ≫
              (Bicategory.rightUnitor (lW ≫ f)).hom ≫ θ.hom := by bicategory
      _ = (Bicategory.associator (lW ≫ f) (g ≫ rW) lV).hom ≫
              (lW ≫ f) ◁ ((g ≫ rW) ◁ θ.inv ≫ adjComp.counit) ≫
              (Bicategory.rightUnitor (lW ≫ f)).hom ≫ θ.hom := by rw [hν_counit]
      _ = _ := by
        simp only [Iso.trans_inv, Iso.trans_hom]
        bicategory
  have hStep1 := comparison_comp_adjunction adjW adjP
  have hPaste := comparison_comp adjW adjComp adjV f (Iso.refl _) (𝟙 Y)
    (Bicategory.rightUnitor (lW ≫ f) ≪≫ θ)
  have hCongr : comparison adjW adjV (f ≫ 𝟙 Y)
      ((Bicategory.associator lW f (𝟙 Y)).symm ≪≫
        Bicategory.whiskerRightIso (Iso.refl (lW ≫ f)) (𝟙 Y) ≪≫
        Bicategory.rightUnitor (lW ≫ f) ≪≫ θ) =
      comparison adjW adjV f θ :=
    comparison_congr adjW adjV (Bicategory.rightUnitor f) _ θ (Subsingleton.elim _ _)
  rw [← hCongr, ← hPaste, hStep1, hStep2, Category.assoc]

/-- Left square of edge naturality: `vertexLeftCompIso` intertwines `uliftTwoCell (shapeCell ...)`
with `comparison (vertexAdj w) (vertexAdj v) (oneCell f_p) θ`. -/
private theorem leftSquare_comm {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    (hPt0 : edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge (e.map rTopOverSpacesProjection.{u})).edge) 0 =
      SSet.const (opObjEquiv.symm (vertexBase w)))
    (hPt1 : edgeEndpointPoint (SSet.yonedaEquiv.symm (opEdge (e.map rTopOverSpacesProjection.{u})).edge) 1 =
      SSet.const (opObjEquiv.symm (vertexBase v)))
    (f_p : rTopFiber (vertexBase w) ⟶ rTopFiber (vertexBase v))
    (hf_p : (edgeCorr (SSet.yonedaEquiv.symm (opEdge (e.map rTopOverSpacesProjection.{u})).edge)
      hPt0 hPt1).IsAssociatedLeft f_p)
    (θ : oneCell (vertexLeftFun w) ≫ oneCell f_p ≅ oneCell (vertexLeftFun v)) :
    have : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
    have : (vertexCarrier (vertexBase w).1).Quasicategory := vertexCarrier_quasicategory _
    (vertexLeftCompIso w).hom ≫ comparison (vertexAdj w) (vertexAdj v) (oneCell f_p) θ =
      uliftTwoCell (shapeCell (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
        (overSpacesMorphism (vertexBase w)) (overSpacesMorphism (vertexBase v))) ≫
        (vertexLeftCompIso v).hom := by
  let x := vertexBase v
  let y := vertexBase w
  have : (vertexCarrier x.1).Quasicategory := vertexCarrier_quasicategory x.1
  have : (vertexCarrier y.1).Quasicategory := vertexCarrier_quasicategory y.1
  let e₀ := e.map rTopOverSpacesProjection.{u}
  let p := edgeGeometricMorphism rTopOverSpacesProjection.{u} e
  let q_v := overSpacesMorphism x
  let q_w := overSpacesMorphism y
  let adjQ_w := uliftBicategoryAdjunction (chosenAdjunction q_w.adjunction)
  let adjQ_v := uliftBicategoryAdjunction (chosenAdjunction q_v.adjunction)
  have hTrans : AreHomotopic (rTopFiberComparison y ≫ f_p)
      (L.map p.inverseImage ≫ rTopFiberComparison x) :=
    areHomotopic_rTopFiberComparison_edgeCorr_left e₀ p
      (areHomotopic_edgeGeometricMorphism_pushforward rTopOverSpacesProjection.{u} e)
      hPt0 hPt1 f_p hf_p
  obtain ⟨eTrans⟩ := (nonempty_oneCell_iso_iff _ _).2 hTrans
  have hUlift : uliftTwoCell (shapeCell p q_w q_v) =
      comparison adjQ_w adjQ_v (oneCell (L.map p.inverseImage))
        (uliftTwoCellIso (pullbackIso p q_w q_v)) :=
    uliftTwoCell_comparison (chosenAdjunction q_w.adjunction) (chosenAdjunction q_v.adjunction)
      p.inverseImage (pullbackIso p q_w q_v)
  change comparison adjQ_w (vertexAdj w) (oneCell (rTopFiberComparison y)) (vertexLeftIso w) ≫
      comparison (vertexAdj w) (vertexAdj v) (oneCell f_p) θ =
    uliftTwoCell (shapeCell p q_w q_v) ≫
      comparison adjQ_v (vertexAdj v) (oneCell (rTopFiberComparison x)) (vertexLeftIso v)
  rw [hUlift, comparison_comp, comparison_comp]
  refine comparison_congr adjQ_w (vertexAdj v) eTrans _ _ ?_
  have hSubV : Subsingleton (oneCell (vertexLeftFun v) ⟶ oneCell (vertexLeftFun v)) :=
    subsingleton_vertexLeftFun_hom v
  let isoToV : oneCell (L.map q_w.inverseImage) ≫ oneCell (rTopFiberComparison y ≫ f_p) ≅
      oneCell (vertexLeftFun v) :=
    (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (vertexLeftIso w) (oneCell f_p) ≪≫ θ
  have : Subsingleton (oneCell (L.map q_w.inverseImage) ≫ oneCell (rTopFiberComparison y ≫ f_p) ⟶
      oneCell (vertexLeftFun v)) := isoToV.homFromEquiv.subsingleton
  exact Subsingleton.elim _ _

/-- Generic fiber-pullback isomorphism for an exponential `pullback ((ihom K).map p) (curry (snd K B))`. -/
private theorem isIso_expFiberLift {K E B F : SSet.{u}} (p : E ⟶ B) (b : (Δ[0] : SSet.{u}) ⟶ B)
    (ι : F ⟶ E) (hPb : IsPullback ι (stdSimplex.isTerminalObj₀.from F) p b)
    (toB : (ihom K).obj F ⟶ B) (htoB : toB = stdSimplex.isTerminalObj₀.from _ ≫ b)
    (hComm : (ihom K).map ι ≫ (ihom K).map p = toB ≫ curry (snd K B)) :
    let Z := pullback ((ihom K).map p) (curry (snd K B))
    let q : Z ⟶ B := pullback.snd _ _
    let iF : (ihom K).obj F ⟶ Z := pullback.lift ((ihom K).map ι) toB hComm
    IsIso (pullback.lift iF (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [iF, q]; rw [pullback.lift_snd, htoB])) := by
  intro Z q iF
  let toFib := pullback.lift iF (stdSimplex.isTerminalObj₀.from _) (by
    dsimp only [iF, q]; rw [pullback.lift_snd, htoB])
  have hPb1 : IsPullback (pullback.fst ((ihom K).map p) (curry (snd K B))) q
      ((ihom K).map p) (curry (snd K B)) := IsPullback.of_hasPullback _ _
  have hPb2 : IsPullback (pullback.fst q b) (pullback.snd q b) q b :=
    IsPullback.of_hasPullback _ _
  have hPbOut := hPb2.paste_horiz hPb1
  have hCompC : b ≫ curry (snd K B) = curry (snd K Δ[0] ≫ b) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd]
  have hPbExp : IsPullback ((ihom K).map ι) (stdSimplex.isTerminalObj₀.from _)
      ((ihom K).map p) (b ≫ curry (snd K B)) := by
    have hMap := hPb.map (ihom K)
    have hIso0 : (ihom K).obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
      { hom := stdSimplex.isTerminalObj₀.from _
        inv := curry (snd K Δ[0])
        hom_inv_id := by apply uncurry_injective; exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    refine hMap.of_iso (Iso.refl _) (Iso.refl _) hIso0 (Iso.refl _)
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) ?_
    rw [hCompC]
    simp only [Iso.refl_hom, Category.comp_id]
    apply uncurry_injective
    rw [← Category.id_comp ((ihom K).map b), uncurry_natural_right, uncurry_natural_left,
      uncurry_curry, uncurry_id_eq_ev, ← Category.assoc (K ◁ _),
      CartesianMonoidalCategory.whiskerLeft_snd]
    exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hEqIso : toFib = (hPbExp.isoIsPullback _ _ hPbOut).hom := by
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · change (toFib ≫ pullback.fst q b) ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst, pullback.lift_fst]
        exact (hPbExp.isoIsPullback_hom_fst _ _ hPbOut).symm
      · change (toFib ≫ pullback.fst q b) ≫ q = _
        rw [pullback.lift_fst, pullback.lift_snd, htoB]
        have hSnd : (hPbExp.isoIsPullback _ _ hPbOut).hom ≫ pullback.snd q b =
            stdSimplex.isTerminalObj₀.from _ :=
          hPbExp.isoIsPullback_hom_snd _ _ hPbOut
        rw [Category.assoc, pullback.condition, ← Category.assoc, hSnd]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change IsIso toFib
  rw [hEqIso]; infer_instance

/-- Comparing two pointwise Cartesian cylinders over the same target in `M` yields an isomorphism
in `HoQCat` between their source functors. -/
private theorem exists_cartesianCylinderIso {K C D : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    [D.Quasicategory] (M : IntervalCorrespondence C D) [IsIso M.source] [IsIso M.target]
    (hCart : IsCartesianFibration M.projection)
    {f₀ f₀' : K ⟶ C} {f₁ : K ⟶ D}
    (c₁ : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion))
    (hc₁ : ∀ k : K _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ c₁.hom))
    (c₂ : M.Cylinder (f₀' ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion))
    (hc₂ : ∀ k : K _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ c₂.hom)) :
    let ZM := pullback ((ihom K).map M.projection) (curry (snd K (Δ[1] : SSet.{u})))
    let πM : ZM ⟶ (Δ[1] : SSet.{u}) := pullback.snd _ _
    have : InnerFibration M.projection := hCart.innerFibration
    have : InnerFibration πM :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCartesianFibration_ihom_map hCart K)).innerFibration
    have : ZM.Quasicategory := quasicategory_of_innerFibration πM
    let i0 : (ihom K).obj C ⟶ ZM :=
      pullback.lift ((ihom K).map M.sourceInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (by
          have hSrcProj : M.sourceInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
            dsimp [IntervalCorrespondence.sourceInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom K).map M.sourceInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hSrcProj, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    let i1 : (ihom K).obj D ⟶ ZM :=
      pullback.lift ((ihom K).map M.targetInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (by
          have hTgtProj : M.targetInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
            dsimp [IntervalCorrespondence.targetInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom K).map M.targetInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hTgtProj, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    let lift1 : (Δ[1] : SSet.{u}) ⟶ ZM :=
      pullback.lift (curry c₁.hom) (𝟙 Δ[1]) (by rw [← curry_natural_right, c₁.over, Category.id_comp])
    let lift2 : (Δ[1] : SSet.{u}) ⟶ ZM :=
      pullback.lift (curry c₂.hom) (𝟙 Δ[1]) (by rw [← curry_natural_right, c₂.over, Category.id_comp])
    ∃ μ : oneCell f₀ ≅ oneCell f₀',
      ∀ (e₁ : ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀))
          (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁)))
        (e₂ : ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀'))
          (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁))),
        e₁.edge = SSet.yonedaEquiv lift1 →
        e₂.edge = SSet.yonedaEquiv lift2 →
        (mapHomotopyCategory i0).map (twoCellEquiv _ _ μ.hom) ≫
          HomotopyCategory.homMk e₂ = HomotopyCategory.homMk e₁ := by
  intro ZM πM _ _ _ i0 i1 lift1 lift2
  let i0ZM : correspondenceFiber πM 0 ⟶ ZM :=
    pullback.fst πM (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))
  let i1ZM : correspondenceFiber πM 1 ⟶ ZM :=
    pullback.fst πM (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1))
  let toFib0 : (ihom K).obj C ⟶ correspondenceFiber πM 0 :=
    pullback.lift i0 (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [i0, πM]; rw [pullback.lift_snd, SSet.comp_const])
  let toFib1 : (ihom K).obj D ⟶ correspondenceFiber πM 1 :=
    pullback.lift i1 (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [i1, πM]; rw [pullback.lift_snd, SSet.comp_const])
  have hPb0 : IsPullback M.sourceInclusion (stdSimplex.isTerminalObj₀.from C) M.projection
      (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) := by
    have h0 := IsPullback.of_hasPullback M.projection
      (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))
    exact h0.of_iso (asIso M.source).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp)
  have hToFib0_isIso : IsIso toFib0 :=
    isIso_expFiberLift (K := K) M.projection
      (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)) M.sourceInclusion hPb0
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (SSet.comp_const _ _).symm _
  have hCartLift {g₀ : K ⟶ C} (c : M.Cylinder (g₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion))
      (hc : ∀ k : K _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ c.hom))
      (hL : (Δ[1] : SSet.{u}) ⟶ ZM) (hFst : hL ≫ pullback.fst _ _ = curry c.hom) :
      IsCartesianEdge πM hL := by
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) hL ?_
    rw [hFst]
    refine (isCartesianEdge_ihom_map_iff hCart K _).2 fun k ↦ ?_
    have hk : curry c.hom ≫ evalAtVertex k M.total =
        IntervalCorrespondence.intervalEdge k ≫ c.hom := by
      change lift (SSet.const k) (𝟙 Δ[1]) ≫ uncurry (curry c.hom) = _
      rw [uncurry_curry]
    rw [hk]; exact hc k
  have hEdgeEnd {g₀ : K ⟶ C} (c : M.Cylinder (g₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion))
      (hL : (Δ[1] : SSet.{u}) ⟶ ZM) (hFst : hL ≫ pullback.fst _ _ = curry c.hom)
      (hSnd : hL ≫ πM = 𝟙 Δ[1]) :
      ZM.δ 1 (SSet.yonedaEquiv hL) =
        i0ZM.app (op ⦋0⦌) (toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C g₀)) ∧
      ZM.δ 0 (SSet.yonedaEquiv hL) =
        i1ZM.app (op ⦋0⦌) (toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁)) := by
    constructor
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          ← SSet.const_comp, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h0 : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ c.hom =
            fst K Δ[0] ≫ g₀ ≫ M.sourceInclusion := by
          have hF : K ◁ stdSimplex.δ (1 : Fin 2) =
              fst K Δ[0] ≫ IntervalCorrespondence.intervalFace K 0 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atSource]
        rw [h0]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv K C g₀)) = fst K Δ[0] ≫ g₀ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv g₀
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, ← SSet.const_comp, Category.assoc, Category.assoc,
          pullback.lift_fst_assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_one_eq_const]
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          ← SSet.const_comp, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h1 : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ c.hom =
            fst K Δ[0] ≫ f₁ ≫ M.targetInclusion := by
          have hF : K ◁ stdSimplex.δ (0 : Fin 2) =
              fst K Δ[0] ≫ IntervalCorrespondence.intervalFace K 1 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atTarget]
        rw [h1]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv K D f₁)) = fst K Δ[0] ≫ f₁ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv f₁
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, ← SSet.const_comp, Category.assoc, Category.assoc,
          pullback.lift_fst_assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  let x1 := toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀)
  let x2 := toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀')
  let y1 := toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁)
  let e10 : ZM.Edge (i0ZM.app (op ⦋0⦌) x1) (i1ZM.app (op ⦋0⦌) y1) :=
    ⟨SSet.yonedaEquiv lift1,
      (hEdgeEnd c₁ lift1 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEdgeEnd c₁ lift1 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  let e20 : ZM.Edge (i0ZM.app (op ⦋0⦌) x2) (i1ZM.app (op ⦋0⦌) y1) :=
    ⟨SSet.yonedaEquiv lift2,
      (hEdgeEnd c₂ lift2 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEdgeEnd c₂ lift2 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  have hBij1 := bijective_postcomp_cartesianEdge πM e10
    (by change IsCartesianEdge πM (SSet.yonedaEquiv.symm (SSet.yonedaEquiv lift1))
        rw [Equiv.symm_apply_apply]; exact hCartLift c₁ hc₁ lift1 (pullback.lift_fst _ _ _))
  have hBij2 := bijective_postcomp_cartesianEdge πM e20
    (by change IsCartesianEdge πM (SSet.yonedaEquiv.symm (SSet.yonedaEquiv lift2))
        rw [Equiv.symm_apply_apply]; exact hCartLift c₂ hc₂ lift2 (pullback.lift_fst _ _ _))
  obtain ⟨α, hα⟩ := (hBij2 x1).2 (HomotopyCategory.homMk e10)
  obtain ⟨β, hβ⟩ := (hBij1 x2).2 (HomotopyCategory.homMk e20)
  dsimp only at hα hβ
  have hαβ : α ≫ β = 𝟙 (HomotopyCategory.mk x1) := by
    apply (hBij1 x1).1; dsimp only
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hβ, hα, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hβα : β ≫ α = 𝟙 (HomotopyCategory.mk x2) := by
    apply (hBij2 x2).1; dsimp only
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hα, hβ, CategoryTheory.Functor.map_id,
      Category.id_comp]
  let isoFib : HomotopyCategory.mk x1 ≅ HomotopyCategory.mk x2 := ⟨α, β, hαβ, hβα⟩
  let invToFib0 := mapHomotopyCategory (inv toFib0)
  have hObjEq (g : K ⟶ C) :
      invToFib0.obj (HomotopyCategory.mk (toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C g))) =
        functorClass g := by
    change HomotopyCategory.mk ((toFib0 ≫ inv toFib0).app (op ⦋0⦌) _) = _
    rw [IsIso.hom_inv_id]; rfl
  let isoClass : functorClass f₀ ≅ functorClass f₀' :=
    eqToIso (hObjEq f₀).symm ≪≫ invToFib0.mapIso isoFib ≪≫ eqToIso (hObjEq f₀')
  let μ : oneCell f₀ ≅ oneCell f₀' :=
    { hom := (twoCellEquiv _ _).symm isoClass.hom
      inv := (twoCellEquiv _ _).symm isoClass.inv
      hom_inv_id := (twoCellEquiv _ _).injective (by
        rw [twoCellEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, isoClass.hom_inv_id,
          twoCellEquiv_id])
      inv_hom_id := (twoCellEquiv _ _).injective (by
        rw [twoCellEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, isoClass.inv_hom_id,
          twoCellEquiv_id]) }
  refine ⟨μ, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
  have hInvI0 : inv toFib0 ≫ i0 = i0ZM := by
    have h1 : toFib0 ≫ i0ZM = i0 := pullback.lift_fst _ _ _
    rw [← h1, IsIso.inv_hom_id_assoc]
  have hToFib0I0 (g : K ⟶ C) :
      i0ZM.app (op ⦋0⦌) (toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C g)) =
      i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C g) := by
    change (toFib0 ≫ i0ZM).app (op ⦋0⦌) _ = _; rw [pullback.lift_fst]
  have hToFib1I1 :
      i1ZM.app (op ⦋0⦌) (toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁)) =
      i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁) := by
    change (toFib1 ≫ i1ZM).app (op ⦋0⦌) _ = _; rw [pullback.lift_fst]
  have hMapEq : ∀ {a b a' b' : ((ihom K).obj C).HomotopyCategory}
      (ha : a = a') (hb : b = b') (m : a ⟶ b),
      (mapHomotopyCategory i0).map (eqToHom ha.symm ≫ m ≫ eqToHom hb) =
        eqToHom (congrArg _ ha.symm) ≫ (mapHomotopyCategory i0).map m ≫ eqToHom (congrArg _ hb) := by
    rintro a b _ _ rfl rfl m; simp
  have hCompF : invToFib0 ⋙ mapHomotopyCategory i0 = mapHomotopyCategory i0ZM := by
    dsimp only [invToFib0]; rw [← mapHo_comp, hInvI0]
  have hCongrF := Functor.congr_hom hCompF α
  dsimp only [Functor.comp_map] at hCongrF
  have hμHom : twoCellEquiv f₀ f₀' μ.hom =
      eqToHom (hObjEq f₀).symm ≫ invToFib0.map α ≫ eqToHom (hObjEq f₀') := by
    change twoCellEquiv _ _ ((twoCellEquiv _ _).symm isoClass.hom) = _
    rw [Equiv.apply_symm_apply]; rfl
  rw [hμHom, hMapEq (hObjEq f₀) (hObjEq f₀') (invToFib0.map α), hCongrF]
  have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : ZM _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (u₁ : ZM.Edge a₁ b₁) (u₂ : ZM.Edge a₂ b₂), u₁.edge = u₂.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk u₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk u₂ := by
    rintro a₁ _ b₁ _ rfl rfl u₁ u₂ hu
    cases u₁; cases u₂; cases hu; simp
  have h1_eq := hEdgeCast (hToFib0I0 f₀) hToFib1I1 e10 e₁ he₁.symm
  have h2_eq := hEdgeCast (hToFib0I0 f₀') hToFib1I1 e20 e₂ he₂.symm
  rw [← h2_eq, ← h1_eq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc ((mapHomotopyCategory i0ZM).map α), hα]

/-- Dual comparison: two pointwise coCartesian cylinders over the same source in `M` yield an
isomorphism in `HoQCat` between their target functors. -/
private theorem exists_cocartesianCylinderIso {K C D : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    [D.Quasicategory] (M : IntervalCorrespondence C D) [IsIso M.source] [IsIso M.target]
    (hCart : IsCartesianFibration M.projection) (hCocart : IsCocartesianFibration M.projection)
    {f₀ : K ⟶ C} {f₁ f₁' : K ⟶ D}
    (c₁ : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion))
    (hc₁ : ∀ k : K _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ c₁.hom))
    (c₂ : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁' ≫ M.targetInclusion))
    (hc₂ : ∀ k : K _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ c₂.hom)) :
    let ZM := pullback ((ihom K).map M.projection) (curry (snd K (Δ[1] : SSet.{u})))
    let πM : ZM ⟶ (Δ[1] : SSet.{u}) := pullback.snd _ _
    have : InnerFibration M.projection := hCart.innerFibration
    have : InnerFibration πM :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCartesianFibration_ihom_map hCart K)).innerFibration
    have : ZM.Quasicategory := quasicategory_of_innerFibration πM
    let i0 : (ihom K).obj C ⟶ ZM :=
      pullback.lift ((ihom K).map M.sourceInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (by
          have hSrcProj : M.sourceInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
            dsimp [IntervalCorrespondence.sourceInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom K).map M.sourceInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hSrcProj, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    let i1 : (ihom K).obj D ⟶ ZM :=
      pullback.lift ((ihom K).map M.targetInclusion)
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (by
          have hTgtProj : M.targetInclusion ≫ M.projection =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
            dsimp [IntervalCorrespondence.targetInclusion]
            rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
          apply uncurry_injective
          rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
            ← Category.id_comp ((ihom K).map M.targetInclusion), uncurry_natural_right,
            uncurry_id_eq_ev, Category.assoc, hTgtProj, SSet.comp_const,
            CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
    let lift1 : (Δ[1] : SSet.{u}) ⟶ ZM :=
      pullback.lift (curry c₁.hom) (𝟙 Δ[1]) (by rw [← curry_natural_right, c₁.over, Category.id_comp])
    let lift2 : (Δ[1] : SSet.{u}) ⟶ ZM :=
      pullback.lift (curry c₂.hom) (𝟙 Δ[1]) (by rw [← curry_natural_right, c₂.over, Category.id_comp])
    ∃ θ : oneCell f₁ ≅ oneCell f₁',
      ∀ (e₁ : ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀))
          (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁)))
        (e₂ : ZM.Edge (i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀))
          (i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁'))),
        e₁.edge = SSet.yonedaEquiv lift1 →
        e₂.edge = SSet.yonedaEquiv lift2 →
        HomotopyCategory.homMk e₁ ≫
          (mapHomotopyCategory i1).map (twoCellEquiv _ _ θ.hom) = HomotopyCategory.homMk e₂ := by
  intro ZM πM _ _ _ i0 i1 lift1 lift2
  let i0ZM : correspondenceFiber πM 0 ⟶ ZM :=
    pullback.fst πM (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0))
  let i1ZM : correspondenceFiber πM 1 ⟶ ZM :=
    pullback.fst πM (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1))
  let toFib0 : (ihom K).obj C ⟶ correspondenceFiber πM 0 :=
    pullback.lift i0 (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [i0, πM]; rw [pullback.lift_snd, SSet.comp_const])
  let toFib1 : (ihom K).obj D ⟶ correspondenceFiber πM 1 :=
    pullback.lift i1 (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [i1, πM]; rw [pullback.lift_snd, SSet.comp_const])
  have hPb1 : IsPullback M.targetInclusion (stdSimplex.isTerminalObj₀.from D) M.projection
      (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)) := by
    have h1 := IsPullback.of_hasPullback M.projection
      (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1))
    exact h1.of_iso (asIso M.target).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp)
  have hToFib1_isIso : IsIso toFib1 :=
    isIso_expFiberLift (K := K) M.projection
      (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1)) M.targetInclusion hPb1
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (SSet.comp_const _ _).symm _
  have hCocartLift {g₁ : K ⟶ D} (c : M.Cylinder (f₀ ≫ M.sourceInclusion) (g₁ ≫ M.targetInclusion))
      (hc : ∀ k : K _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ c.hom))
      (hL : (Δ[1] : SSet.{u}) ⟶ ZM) (hFst : hL ≫ pullback.fst _ _ = curry c.hom) :
      IsCocartesianEdge πM hL := by
    refine (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback
        (IsPullback.of_hasPullback _ _) hL ?_)
    rw [hFst]
    refine (isCocartesianEdge_iff_shared _ _).1
      (HigherToposTheory.AdjointFunctorCategories.isCocartesianEdge_ihom_of_pointwise
        hCocart (curry c.hom) fun k ↦ ?_)
    have hk : curry c.hom ≫ evalAtVertex k M.total =
        IntervalCorrespondence.intervalEdge k ≫ c.hom := by
      change lift (SSet.const k) (𝟙 Δ[1]) ≫ uncurry (curry c.hom) = _
      rw [uncurry_curry]
    rw [hk]; exact hc k
  have hEdgeEnd {g₁ : K ⟶ D} (c : M.Cylinder (f₀ ≫ M.sourceInclusion) (g₁ ≫ M.targetInclusion))
      (hL : (Δ[1] : SSet.{u}) ⟶ ZM) (hFst : hL ≫ pullback.fst _ _ = curry c.hom)
      (hSnd : hL ≫ πM = 𝟙 Δ[1]) :
      ZM.δ 1 (SSet.yonedaEquiv hL) =
        i0ZM.app (op ⦋0⦌) (toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀)) ∧
      ZM.δ 0 (SSet.yonedaEquiv hL) =
        i1ZM.app (op ⦋0⦌) (toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D g₁)) := by
    constructor
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          ← SSet.const_comp, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h0 : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ c.hom =
            fst K Δ[0] ≫ f₀ ≫ M.sourceInclusion := by
          have hF : K ◁ stdSimplex.δ (1 : Fin 2) =
              fst K Δ[0] ≫ IntervalCorrespondence.intervalFace K 0 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atSource]
        rw [h0]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv K C f₀)) = fst K Δ[0] ≫ f₀ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv f₀
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, ← SSet.const_comp, Category.assoc, Category.assoc,
          pullback.lift_fst_assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_one_eq_const]
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          ← SSet.const_comp, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h1 : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ c.hom =
            fst K Δ[0] ≫ g₁ ≫ M.targetInclusion := by
          have hF : K ◁ stdSimplex.δ (0 : Fin 2) =
              fst K Δ[0] ≫ IntervalCorrespondence.intervalFace K 1 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atTarget]
        rw [h1]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv K D g₁)) = fst K Δ[0] ≫ g₁ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv g₁
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, ← SSet.const_comp, Category.assoc, Category.assoc,
          pullback.lift_fst_assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  let x0 := toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀)
  let y1 := toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁)
  let y2 := toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D f₁')
  let e10 : ZM.Edge (i0ZM.app (op ⦋0⦌) x0) (i1ZM.app (op ⦋0⦌) y1) :=
    ⟨SSet.yonedaEquiv lift1,
      (hEdgeEnd c₁ lift1 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEdgeEnd c₁ lift1 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  let e20 : ZM.Edge (i0ZM.app (op ⦋0⦌) x0) (i1ZM.app (op ⦋0⦌) y2) :=
    ⟨SSet.yonedaEquiv lift2,
      (hEdgeEnd c₂ lift2 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEdgeEnd c₂ lift2 (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  have hBij1 := bijective_precomp_cocartesianEdge πM e10
    (by change IsCocartesianEdge πM (SSet.yonedaEquiv.symm (SSet.yonedaEquiv lift1))
        rw [Equiv.symm_apply_apply]; exact hCocartLift c₁ hc₁ lift1 (pullback.lift_fst _ _ _))
  have hBij2 := bijective_precomp_cocartesianEdge πM e20
    (by change IsCocartesianEdge πM (SSet.yonedaEquiv.symm (SSet.yonedaEquiv lift2))
        rw [Equiv.symm_apply_apply]; exact hCocartLift c₂ hc₂ lift2 (pullback.lift_fst _ _ _))
  obtain ⟨α, hα⟩ := (hBij1 y2).2 (HomotopyCategory.homMk e20)
  obtain ⟨β, hβ⟩ := (hBij2 y1).2 (HomotopyCategory.homMk e10)
  dsimp only at hα hβ
  have hαβ : α ≫ β = 𝟙 (HomotopyCategory.mk y1) := by
    apply (hBij1 y1).1; dsimp only
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hα, hβ, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hβα : β ≫ α = 𝟙 (HomotopyCategory.mk y2) := by
    apply (hBij2 y2).1; dsimp only
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hβ, hα, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  let isoFib : HomotopyCategory.mk y1 ≅ HomotopyCategory.mk y2 := ⟨α, β, hαβ, hβα⟩
  let invToFib1 := mapHomotopyCategory (inv toFib1)
  have hObjEq (g : K ⟶ D) :
      invToFib1.obj (HomotopyCategory.mk (toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D g))) =
        functorClass g := by
    change HomotopyCategory.mk ((toFib1 ≫ inv toFib1).app (op ⦋0⦌) _) = _
    rw [IsIso.hom_inv_id]; rfl
  let isoClass : functorClass f₁ ≅ functorClass f₁' :=
    eqToIso (hObjEq f₁).symm ≪≫ invToFib1.mapIso isoFib ≪≫ eqToIso (hObjEq f₁')
  let θ : oneCell f₁ ≅ oneCell f₁' :=
    { hom := (twoCellEquiv _ _).symm isoClass.hom
      inv := (twoCellEquiv _ _).symm isoClass.inv
      hom_inv_id := (twoCellEquiv _ _).injective (by
        rw [twoCellEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, isoClass.hom_inv_id,
          twoCellEquiv_id])
      inv_hom_id := (twoCellEquiv _ _).injective (by
        rw [twoCellEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, isoClass.inv_hom_id,
          twoCellEquiv_id]) }
  refine ⟨θ, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
  have hInvI1 : inv toFib1 ≫ i1 = i1ZM := by
    have h1 : toFib1 ≫ i1ZM = i1 := pullback.lift_fst _ _ _
    rw [← h1, IsIso.inv_hom_id_assoc]
  have hToFib0I0 :
      i0ZM.app (op ⦋0⦌) (toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀)) =
      i0.app (op ⦋0⦌) (functionSpaceVertexEquiv K C f₀) := by
    change (toFib0 ≫ i0ZM).app (op ⦋0⦌) _ = _; rw [pullback.lift_fst]
  have hToFib1I1 (g : K ⟶ D) :
      i1ZM.app (op ⦋0⦌) (toFib1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D g)) =
      i1.app (op ⦋0⦌) (functionSpaceVertexEquiv K D g) := by
    change (toFib1 ≫ i1ZM).app (op ⦋0⦌) _ = _; rw [pullback.lift_fst]
  have hMapEq : ∀ {a b a' b' : ((ihom K).obj D).HomotopyCategory}
      (ha : a = a') (hb : b = b') (m : a ⟶ b),
      (mapHomotopyCategory i1).map (eqToHom ha.symm ≫ m ≫ eqToHom hb) =
        eqToHom (congrArg _ ha.symm) ≫ (mapHomotopyCategory i1).map m ≫ eqToHom (congrArg _ hb) := by
    rintro a b _ _ rfl rfl m; simp
  have hCompF : invToFib1 ⋙ mapHomotopyCategory i1 = mapHomotopyCategory i1ZM := by
    dsimp only [invToFib1]; rw [← mapHo_comp, hInvI1]
  have hCongrF := Functor.congr_hom hCompF α
  dsimp only [Functor.comp_map] at hCongrF
  have hθHom : twoCellEquiv f₁ f₁' θ.hom =
      eqToHom (hObjEq f₁).symm ≫ invToFib1.map α ≫ eqToHom (hObjEq f₁') := by
    change twoCellEquiv _ _ ((twoCellEquiv _ _).symm isoClass.hom) = _
    rw [Equiv.apply_symm_apply]; rfl
  rw [hθHom, hMapEq (hObjEq f₁) (hObjEq f₁') (invToFib1.map α), hCongrF]
  have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : ZM _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (u₁ : ZM.Edge a₁ b₁) (u₂ : ZM.Edge a₂ b₂), u₁.edge = u₂.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk u₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk u₂ := by
    rintro a₁ _ b₁ _ rfl rfl u₁ u₂ hu
    cases u₁; cases u₂; cases hu; simp
  have h1_eq := hEdgeCast hToFib0I0 (hToFib1I1 f₁) e10 e₁ he₁.symm
  have h2_eq := hEdgeCast hToFib0I0 (hToFib1I1 f₁') e20 e₂ he₂.symm
  rw [← h2_eq, ← h1_eq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (HomotopyCategory.homMk e10), hα]

/-- Simultaneous unit transformation `η` (with `η.IsUnit`) and unit triangle `T` on an interval
correspondence with isomorphic source and target. -/
private theorem exists_isUnit_triangle_of_isIso_source {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (M : IntervalCorrespondence C D) [IsIso M.source] [IsIso M.target]
    (hCart : IsCartesianFibration M.projection) {f : C ⟶ D} {g : D ⟶ C}
    (F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hF : ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ F.hom))
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hG : ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ G.hom)) :
    ∃ (η : AdjunctionUnitTransformation f g) (_ : η.IsUnit)
      (T : C ⊗ (Δ[2] : SSet.{u}) ⟶ M.total),
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ T = f ▷ (Δ[1] : SSet.{u}) ≫ G.hom ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom ∧
      T ≫ M.projection = snd C Δ[2] ≫ stdSimplex.σ (0 : Fin 2) ∧
      η.h ≫ M.sourceInclusion = C ◁ stdSimplex.δ (2 : Fin 3) ≫ T := by
  have : InnerFibration M.projection := hCart.innerFibration
  have : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  obtain ⟨η, T, h₀, h₁, hOver, h₂⟩ :=
    exists_adjunctionUnitTransformation_of_isIso_source M hCart f g F G hG
  let B := IntervalCorrespondence.homotopyAdjunction F hF G hG
  have key (x : C _⦋0⦌) : B.unit.app (HomotopyCategory.mk x) =
      HomotopyCategory.homMk (η.component x) := by
    let t : Edge.CompStruct ((η.component x).map M.sourceInclusion)
        (G.edge (f.app (op ⦋0⦌) x)) (F.edge x) := by
      refine vertexEvaluation_compStruct x T ?_ ?_ ?_
      · rw [← h₂, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, η.component_yoneda]
        exact vertexEvaluation_postcomp x η.h _
      · rw [h₀, G.yonedaEquiv_symm_edge]
        exact vertexEvaluation_whiskerRight x f G.hom
      · rw [h₁, F.yonedaEquiv_symm_edge]
        rfl
    refine (IntervalCorrespondence.representsRight G hG (HomotopyCategory.mk x)
      (HomotopyCategory.mk (f.app (op ⦋0⦌) x))).1 ?_
    dsimp only
    rw [IntervalCorrespondence.rightHomotopyTrans_app]
    exact (IntervalCorrespondence.homotopyAdjunction_unit_app F hF G hG x).trans
      (HomotopyCategory.homMk_comp_homMk t).symm
  have hM' := M.isCocartesianFibration_of_associatedLeft ⟨F, hF⟩
  let N : QuasicategoryAdjunction C D :=
    { M with
      sourceQuasicategory := inferInstance
      targetQuasicategory := inferInstance
      cartesian := hCart
      cocartesian := hM' }
  have hfg : IsQuasicategoryLeftAdjoint f g := ⟨N, ⟨F, hF⟩, ⟨G, hG⟩⟩
  have hη : η.IsUnit := hfg.isUnit_of_bijective_component_comp η fun x y ↦ by
    convert! (B.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk y)).bijective using 1
    funext φ
    exact ((B.homEquiv_unit _ _ _).trans (congrArg (· ≫ (mapHomotopyCategory g).map φ) (key x))).symm
  exact ⟨η, hη, T, h₀, h₁, hOver, h₂⟩

private theorem postcompose_component_yoneda {K C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (k : K ⟶ C) :
    SSet.yonedaEquiv.symm
      (((η.postcompose K).component (functionSpaceVertexEquiv K C k)).edge) =
      curry ((k ▷ (Δ[1] : SSet.{u})) ≫ η.h) := by
  have hPostH : (η.postcompose K).h = (simplicialHomotopyPostcompose K η).h := rfl
  rw [AdjunctionUnitTransformation.component_yoneda, hPostH]
  dsimp only [simplicialHomotopyPostcompose, simplicialHomotopyOfCylinder]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc]
  congr 1

/-! #### Modular 2-simplex pullback helpers for an edge `e : Edge v w` of `rTopOverSpaces` -/

private def edgeBaseOp {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  SSet.yonedaEquiv.symm (opEdge (e.map rTopOverSpacesProjection.{u})).edge

private theorem isCartesianEdge_of_isPullback_fwd {X' X S' S : SSet.{u}}
    {a : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback a p' p g) (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X') (he : IsCartesianEdge p' e) :
    IsCartesianEdge p (e ≫ a) := by
  apply hp.isCartesianEdge_of_isLocallyCartesianEdge
  rw [← isLocallyCartesianEdge_iff_of_isPullback pb]
  exact he.isLocallyCartesianEdge

private theorem edgeBaseOp_zero {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    edgeEndpointPoint (edgeBaseOp e) 0 = SSet.const (opObjEquiv.symm (vertexBase w)) := by
  rw [edgeEndpointPoint_zero]
  dsimp only [edgeBaseOp]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact (opEdge (e.map rTopOverSpacesProjection.{u})).src_eq

private theorem edgeBaseOp_one {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    edgeEndpointPoint (edgeBaseOp e) 1 = SSet.const (opObjEquiv.symm (vertexBase v)) := by
  rw [edgeEndpointPoint_one]
  dsimp only [edgeBaseOp]
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact (opEdge (e.map rTopOverSpacesProjection.{u})).tgt_eq

private def edgeCorrP {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    IntervalCorrespondence (rTopFiber (vertexBase w)) (rTopFiber (vertexBase v)) :=
  edgeCorr (edgeBaseOp e) (edgeBaseOp_zero e) (edgeBaseOp_one e)

private theorem edgeOpTwoSimplex_v0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    twoSimplexVertex (0 : Fin 3) ≫ overSpacesEdgeOpTwoSimplex e = spacesRTopOpPoint.{u} := by
  have h0 : twoSimplexVertex (0 : Fin 3) = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  rw [h0, Category.assoc, overSpacesEdgeOpTwoSimplex_δ2 e, ← edgeEndpointPoint_zero]
  exact vertexOpEdge_zero w

private theorem edgeOpTwoSimplex_v1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    twoSimplexVertex (1 : Fin 3) ≫ overSpacesEdgeOpTwoSimplex e =
      SSet.const (opObjEquiv.symm (vertexBase w)) := by
  have h1 : twoSimplexVertex (1 : Fin 3) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  rw [h1, Category.assoc, overSpacesEdgeOpTwoSimplex_δ2 e, ← edgeEndpointPoint_one]
  exact vertexOpEdge_one w

private theorem edgeOpTwoSimplex_v2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    twoSimplexVertex (2 : Fin 3) ≫ overSpacesEdgeOpTwoSimplex e =
      SSet.const (opObjEquiv.symm (vertexBase v)) := by
  have h2 : twoSimplexVertex (2 : Fin 3) = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  rw [h2, Category.assoc, overSpacesEdgeOpTwoSimplex_δ1 e, ← edgeEndpointPoint_one]
  exact vertexOpEdge_one v

private abbrev edgeTotal {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) : SSet.{u + 2} :=
  pullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)

private abbrev edgeProj {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    edgeTotal e ⟶ (Δ[2] : SSet.{u + 2}) :=
  pullback.snd rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)

private theorem edgeProj_cart {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    IsCartesianFibration (edgeProj e) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    isCartesianFibration_rTopUniversalProjection.{u}

private theorem edgeProj_cocart {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    IsCocartesianFibration (edgeProj e) :=
  isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    isCocartesianFibration_rTopUniversalProjection.{u}

private abbrev edgeExp {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) : SSet.{u + 2} :=
  pullback ((ihom spacesLifted.{u}).map (edgeProj e)) (curry (snd spacesLifted.{u} (Δ[2] : SSet.{u + 2})))

private abbrev edgeExpProj {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    edgeExp e ⟶ (Δ[2] : SSet.{u + 2}) :=
  pullback.snd _ _

private theorem edgeExpProj_cart {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    IsCartesianFibration (edgeExpProj e) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (isCartesianFibration_ihom_map (edgeProj_cart e) spacesLifted.{u})

private instance edgeExpProj_inner {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    InnerFibration (edgeExpProj e) :=
  (edgeExpProj_cart e).innerFibration

private instance edgeExp_quasicategory {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (edgeExp e).Quasicategory :=
  quasicategory_of_innerFibration (edgeExpProj e)

private abbrev expCorr {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D) : SSet.{u + 2} :=
  pullback ((ihom spacesLifted.{u}).map M.projection)
    (curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2})))

private theorem expCorr_quasicategory {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D)
    (hCart : IsCartesianFibration M.projection) : (expCorr M).Quasicategory := by
  have : InnerFibration (pullback.snd ((ihom spacesLifted.{u}).map M.projection)
      (curry (snd spacesLifted.{u} (Δ[1] : SSet.{u + 2})))) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_ihom_map hCart spacesLifted.{u})).innerFibration
  exact quasicategory_of_innerFibration (pullback.snd _ _)

private def expI0 {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D) :
    (ihom spacesLifted.{u}).obj C ⟶ expCorr M :=
  pullback.lift ((ihom spacesLifted.{u}).map M.sourceInclusion)
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (by
      have hSrcProj : M.sourceInclusion ≫ M.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
        dsimp [IntervalCorrespondence.sourceInclusion]
        rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
        ← Category.id_comp ((ihom spacesLifted.{u}).map M.sourceInclusion), uncurry_natural_right,
        uncurry_id_eq_ev, Category.assoc, hSrcProj, SSet.comp_const,
        CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])

private def expI1 {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D) :
    (ihom spacesLifted.{u}).obj D ⟶ expCorr M :=
  pullback.lift ((ihom spacesLifted.{u}).map M.targetInclusion)
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (by
      have hTgtProj : M.targetInclusion ≫ M.projection =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
        dsimp [IntervalCorrespondence.targetInclusion]
        rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
        ← Category.id_comp ((ihom spacesLifted.{u}).map M.targetInclusion), uncurry_natural_right,
        uncurry_id_eq_ev, Category.assoc, hTgtProj, SSet.comp_const,
        CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])

private def expMkEdge {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D)
    {f₀ : spacesLifted.{u} ⟶ C} {f₁ : spacesLifted.{u} ⟶ D}
    (c : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion)) :
    (expCorr M).Edge
      ((expI0 M).app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} C f₀))
      ((expI1 M).app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} D f₁)) :=
  let liftC : (Δ[1] : SSet.{u + 2}) ⟶ expCorr M :=
    pullback.lift (curry c.hom) (𝟙 Δ[1]) (by rw [← curry_natural_right, c.over, Category.id_comp])
  { edge := SSet.yonedaEquiv liftC
    src_eq := by
      change (expCorr M).δ 1 (SSet.yonedaEquiv liftC) =
        (expI0 M).app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} C f₀)
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          Category.assoc, expI0, pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h0 : (spacesLifted.{u} ◁ stdSimplex.δ (1 : Fin 2)) ≫ c.hom =
            fst spacesLifted.{u} Δ[0] ≫ f₀ ≫ M.sourceInclusion := by
          have hF : spacesLifted.{u} ◁ stdSimplex.δ (1 : Fin 2) =
              fst spacesLifted.{u} Δ[0] ≫ IntervalCorrespondence.intervalFace spacesLifted.{u} 0 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atSource]
        rw [h0]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv spacesLifted.{u} C f₀)) =
            fst spacesLifted.{u} Δ[0] ≫ f₀ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv f₀
        rw [hV, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, Category.assoc, expI0, pullback.lift_snd, SSet.comp_const,
          stdSimplex.δ_one_eq_const]
    tgt_eq := by
      change (expCorr M).δ 0 (SSet.yonedaEquiv liftC) =
        (expI1 M).app (op ⦋0⦌) (functionSpaceVertexEquiv spacesLifted.{u} D f₁)
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          Category.assoc, expI1, pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h1 : (spacesLifted.{u} ◁ stdSimplex.δ (0 : Fin 2)) ≫ c.hom =
            fst spacesLifted.{u} Δ[0] ≫ f₁ ≫ M.targetInclusion := by
          have hF : spacesLifted.{u} ◁ stdSimplex.δ (0 : Fin 2) =
              fst spacesLifted.{u} Δ[0] ≫ IntervalCorrespondence.intervalFace spacesLifted.{u} 1 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atTarget]
        rw [h1]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv spacesLifted.{u} D f₁)) =
            fst spacesLifted.{u} Δ[0] ≫ f₁ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv f₁
        rw [hV, Category.assoc]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, SSet.yonedaEquiv_symm_zero,
          ← SSet.const_comp, Category.assoc, expI1, pullback.lift_snd, SSet.comp_const,
          stdSimplex.δ_zero_eq_const] }

private def preRightCyl {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D) {g : D ⟶ C}
    (G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion) (f : spacesLifted.{u} ⟶ D) :
    M.Cylinder ((f ≫ g) ≫ M.sourceInclusion) (f ≫ M.targetInclusion) where
  hom := (f ▷ Δ[1]) ≫ G.hom
  over := by rw [Category.assoc, G.over, whiskerRight_snd]
  atSource := by
    have h0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ f ▷ Δ[1] =
        f ≫ IntervalCorrespondence.intervalFace D 0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
    rw [← Category.assoc, h0, Category.assoc, G.atSource, Category.assoc]
  atTarget := by
    have h1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ f ▷ Δ[1] =
        f ≫ IntervalCorrespondence.intervalFace D 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
    rw [← Category.assoc, h1, Category.assoc, G.atTarget]

private def preLeftCyl {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D) {f' : C ⟶ D}
    (F : M.Cylinder M.sourceInclusion (f' ≫ M.targetInclusion)) (f : spacesLifted.{u} ⟶ C) :
    M.Cylinder (f ≫ M.sourceInclusion) ((f ≫ f') ≫ M.targetInclusion) where
  hom := (f ▷ Δ[1]) ≫ F.hom
  over := by rw [Category.assoc, F.over, whiskerRight_snd]
  atSource := by
    have h0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ f ▷ Δ[1] =
        f ≫ IntervalCorrespondence.intervalFace C 0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
    rw [← Category.assoc, h0, Category.assoc, F.atSource]
  atTarget := by
    have h1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ f ▷ Δ[1] =
        f ≫ IntervalCorrespondence.intervalFace C 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
    rw [← Category.assoc, h1, Category.assoc, F.atTarget, Category.assoc]

private def castEdge {X : SSet.{u}} {a₁ a₂ b₁ b₂ : X _⦋0⦌} (u : X.Edge a₁ b₁)
    (ha : a₁ = a₂) (hb : b₁ = b₂) : X.Edge a₂ b₂ :=
  ⟨u.edge, u.src_eq.trans ha, u.tgt_eq.trans hb⟩

private theorem homMk_castEdge {X : SSet.{u}} {a₁ a₂ b₁ b₂ : X _⦋0⦌} (u : X.Edge a₁ b₁)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    HomotopyCategory.homMk (castEdge u ha hb) =
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk u ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private def edgeFib0E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    rTopSpacesFiber.{u} ⟶ edgeTotal e :=
  pullback.lift (pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u})
    (stdSimplex.isTerminalObj₀.from _ ≫ twoSimplexVertex 0) (by
      rw [Category.assoc, edgeOpTwoSimplex_v0 e, pullback.condition]
      exact congrArg (· ≫ spacesRTopOpPoint.{u}) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private def edgeFib1E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    rTopFiber (vertexBase w) ⟶ edgeTotal e :=
  pullback.lift (pullback.fst rTopUniversalProjection.{u} (SSet.const (opObjEquiv.symm (vertexBase w))))
    (stdSimplex.isTerminalObj₀.from _ ≫ twoSimplexVertex 1) (by
      rw [Category.assoc, edgeOpTwoSimplex_v1 e, pullback.condition]
      exact congrArg (· ≫ SSet.const (opObjEquiv.symm (vertexBase w)))
        (stdSimplex.isTerminalObj₀.hom_ext _ _))

private def edgeFib2E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    rTopFiber (vertexBase v) ⟶ edgeTotal e :=
  pullback.lift (pullback.fst rTopUniversalProjection.{u} (SSet.const (opObjEquiv.symm (vertexBase v))))
    (stdSimplex.isTerminalObj₀.from _ ≫ twoSimplexVertex 2) (by
      rw [Category.assoc, edgeOpTwoSimplex_v2 e, pullback.condition]
      exact congrArg (· ≫ SSet.const (opObjEquiv.symm (vertexBase v)))
        (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem edgePbFib0E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    IsPullback (edgeFib0E e) (stdSimplex.isTerminalObj₀.from _) (edgeProj e) (twoSimplexVertex 0) := by
  have hPbU := IsPullback.of_hasPullback rTopUniversalProjection.{u} spacesRTopOpPoint.{u}
  have hPbσ := IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)
  have hComp : IsPullback (pullback.fst (edgeProj e) (twoSimplexVertex 0) ≫ pullback.fst _ _)
      (pullback.snd (edgeProj e) (twoSimplexVertex 0)) rTopUniversalProjection.{u}
      (twoSimplexVertex 0 ≫ overSpacesEdgeOpTwoSimplex e) :=
    (IsPullback.of_hasPullback (edgeProj e) (twoSimplexVertex 0)).paste_horiz hPbσ
  have hComp' : IsPullback (pullback.fst (edgeProj e) (twoSimplexVertex 0) ≫ pullback.fst _ _)
      (pullback.snd (edgeProj e) (twoSimplexVertex 0)) rTopUniversalProjection.{u}
      spacesRTopOpPoint.{u} :=
    edgeOpTwoSimplex_v0 e ▸ hComp
  let iso := hPbU.isoIsPullback _ _ hComp'
  have hEq : edgeFib0E e = iso.hom ≫ pullback.fst (edgeProj e) (twoSimplexVertex 0) := by
    apply pullback.hom_ext
    · rw [edgeFib0E, pullback.lift_fst, Category.assoc]
      exact (hPbU.isoIsPullback_hom_fst _ _ hComp').symm
    · rw [edgeFib0E, pullback.lift_snd, Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ twoSimplexVertex 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hEq]
  exact (IsPullback.of_hasPullback (edgeProj e) (twoSimplexVertex 0)).of_iso iso.symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp)

private def edgeMkK {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) {F : SSet.{u + 2}}
    (i : Fin 3) (fibE : F ⟶ edgeTotal e)
    (hFib : fibE ≫ edgeProj e = stdSimplex.isTerminalObj₀.from F ≫ twoSimplexVertex i) :
    (ihom spacesLifted.{u}).obj F ⟶ edgeExp e :=
  pullback.lift ((ihom spacesLifted.{u}).map fibE)
    (stdSimplex.isTerminalObj₀.from _ ≫ twoSimplexVertex i) (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
        ← Category.id_comp ((ihom spacesLifted.{u}).map fibE), uncurry_natural_right,
        uncurry_id_eq_ev, Category.assoc, hFib, CartesianMonoidalCategory.whiskerLeft_snd,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ twoSimplexVertex i) (stdSimplex.isTerminalObj₀.hom_ext _ _))

private def edgeK0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (ihom spacesLifted.{u}).obj rTopSpacesFiber.{u} ⟶ edgeExp e :=
  edgeMkK e 0 (edgeFib0E e) (pullback.lift_snd _ _ _)

private def edgeK1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (ihom spacesLifted.{u}).obj (rTopFiber (vertexBase w)) ⟶ edgeExp e :=
  edgeMkK e 1 (edgeFib1E e) (pullback.lift_snd _ _ _)

private def edgeK2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (ihom spacesLifted.{u}).obj (rTopFiber (vertexBase v)) ⟶ edgeExp e :=
  edgeMkK e 2 (edgeFib2E e) (pullback.lift_snd _ _ _)

private def edgeFace2E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (vertexCorr w).total ⟶ edgeTotal e :=
  pullback.lift (pullback.fst rTopUniversalProjection.{u} (vertexOpEdge w))
    ((vertexCorr w).projection ≫ stdSimplex.δ (2 : Fin 3)) (by
      rw [Category.assoc, overSpacesEdgeOpTwoSimplex_δ2 e]; exact pullback.condition)

private def edgeFace1E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (vertexCorr v).total ⟶ edgeTotal e :=
  pullback.lift (pullback.fst rTopUniversalProjection.{u} (vertexOpEdge v))
    ((vertexCorr v).projection ≫ stdSimplex.δ (1 : Fin 3)) (by
      rw [Category.assoc, overSpacesEdgeOpTwoSimplex_δ1 e]; exact pullback.condition)

private def edgeFace0E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (edgeCorrP e).total ⟶ edgeTotal e :=
  pullback.lift (pullback.fst rTopUniversalProjection.{u} (edgeBaseOp e))
    ((edgeCorrP e).projection ≫ stdSimplex.δ (0 : Fin 3)) (by
      rw [Category.assoc, overSpacesEdgeOpTwoSimplex_δ0 e]; exact pullback.condition)

private def edgeMkFaceZ {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    {C D : SSet.{u + 2}} (M : IntervalCorrespondence C D) (i : Fin 3)
    (fE : M.total ⟶ edgeTotal e) (hfE : fE ≫ edgeProj e = M.projection ≫ stdSimplex.δ i) :
    expCorr M ⟶ edgeExp e :=
  pullback.lift (pullback.fst _ _ ≫ (ihom spacesLifted.{u}).map fE)
    (pullback.snd _ _ ≫ stdSimplex.δ i) (by
      rw [Category.assoc, ← (ihom spacesLifted.{u}).map_comp, hfE, (ihom spacesLifted.{u}).map_comp,
        pullback.condition_assoc]
      apply uncurry_injective
      rw [← Category.assoc (pullback.snd _ _), uncurry_natural_right, uncurry_natural_left,
        uncurry_curry, uncurry_natural_left, uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerLeft_snd,
        Category.assoc])

private def edgeJ2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expCorr (vertexCorr w) ⟶ edgeExp e :=
  edgeMkFaceZ e (vertexCorr w) 2 (edgeFace2E e) (pullback.lift_snd _ _ _)

private def edgeJ1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expCorr (vertexCorr v) ⟶ edgeExp e :=
  edgeMkFaceZ e (vertexCorr v) 1 (edgeFace1E e) (pullback.lift_snd _ _ _)

private def edgeJ0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expCorr (edgeCorrP e) ⟶ edgeExp e :=
  edgeMkFaceZ e (edgeCorrP e) 0 (edgeFace0E e) (pullback.lift_snd _ _ _)

private theorem edgeFace2_src {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (vertexCorr w).sourceInclusion ≫ edgeFace2E e = edgeFib0E e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeFace2E, edgeFib0E, pullback.lift_fst, pullback.lift_fst]
    exact edgeCorr_sourceInclusion_fst _ _ _
  · rw [Category.assoc, edgeFace2E, edgeFib0E, pullback.lift_snd, pullback.lift_snd,
      ← Category.assoc]
    dsimp only [IntervalCorrespondence.sourceInclusion, vertexCorr, edgeCorr]
    rw [Category.assoc, Category.assoc, pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem edgeFace2_tgt {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (vertexCorr w).targetInclusion ≫ edgeFace2E e = edgeFib1E e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeFace2E, edgeFib1E, pullback.lift_fst, pullback.lift_fst]
    exact edgeCorr_targetInclusion_fst _ _ _
  · rw [Category.assoc, edgeFace2E, edgeFib1E, pullback.lift_snd, pullback.lift_snd,
      ← Category.assoc]
    dsimp only [IntervalCorrespondence.targetInclusion, vertexCorr, edgeCorr]
    rw [Category.assoc, Category.assoc, pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem edgeFace1_src {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (vertexCorr v).sourceInclusion ≫ edgeFace1E e = edgeFib0E e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeFace1E, edgeFib0E, pullback.lift_fst, pullback.lift_fst]
    exact edgeCorr_sourceInclusion_fst _ _ _
  · rw [Category.assoc, edgeFace1E, edgeFib0E, pullback.lift_snd, pullback.lift_snd,
      ← Category.assoc]
    dsimp only [IntervalCorrespondence.sourceInclusion, vertexCorr, edgeCorr]
    rw [Category.assoc, Category.assoc, pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem edgeFace1_tgt {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (vertexCorr v).targetInclusion ≫ edgeFace1E e = edgeFib2E e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeFace1E, edgeFib2E, pullback.lift_fst, pullback.lift_fst]
    exact edgeCorr_targetInclusion_fst _ _ _
  · rw [Category.assoc, edgeFace1E, edgeFib2E, pullback.lift_snd, pullback.lift_snd,
      ← Category.assoc]
    dsimp only [IntervalCorrespondence.targetInclusion, vertexCorr, edgeCorr]
    rw [Category.assoc, Category.assoc, pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem edgeFace0_src {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (edgeCorrP e).sourceInclusion ≫ edgeFace0E e = edgeFib1E e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeFace0E, edgeFib1E, pullback.lift_fst, pullback.lift_fst]
    exact edgeCorr_sourceInclusion_fst _ _ _
  · rw [Category.assoc, edgeFace0E, edgeFib1E, pullback.lift_snd, pullback.lift_snd,
      ← Category.assoc]
    dsimp only [IntervalCorrespondence.sourceInclusion, edgeCorrP, edgeCorr]
    rw [Category.assoc, Category.assoc, pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem edgeFace0_tgt {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (edgeCorrP e).targetInclusion ≫ edgeFace0E e = edgeFib2E e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeFace0E, edgeFib2E, pullback.lift_fst, pullback.lift_fst]
    exact edgeCorr_targetInclusion_fst _ _ _
  · rw [Category.assoc, edgeFace0E, edgeFib2E, pullback.lift_snd, pullback.lift_snd,
      ← Category.assoc]
    dsimp only [IntervalCorrespondence.targetInclusion, edgeCorrP, edgeCorr]
    rw [Category.assoc, Category.assoc, pullback.condition_assoc, SSet.comp_const, SSet.const_comp]
    rfl

private theorem edgeI0w_j2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expI0 (vertexCorr w) ≫ edgeJ2 e = edgeK0 e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeJ2, edgeMkFaceZ, edgeK0, edgeMkK, expI0,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      ← (ihom spacesLifted.{u}).map_comp, edgeFace2_src]
  · rw [Category.assoc, edgeJ2, edgeMkFaceZ, edgeK0, edgeMkK, expI0,
      pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp,
      SSet.comp_const]; rfl

private theorem edgeI1w_j2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expI1 (vertexCorr w) ≫ edgeJ2 e = edgeK1 e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeJ2, edgeMkFaceZ, edgeK1, edgeMkK, expI1,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      ← (ihom spacesLifted.{u}).map_comp, edgeFace2_tgt]
  · rw [Category.assoc, edgeJ2, edgeMkFaceZ, edgeK1, edgeMkK, expI1,
      pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp,
      SSet.comp_const]; rfl

private theorem edgeI0v_j1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expI0 (vertexCorr v) ≫ edgeJ1 e = edgeK0 e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeJ1, edgeMkFaceZ, edgeK0, edgeMkK, expI0,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      ← (ihom spacesLifted.{u}).map_comp, edgeFace1_src]
  · rw [Category.assoc, edgeJ1, edgeMkFaceZ, edgeK0, edgeMkK, expI0,
      pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp,
      SSet.comp_const]; rfl

private theorem edgeI1v_j1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expI1 (vertexCorr v) ≫ edgeJ1 e = edgeK2 e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeJ1, edgeMkFaceZ, edgeK2, edgeMkK, expI1,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      ← (ihom spacesLifted.{u}).map_comp, edgeFace1_tgt]
  · rw [Category.assoc, edgeJ1, edgeMkFaceZ, edgeK2, edgeMkK, expI1,
      pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp,
      SSet.comp_const]; rfl

private theorem edgeI0p_j0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expI0 (edgeCorrP e) ≫ edgeJ0 e = edgeK1 e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeJ0, edgeMkFaceZ, edgeK1, edgeMkK, expI0,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      ← (ihom spacesLifted.{u}).map_comp, edgeFace0_src]
  · rw [Category.assoc, edgeJ0, edgeMkFaceZ, edgeK1, edgeMkK, expI0,
      pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp,
      SSet.comp_const]; rfl

private theorem edgeI1p_j0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    expI1 (edgeCorrP e) ≫ edgeJ0 e = edgeK2 e := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgeJ0, edgeMkFaceZ, edgeK2, edgeMkK, expI1,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
      ← (ihom spacesLifted.{u}).map_comp, edgeFace0_tgt]
  · rw [Category.assoc, edgeJ0, edgeMkFaceZ, edgeK2, edgeMkK, expI1,
      pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd, SSet.const_comp,
      SSet.comp_const]; rfl

private theorem squareToTwoSimplex_t1 :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      squareToTwoSimplex.{u} = stdSimplex.δ (0 : Fin 3) := by
  dsimp only [squareToTwoSimplex]
  change leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
    cylinderToPrefixJoin (Δ[1] : SSet.{u + 2}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom = _
  rw [← Category.assoc, leftCylinderEndpoint_one_cylinderToPrefixJoin,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k <;> rfl

private theorem squareToTwoSimplex_t0 :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      squareToTwoSimplex.{u} = stdSimplex.isTerminalObj₀.from _ ≫ twoSimplexVertex 0 := by
  dsimp only [squareToTwoSimplex]
  change leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
    cylinderToPrefixJoin (Δ[1] : SSet.{u + 2}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom = _
  rw [← Category.assoc, leftCylinderEndpoint_zero_cylinderToPrefixJoin, Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  congr 1
  apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl

private theorem stdSimplex_edge_ext {m : ℕ} (a b : (Δ[1] : SSet.{u}) ⟶ Δ[m])
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ a = stdSimplex.δ (0 : Fin 2) ≫ b) : a = b := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun k ↦ ?_
  fin_cases k
  · have := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv u)) h0
    rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at this
  · have := congrArg (fun u ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv u)) h1
    rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at this

private theorem squareToTwoSimplex_s0 :
    lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      squareToTwoSimplex.{u} = stdSimplex.δ (2 : Fin 3) := by
  apply stdSimplex_edge_ext
  · have hEq : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, hEq, Category.assoc, squareToTwoSimplex_t0, ← Category.assoc]
    have hT : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hT, Category.id_comp]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  · have hEq : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, hEq, Category.assoc, squareToTwoSimplex_t1]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl

private theorem squareToTwoSimplex_s1 :
    lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      squareToTwoSimplex.{u} = stdSimplex.δ (1 : Fin 3) := by
  apply stdSimplex_edge_ext
  · have hEq : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        stdSimplex.δ (0 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, hEq, Category.assoc, squareToTwoSimplex_t0, ← Category.assoc]
    have hT : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hT, Category.id_comp]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl
  · have hEq : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        stdSimplex.δ (0 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, hEq, Category.assoc, squareToTwoSimplex_t1]
    apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl

private def edgeSwapSq {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    spacesLifted.{u} ⊗ ((Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2})) ⟶
      (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} :=
  lift (snd _ _ ≫ fst Δ[1] Δ[1])
    (lift (fst _ _) (snd _ _ ≫ snd Δ[1] Δ[1] ≫ SSet.yonedaEquiv.symm (opEdge e).edge))

private theorem edgeSwapSq_base {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    edgeSwapSq e ≫ shapeBaseCylinder.{u} =
      snd spacesLifted.{u} (Δ[1] ⊗ Δ[1]) ≫ squareToTwoSimplex.{u} ≫ overSpacesEdgeOpTwoSimplex e := by
  dsimp only [edgeSwapSq, shapeBaseCylinder]
  have h1 : lift (snd spacesLifted.{u} (Δ[1] ⊗ Δ[1]) ≫ fst Δ[1] Δ[1])
        (lift (fst spacesLifted.{u} (Δ[1] ⊗ Δ[1]))
          (snd spacesLifted.{u} (Δ[1] ⊗ Δ[1]) ≫ snd Δ[1] Δ[1] ≫
            SSet.yonedaEquiv.symm (opEdge e).edge)) ≫
      ((Δ[1] : SSet.{u + 2}) ◁ snd spacesLifted.{u} rTopOverSpaces.{u}.op) =
      snd spacesLifted.{u} (Δ[1] ⊗ Δ[1]) ≫
        ((Δ[1] : SSet.{u + 2}) ◁ SSet.yonedaEquiv.symm (opEdge e).edge) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, h1, Category.assoc]
  exact congrArg (snd _ _ ≫ ·) (edge_rTopOverSpacesOpCylinder e)

private def edgeL_E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    spacesLifted.{u} ⊗ ((Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2})) ⟶ edgeTotal e :=
  pullback.lift (edgeSwapSq e ≫ shapeCocartesianLift.{u})
    (snd spacesLifted.{u} (Δ[1] ⊗ Δ[1]) ≫ squareToTwoSimplex.{u}) (by
      rw [Category.assoc, shapeCocartesianLift_proj, edgeSwapSq_base, Category.assoc])

private def edgeR_E {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    spacesLifted.{u} ⊗ ((Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2})) ⟶ edgeTotal e :=
  pullback.lift (edgeSwapSq e ≫ shapeCartesianLift.{u})
    (snd spacesLifted.{u} (Δ[1] ⊗ Δ[1]) ≫ squareToTwoSimplex.{u}) (by
      rw [Category.assoc, shapeCartesianLift_proj, edgeSwapSq_base, Category.assoc])

private def edgeR_sq {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ edgeExp e :=
  pullback.lift (curry (edgeR_E e)) squareToTwoSimplex.{u} (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      edgeR_E, pullback.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd])

private theorem edgeOp_src {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge e).edge =
      SSet.const (opObjEquiv.symm w) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact (opEdge e).src_eq

private theorem edgeOp_tgt {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (opEdge e).edge =
      SSet.const (opObjEquiv.symm v) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact (opEdge e).tgt_eq

/-- The `t = 1` face of `edgeL_E e`, as an `(edgeCorrP e)`-cylinder from `ℓ_w` to `ℓ_v`. -/
private def edgeL1Cyl {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (edgeCorrP e).Cylinder (vertexLeftFun w ≫ (edgeCorrP e).sourceInclusion)
      (vertexLeftFun v ≫ (edgeCorrP e).targetInclusion) where
  hom := pullback.lift
    ((spacesLifted.{u} ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫
      edgeSwapSq e ≫ shapeCocartesianLift.{u})
    (snd spacesLifted.{u} Δ[1])
    (by
      rw [Category.assoc, Category.assoc, shapeCocartesianLift_proj, edgeSwapSq_base,
        ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
        ← Category.assoc (lift _ _), squareToTwoSimplex_t1, overSpacesEdgeOpTwoSimplex_δ0 e]; rfl)
  over := pullback.lift_snd _ _ _
  atSource := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [edgeCorrP]; rw [edgeCorr_sourceInclusion_fst]
      dsimp only [vertexLeftFun]; rw [pullback.lift_fst]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace, edgeSwapSq, leftCylinderEndpoint, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalFace, edgeSwapSq, leftCylinderEndpoint, vertexSlice]
        · simp only [Category.assoc, lift_snd_assoc, lift_snd, IntervalCorrespondence.intervalFace,
            edgeSwapSq, leftCylinderEndpoint, vertexSlice, whiskerLeft_snd_assoc, SSet.comp_const,
            Category.id_comp]
          have h0 : SSet.const (X := spacesLifted.{u}) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
              stdSimplex.isTerminalObj₀.from spacesLifted.{u} ≫ stdSimplex.δ (1 : Fin 2) := by
            rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [h0, Category.assoc, edgeOp_src e, SSet.comp_const]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      change _ = (vertexLeftFun w ≫ (edgeCorrP e).sourceInclusion) ≫ (edgeCorrP e).projection
      dsimp only [IntervalCorrespondence.sourceInclusion, edgeCorrP, edgeCorr]
      rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]
  atTarget := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [edgeCorrP]; rw [edgeCorr_targetInclusion_fst]
      dsimp only [vertexLeftFun]; rw [pullback.lift_fst]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace, edgeSwapSq, leftCylinderEndpoint, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalFace, edgeSwapSq, leftCylinderEndpoint, vertexSlice]
        · simp only [Category.assoc, lift_snd_assoc, lift_snd, IntervalCorrespondence.intervalFace,
            edgeSwapSq, leftCylinderEndpoint, vertexSlice, whiskerLeft_snd_assoc, SSet.comp_const,
            Category.id_comp]
          have h1 : SSet.const (X := spacesLifted.{u}) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
              stdSimplex.isTerminalObj₀.from spacesLifted.{u} ≫ stdSimplex.δ (0 : Fin 2) := by
            rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [h1, Category.assoc, edgeOp_tgt e, SSet.comp_const]
    · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
      change _ = (vertexLeftFun v ≫ (edgeCorrP e).targetInclusion) ≫ (edgeCorrP e).projection
      dsimp only [IntervalCorrespondence.targetInclusion, edgeCorrP, edgeCorr]
      rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]

/-- `edgeL1Cyl e` is pointwise `(edgeCorrP e).projection`-coCartesian (by 2-out-of-3 on `edgeL_E e`). -/
private theorem edgeL1Cyl_cocart {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    (k : spacesLifted.{u} _⦋0⦌) :
    IsCocartesianEdge (edgeCorrP e).projection
      (IntervalCorrespondence.intervalEdge k ≫ (edgeL1Cyl e).hom) := by
  let σL : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  let σU : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let triL : (Δ[2] : SSet.{u + 2}) ⟶ edgeTotal e := lift (SSet.const k) σL ≫ edgeL_E e
  let triU : (Δ[2] : SSet.{u + 2}) ⟶ edgeTotal e := lift (SSet.const k) σU ≫ edgeL_E e
  have hL2_const : stdSimplex.δ (2 : Fin 3) ≫ triL =
      SSet.const (((edgeFib0E e).app (op ⦋0⦌)) (rTopSpacesFiberComparison.{u}.app (op ⦋0⦌) k)) := by
    have hFace : stdSimplex.δ (2 : Fin 3) ≫ σL =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    apply pullback.hom_ext
    · dsimp only [triL, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, ← SSet.const_comp,
        Category.assoc (SSet.const _), edgeFib0E, pullback.lift_fst, ← Category.assoc,
        ← Category.assoc, comp_lift, SSet.comp_const, hFace]
      have hSw : lift (SSet.const k)
            (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1])) ≫ edgeSwapSq e =
          lift (SSet.const k) (SSet.yonedaEquiv.symm (opEdge e).edge) ≫
            leftCylinderEndpoint 0 shapeParam.{u} := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [edgeSwapSq, leftCylinderEndpoint, SSet.comp_const]
        · apply CartesianMonoidalCategory.hom_ext <;>
            simp [edgeSwapSq, leftCylinderEndpoint, SSet.comp_const]
      rw [hSw, Category.assoc, leftCylinderEndpoint_zero_shapeCocartesianLift]
      simp [SSet.const_comp]
    · dsimp only [triL, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_snd, ← SSet.const_comp,
        Category.assoc (SSet.const _), edgeFib0E, pullback.lift_snd, ← Category.assoc,
        ← Category.assoc, comp_lift, SSet.comp_const, hFace, lift_snd,
        squareToTwoSimplex_t0, ← Category.assoc]
      exact congrArg (· ≫ twoSimplexVertex 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hL0_eq : stdSimplex.δ (0 : Fin 3) ≫ triL =
      IntervalCorrespondence.intervalEdge k ≫ (vertexLeftCyl v).hom ≫ edgeFace1E e := by
    have hFace : stdSimplex.δ (0 : Fin 3) ≫ σL =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    apply pullback.hom_ext
    · dsimp only [triL, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
        edgeFace1E, pullback.lift_fst, vertexLeftCyl, pullback.lift_fst,
        ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const, hFace, ← Category.assoc,
        ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [edgeSwapSq, IntervalCorrespondence.intervalEdge, vertexCylSwap]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [edgeSwapSq, IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice,
            SSet.comp_const]
        · simp only [Category.assoc, lift_snd_assoc, lift_snd, edgeSwapSq,
            IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice,
            CartesianMonoidalCategory.whiskerLeft_snd_assoc, SSet.comp_const]
          have h1 : SSet.const (X := (Δ[1] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
              stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
            rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [h1, Category.assoc, edgeOp_tgt e, SSet.comp_const]
    · dsimp only [triL, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc,
        edgeFace1E, pullback.lift_snd, ← Category.assoc _ (vertexCorr v).projection,
        (vertexLeftCyl v).over, ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const,
        hFace, lift_snd, squareToTwoSimplex_s1, IntervalCorrespondence.intervalEdge,
        lift_snd_assoc, Category.id_comp]
  have hU2_eq : stdSimplex.δ (2 : Fin 3) ≫ triU =
      IntervalCorrespondence.intervalEdge k ≫ (vertexLeftCyl w).hom ≫ edgeFace2E e := by
    have hFace : stdSimplex.δ (2 : Fin 3) ≫ σU =
        lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    apply pullback.hom_ext
    · dsimp only [triU, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
        edgeFace2E, pullback.lift_fst, vertexLeftCyl, pullback.lift_fst,
        ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const, hFace, ← Category.assoc,
        ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [edgeSwapSq, IntervalCorrespondence.intervalEdge, vertexCylSwap]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [edgeSwapSq, IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice,
            SSet.comp_const]
        · simp only [Category.assoc, lift_snd_assoc, lift_snd, edgeSwapSq,
            IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice,
            CartesianMonoidalCategory.whiskerLeft_snd_assoc, SSet.comp_const]
          have h0 : SSet.const (X := (Δ[1] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
              stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
            rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [h0, Category.assoc, edgeOp_src e, SSet.comp_const]
    · dsimp only [triU, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc,
        edgeFace2E, pullback.lift_snd, ← Category.assoc _ (vertexCorr w).projection,
        (vertexLeftCyl w).over, ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const,
        hFace, lift_snd, squareToTwoSimplex_s0, IntervalCorrespondence.intervalEdge,
        lift_snd_assoc, Category.id_comp]
  have hU0_eq : stdSimplex.δ (0 : Fin 3) ≫ triU =
      IntervalCorrespondence.intervalEdge k ≫ (edgeL1Cyl e).hom ≫ edgeFace0E e := by
    have hFace : stdSimplex.δ (0 : Fin 3) ≫ σU =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
      · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
        refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    apply pullback.hom_ext
    · dsimp only [triU, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
        edgeFace0E, pullback.lift_fst, edgeL1Cyl, pullback.lift_fst,
        ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const, hFace, ← Category.assoc,
        ← Category.assoc]
      congr 1
    · dsimp only [triU, edgeL_E]
      rw [Category.assoc, Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc,
        edgeFace0E, pullback.lift_snd, ← Category.assoc _ (edgeCorrP e).projection,
        (edgeL1Cyl e).over, ← Category.assoc, ← Category.assoc, comp_lift, SSet.comp_const,
        hFace, lift_snd, squareToTwoSimplex_t1, IntervalCorrespondence.intervalEdge,
        lift_snd_assoc, Category.id_comp]
  have hDiag : stdSimplex.δ (1 : Fin 3) ≫ triL = stdSimplex.δ (1 : Fin 3) ≫ triU := by
    dsimp only [triL, triU]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
        apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
      · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
        apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
  have : InnerFibration (edgeProj e) := (edgeProj_cart e).innerFibration
  have hL2_cocart : IsCocartesianEdge (edgeProj e) (stdSimplex.δ (2 : Fin 3) ≫ triL) := by
    rw [hL2_const]
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ _)
  have hL0_cocart : IsCocartesianEdge (edgeProj e) (stdSimplex.δ (0 : Fin 3) ≫ triL) := by
    rw [hL0_eq]
    refine HigherToposTheory.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)) _ ?_
    rw [Category.assoc, Category.assoc, edgeFace1E, pullback.lift_fst, vertexLeftCyl,
      pullback.lift_fst]
    have hk : IntervalCorrespondence.intervalEdge k ≫ vertexCylSwap ≫
        ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice v) =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (k, opObjEquiv.symm v)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, vertexCylSwap]
      · apply CartesianMonoidalCategory.hom_ext <;>
          (simp [IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice, SSet.comp_const]; rfl)
    rw [← Category.assoc, ← Category.assoc, Category.assoc (IntervalCorrespondence.intervalEdge k), hk]
    exact isCocartesianEdge_shapeCocartesianLift (k, opObjEquiv.symm v)
  have hU2_cocart : IsCocartesianEdge (edgeProj e) (stdSimplex.δ (2 : Fin 3) ≫ triU) := by
    rw [hU2_eq]
    refine HigherToposTheory.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)) _ ?_
    rw [Category.assoc, Category.assoc, edgeFace2E, pullback.lift_fst, vertexLeftCyl,
      pullback.lift_fst]
    have hk : IntervalCorrespondence.intervalEdge k ≫ vertexCylSwap ≫
        ((Δ[1] : SSet.{u + 2}) ◁ vertexSlice w) =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (k, opObjEquiv.symm w)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, vertexCylSwap]
      · apply CartesianMonoidalCategory.hom_ext <;>
          (simp [IntervalCorrespondence.intervalEdge, vertexCylSwap, vertexSlice, SSet.comp_const]; rfl)
    rw [← Category.assoc, ← Category.assoc, Category.assoc (IntervalCorrespondence.intervalEdge k), hk]
    exact isCocartesianEdge_shapeCocartesianLift (k, opObjEquiv.symm w)
  have hDiag_cocart : IsCocartesianEdge (edgeProj e) (stdSimplex.δ (1 : Fin 3) ≫ triU) := by
    rw [← hDiag]
    exact (isCocartesianEdge_last_iff_long (edgeProj_cocart e) triL hL2_cocart).1 hL0_cocart
  have hU0_cocart : IsCocartesianEdge (edgeProj e) (stdSimplex.δ (0 : Fin 3) ≫ triU) :=
    (isCocartesianEdge_last_iff_long (edgeProj_cocart e) triU hU2_cocart).2 hDiag_cocart
  rw [hU0_eq] at hU0_cocart
  have hPbFace0 : IsPullback (edgeFace0E e) (edgeCorrP e).projection (edgeProj e)
      (stdSimplex.δ (0 : Fin 3)) := by
    have hBig : IsPullback (edgeFace0E e ≫ pullback.fst rTopUniversalProjection.{u}
          (overSpacesEdgeOpTwoSimplex e)) (edgeCorrP e).projection
        rTopUniversalProjection.{u} (stdSimplex.δ (0 : Fin 3) ≫ overSpacesEdgeOpTwoSimplex e) := by
      rw [edgeFace0E, pullback.lift_fst, overSpacesEdgeOpTwoSimplex_δ0 e]
      exact IsPullback.of_hasPullback rTopUniversalProjection.{u} (edgeBaseOp e)
    exact IsPullback.of_right hBig (by rw [edgeFace0E, pullback.lift_snd])
      (IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e))
  refine HigherToposTheory.isCocartesianEdge_of_isPullback hPbFace0 _ ?_
  simpa only [Category.assoc] using hU0_cocart

private def edgeAlphaFib {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    ((ihom spacesLifted.{u}).obj rTopSpacesFiber.{u}).Edge
      (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} (vertexFiberMap w))
      (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} (vertexFiberMap v)) where
  edge := ((opEdge e).map (curry shapeOverSpacesFiberMap.{u})).edge
  src_eq := by
    have h := ((opEdge e).map (curry shapeOverSpacesFiberMap.{u})).src_eq
    refine h.trans ?_
    apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
      uncurry_functionSpaceVertexEquiv]
    dsimp only [vertexFiberMap, vertexSlice]
    rw [← Category.assoc]
    refine congrArg (· ≫ shapeOverSpacesFiberMap.{u}) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  tgt_eq := by
    have h := ((opEdge e).map (curry shapeOverSpacesFiberMap.{u})).tgt_eq
    refine h.trans ?_
    apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
      uncurry_functionSpaceVertexEquiv]
    dsimp only [vertexFiberMap, vertexSlice]
    rw [← Category.assoc]
    refine congrArg (· ≫ shapeOverSpacesFiberMap.{u}) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private abbrev squareDiagL : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) :=
  lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))

private abbrev squareDiagU : (Δ[2] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) :=
  lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))

private theorem edge_eq1_RL2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (2 : Fin 3) ≫ squareDiagL.{u} ≫ edgeR_sq e =
      SSet.yonedaEquiv.symm (edgeAlphaFib e).edge ≫ edgeK0 e := by
  have hFace : stdSimplex.δ (2 : Fin 3) ≫ squareDiagL.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
  apply pullback.hom_ext
  · rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), hFace, Category.assoc, edgeR_sq,
      pullback.lift_fst, Category.assoc, edgeK0, edgeMkK, pullback.lift_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
    have hαY : SSet.yonedaEquiv.symm (edgeAlphaFib e).edge =
        SSet.yonedaEquiv.symm (opEdge e).edge ≫ curry shapeOverSpacesFiberMap.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hαY, uncurry_natural_left, uncurry_curry]
    apply pullback.hom_ext
    · rw [Category.assoc, edgeR_E, pullback.lift_fst, Category.assoc, Category.assoc,
        edgeFib0E, pullback.lift_fst, shapeOverSpacesFiberMap_fst, ← Category.assoc,
        ← Category.assoc]
      have hSw : (spacesLifted.{u} ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
            (𝟙 Δ[1])) ≫ edgeSwapSq e =
          (spacesLifted.{u} ◁ SSet.yonedaEquiv.symm (opEdge e).edge) ≫
            leftCylinderEndpoint 0 shapeParam.{u} := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [edgeSwapSq, leftCylinderEndpoint, SSet.comp_const]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [edgeSwapSq, leftCylinderEndpoint]
      rw [hSw]
    · rw [Category.assoc, edgeR_E, pullback.lift_snd, Category.assoc, Category.assoc,
        edgeFib0E, pullback.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
        squareToTwoSimplex_t0]
      simp only [← Category.assoc]
      exact congrArg (· ≫ twoSimplexVertex 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, Category.assoc, edgeR_sq, pullback.lift_snd, ← Category.assoc, hFace,
      squareToTwoSimplex_t0, Category.assoc, edgeK0, edgeMkK, pullback.lift_snd, ← Category.assoc]
    exact congrArg (· ≫ twoSimplexVertex 0) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem edge_eq1_RL0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (0 : Fin 3) ≫ squareDiagL.{u} ≫ edgeR_sq e =
      pullback.lift (curry (vertexRightCyl v).hom) (𝟙 Δ[1])
        (by rw [← curry_natural_right, (vertexRightCyl v).over, Category.id_comp]) ≫ edgeJ1 e := by
  have hFace : stdSimplex.δ (0 : Fin 3) ≫ squareDiagL.{u} =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
  apply pullback.hom_ext
  · rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), hFace, Category.assoc, edgeR_sq,
      pullback.lift_fst, Category.assoc, edgeJ1, edgeMkFaceZ, pullback.lift_fst,
      pullback.lift_fst_assoc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry]
    apply pullback.hom_ext
    · rw [Category.assoc, edgeR_E, pullback.lift_fst, Category.assoc, edgeFace1E,
        pullback.lift_fst, vertexRightCyl, pullback.lift_fst, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [edgeSwapSq, vertexCylSwap]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [edgeSwapSq, vertexCylSwap, vertexSlice]
        · simp only [Category.assoc, lift_snd_assoc, lift_snd, edgeSwapSq, vertexCylSwap,
            vertexSlice, whiskerLeft_snd_assoc, SSet.comp_const]
          have h1 : SSet.const (X := (Δ[1] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
              stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2) := by
            rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [h1, Category.assoc, edgeOp_tgt e, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, edgeR_E, pullback.lift_snd, Category.assoc, edgeFace1E,
        pullback.lift_snd, ← Category.assoc _ (vertexCorr v).projection, (vertexRightCyl v).over,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, squareToTwoSimplex_s1]
  · rw [Category.assoc, Category.assoc, edgeR_sq, pullback.lift_snd, ← Category.assoc, hFace,
      squareToTwoSimplex_s1, Category.assoc, edgeJ1, edgeMkFaceZ, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.id_comp]

private theorem edge_eq1_RU2 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (2 : Fin 3) ≫ squareDiagU.{u} ≫ edgeR_sq e =
      pullback.lift (curry (vertexRightCyl w).hom) (𝟙 Δ[1])
        (by rw [← curry_natural_right, (vertexRightCyl w).over, Category.id_comp]) ≫ edgeJ2 e := by
  have hFace : stdSimplex.δ (2 : Fin 3) ≫ squareDiagU.{u} =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
  apply pullback.hom_ext
  · rw [← Category.assoc (stdSimplex.δ (2 : Fin 3)), hFace, Category.assoc, edgeR_sq,
      pullback.lift_fst, Category.assoc, edgeJ2, edgeMkFaceZ, pullback.lift_fst,
      pullback.lift_fst_assoc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry]
    apply pullback.hom_ext
    · rw [Category.assoc, edgeR_E, pullback.lift_fst, Category.assoc, edgeFace2E,
        pullback.lift_fst, vertexRightCyl, pullback.lift_fst, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [edgeSwapSq, vertexCylSwap]
      · apply CartesianMonoidalCategory.hom_ext
        · simp [edgeSwapSq, vertexCylSwap, vertexSlice]
        · simp only [Category.assoc, lift_snd_assoc, lift_snd, edgeSwapSq, vertexCylSwap,
            vertexSlice, whiskerLeft_snd_assoc, SSet.comp_const]
          have h0 : SSet.const (X := (Δ[1] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
              stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
            rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [h0, Category.assoc, edgeOp_src e, SSet.comp_const, SSet.comp_const]
    · rw [Category.assoc, edgeR_E, pullback.lift_snd, Category.assoc, edgeFace2E,
        pullback.lift_snd, ← Category.assoc _ (vertexCorr w).projection, (vertexRightCyl w).over,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, squareToTwoSimplex_s0]
  · rw [Category.assoc, Category.assoc, edgeR_sq, pullback.lift_snd, ← Category.assoc, hFace,
      squareToTwoSimplex_s0, Category.assoc, edgeJ2, edgeMkFaceZ, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.id_comp]

private theorem edge_eq1_RU0 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    stdSimplex.δ (0 : Fin 3) ≫ squareDiagU.{u} ≫ edgeR_sq e =
      pullback.lift (curry (edgeL1Cyl e).hom) (𝟙 Δ[1])
        (by rw [← curry_natural_right, (edgeL1Cyl e).over, Category.id_comp]) ≫ edgeJ0 e := by
  have hFace : stdSimplex.δ (0 : Fin 3) ≫ squareDiagU.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    · rw [Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
  apply pullback.hom_ext
  · rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), hFace, Category.assoc, edgeR_sq,
      pullback.lift_fst, Category.assoc, edgeJ0, edgeMkFaceZ, pullback.lift_fst,
      pullback.lift_fst_assoc]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry]
    apply pullback.hom_ext
    · rw [Category.assoc, edgeR_E, pullback.lift_fst, Category.assoc, edgeFace0E,
        pullback.lift_fst, edgeL1Cyl, pullback.lift_fst]
      have hT1 : (spacesLifted.{u} ◁
            lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1])) ≫ edgeSwapSq e =
          (𝟙 spacesLifted.{u} ⊗ₘ SSet.yonedaEquiv.symm (opEdge e).edge) ≫
            leftCylinderEndpoint 1 shapeParam.{u} := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [edgeSwapSq, leftCylinderEndpoint, SSet.comp_const]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [edgeSwapSq, leftCylinderEndpoint]
      rw [← Category.assoc, hT1, Category.assoc, leftCylinderEndpoint_one_shapeCartesianLift,
        ← Category.assoc, ← hT1, Category.assoc]
    · rw [Category.assoc, edgeR_E, pullback.lift_snd, Category.assoc, edgeFace0E,
        pullback.lift_snd, ← Category.assoc _ (edgeCorrP e).projection, (edgeL1Cyl e).over,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, squareToTwoSimplex_t1]
  · rw [Category.assoc, Category.assoc, edgeR_sq, pullback.lift_snd, ← Category.assoc, hFace,
      squareToTwoSimplex_t1, Category.assoc, edgeJ0, edgeMkFaceZ, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.id_comp]

private theorem homMk_square_comm {Z : SSet.{u}} [Z.Quasicategory]
    {a b c d : Z _⦋0⦌}
    (f : Z.Edge a b) (g : Z.Edge b d) (h : Z.Edge a c) (k : Z.Edge c d)
    (sq : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Z)
    (hf : stdSimplex.δ (2 : Fin 3) ≫
      lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫ sq =
        SSet.yonedaEquiv.symm f.edge)
    (hg : stdSimplex.δ (0 : Fin 3) ≫
      lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫ sq =
        SSet.yonedaEquiv.symm g.edge)
    (hh : stdSimplex.δ (2 : Fin 3) ≫
      lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) ≫ sq =
        SSet.yonedaEquiv.symm h.edge)
    (hk : stdSimplex.δ (0 : Fin 3) ≫
      lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) ≫ sq =
        SSet.yonedaEquiv.symm k.edge) :
    HomotopyCategory.homMk f ≫ HomotopyCategory.homMk g =
      HomotopyCategory.homMk h ≫ HomotopyCategory.homMk k := by
  let σL : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  let σU : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  have hdiag : stdSimplex.δ (1 : Fin 3) ≫ σL = stdSimplex.δ (1 : Fin 3) ≫ σU := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]; apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun t ↦ by fin_cases t <;> rfl
  let diag : Z.Edge a d :=
    { edge := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL ≫ sq)
      src_eq := by
        change Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL ≫ sq)) = a
        have h0 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h0, Category.assoc, hf,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact f.src_eq
      tgt_eq := by
        change Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σL ≫ sq)) = d
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h1, Category.assoc, hg,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact g.tgt_eq }
  have hLower : Edge.CompStruct f g diag := by
    refine ⟨SSet.yonedaEquiv (σL ≫ sq), ?_, ?_, ?_⟩
    · change Z.δ 2 (SSet.yonedaEquiv (σL ≫ sq)) = f.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, hf, Equiv.apply_symm_apply]
    · change Z.δ 0 (SSet.yonedaEquiv (σL ≫ sq)) = g.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, hg, Equiv.apply_symm_apply]
    · change Z.δ 1 (SSet.yonedaEquiv (σL ≫ sq)) = diag.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
  have hUpper : Edge.CompStruct h k diag := by
    refine ⟨SSet.yonedaEquiv (σU ≫ sq), ?_, ?_, ?_⟩
    · change Z.δ 2 (SSet.yonedaEquiv (σU ≫ sq)) = h.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, hh, Equiv.apply_symm_apply]
    · change Z.δ 0 (SSet.yonedaEquiv (σU ≫ sq)) = k.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, hk, Equiv.apply_symm_apply]
    · change Z.δ 1 (SSet.yonedaEquiv (σU ≫ sq)) = diag.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hdiag, Category.assoc]; rfl
  rw [HomotopyCategory.homMk_comp_homMk hLower, HomotopyCategory.homMk_comp_homMk hUpper]

/-- **(Eq 1) in `Ho(edgeExp e)`:** `k₀(αFib) ≫ eRv_σ = eRw_σ ≫ eL1_σ` from `edgeR_sq e`. -/
private theorem edge_eq1 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    let eRw_σ : (edgeExp e).Edge
        ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexFiberMap w)))
        ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w))) :=
      castEdge ((expMkEdge (vertexCorr w) (vertexRightCyl w)).map (edgeJ2 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0w_j2 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1w_j2 e) (op ⦋0⦌)) _)
    let eRv_σ : (edgeExp e).Edge
        ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexFiberMap v)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v))) :=
      castEdge ((expMkEdge (vertexCorr v) (vertexRightCyl v)).map (edgeJ1 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
    let eL1_σ : (edgeExp e).Edge
        ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v))) :=
      castEdge ((expMkEdge (edgeCorrP e) (edgeL1Cyl e)).map (edgeJ0 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1p_j0 e) (op ⦋0⦌)) _)
    (mapHomotopyCategory (edgeK0 e)).map (HomotopyCategory.homMk (edgeAlphaFib e)) ≫
        HomotopyCategory.homMk eRv_σ =
      HomotopyCategory.homMk eRw_σ ≫ HomotopyCategory.homMk eL1_σ := by
  intro eRw_σ eRv_σ eL1_σ
  rw [mapHomotopyCategory_map_homMk]
  refine homMk_square_comm ((edgeAlphaFib e).map (edgeK0 e)) eRv_σ eRw_σ eL1_σ (edgeR_sq e) ?_ ?_ ?_ ?_
  · exact (edge_eq1_RL2 e).trans (yonedaEquiv_symm_edge_map (edgeK0 e) (edgeAlphaFib e)).symm
  · refine (edge_eq1_RL0 e).trans ?_
    rw [show eRv_σ.edge = ((expMkEdge (vertexCorr v) (vertexRightCyl v)).map (edgeJ1 e)).edge from rfl,
      yonedaEquiv_symm_edge_map]
    exact congrArg (· ≫ edgeJ1 e) (Equiv.symm_apply_apply _ _).symm
  · refine (edge_eq1_RU2 e).trans ?_
    rw [show eRw_σ.edge = ((expMkEdge (vertexCorr w) (vertexRightCyl w)).map (edgeJ2 e)).edge from rfl,
      yonedaEquiv_symm_edge_map]
    exact congrArg (· ≫ edgeJ2 e) (Equiv.symm_apply_apply _ _).symm
  · refine (edge_eq1_RU0 e).trans ?_
    rw [show eL1_σ.edge = ((expMkEdge (edgeCorrP e) (edgeL1Cyl e)).map (edgeJ0 e)).edge from rfl,
      yonedaEquiv_symm_edge_map]
    exact congrArg (· ≫ edgeJ0 e) (Equiv.symm_apply_apply _ _).symm

/-- **(Eq 4) in `Ho(edgeExp e)`:** from the unit triangle `T_p` on `edgeCorrP e`. -/
private theorem edge_eq4 {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    {f_p : rTopFiber (vertexBase w) ⟶ rTopFiber (vertexBase v)}
    {g_p : rTopFiber (vertexBase v) ⟶ rTopFiber (vertexBase w)}
    (F_p : (edgeCorrP e).Cylinder (edgeCorrP e).sourceInclusion (f_p ≫ (edgeCorrP e).targetInclusion))
    (G_p : (edgeCorrP e).Cylinder (g_p ≫ (edgeCorrP e).sourceInclusion) (edgeCorrP e).targetInclusion)
    (η_p : AdjunctionUnitTransformation f_p g_p)
    (T_p : rTopFiber (vertexBase w) ⊗ (Δ[2] : SSet.{u + 2}) ⟶ (edgeCorrP e).total)
    (hT_p0 : rTopFiber (vertexBase w) ◁ stdSimplex.δ (0 : Fin 3) ≫ T_p = f_p ▷ (Δ[1] : SSet.{u + 2}) ≫ G_p.hom)
    (hT_p1 : rTopFiber (vertexBase w) ◁ stdSimplex.δ (1 : Fin 3) ≫ T_p = F_p.hom)
    (hT_pOver : T_p ≫ (edgeCorrP e).projection = snd (rTopFiber (vertexBase w)) Δ[2] ≫ stdSimplex.σ (0 : Fin 2))
    (hT_p2 : η_p.h ≫ (edgeCorrP e).sourceInclusion = rTopFiber (vertexBase w) ◁ stdSimplex.δ (2 : Fin 3) ≫ T_p) :
    let eη : ((ihom spacesLifted.{u}).obj (rTopFiber (vertexBase w))).Edge
        (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase w)) (vertexLeftFun w))
        (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase w)) (vertexLeftFun w ≫ f_p ≫ g_p)) :=
      (η_p.postcompose spacesLifted.{u}).component
        (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber (vertexBase w)) (vertexLeftFun w))
    let eFp_σ : (edgeExp e).Edge
        ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p))) :=
      castEdge ((expMkEdge (edgeCorrP e) (preLeftCyl (edgeCorrP e) F_p (vertexLeftFun w))).map (edgeJ0 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1p_j0 e) (op ⦋0⦌)) _)
    let eGp_σ : (edgeExp e).Edge
        ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ ((vertexLeftFun w ≫ f_p) ≫ g_p)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p))) :=
      castEdge ((expMkEdge (edgeCorrP e) (preRightCyl (edgeCorrP e) G_p (vertexLeftFun w ≫ f_p))).map (edgeJ0 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1p_j0 e) (op ⦋0⦌)) _)
    (mapHomotopyCategory (edgeK1 e)).map (HomotopyCategory.homMk eη) ≫
        HomotopyCategory.homMk eGp_σ =
      HomotopyCategory.homMk eFp_σ := by
  intro eη eFp_σ eGp_σ
  let eFp_Mp := expMkEdge (edgeCorrP e) (preLeftCyl (edgeCorrP e) F_p (vertexLeftFun w))
  let eGp_Mp := expMkEdge (edgeCorrP e) (preRightCyl (edgeCorrP e) G_p (vertexLeftFun w ≫ f_p))
  let T_Zp : (Δ[2] : SSet.{u + 2}) ⟶ expCorr (edgeCorrP e) :=
    pullback.lift (curry ((vertexLeftFun w ▷ (Δ[2] : SSet.{u + 2})) ≫ T_p))
      (stdSimplex.σ (0 : Fin 2)) (by
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
          Category.assoc, hT_pOver, whiskerRight_snd_assoc,
          CartesianMonoidalCategory.whiskerLeft_snd])
  have hT2 : stdSimplex.δ (2 : Fin 3) ≫ T_Zp = SSet.yonedaEquiv.symm eη.edge ≫ expI0 (edgeCorrP e) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, expI0, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, postcompose_component_yoneda,
        uncurry_curry, Category.assoc, hT_p2, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, expI0, pullback.lift_snd,
        stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
  have hT0 : stdSimplex.δ (0 : Fin 3) ≫ T_Zp = SSet.yonedaEquiv.symm eGp_Mp.edge := by
    change stdSimplex.δ (0 : Fin 3) ≫ T_Zp =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _))
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc, hT_p0, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight]
      rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, stdSimplex_δ_zero_comp_σ_zero]
  have hT1 : stdSimplex.δ (1 : Fin 3) ≫ T_Zp = SSet.yonedaEquiv.symm eFp_Mp.edge := by
    change stdSimplex.δ (1 : Fin 3) ≫ T_Zp =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _))
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
        MonoidalCategory.whisker_exchange, Category.assoc, hT_p1]
      rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, stdSimplex_δ_one_comp_σ_zero]
  have hComp : Edge.CompStruct (eη.map (edgeK1 e)) eGp_σ eFp_σ := by
    refine ⟨SSet.yonedaEquiv (T_Zp ≫ edgeJ0 e), ?_, ?_, ?_⟩
    · change (edgeExp e).δ 2 (SSet.yonedaEquiv (T_Zp ≫ edgeJ0 e)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hT2, Category.assoc, edgeI0p_j0 e,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    · change (edgeExp e).δ 0 (SSet.yonedaEquiv (T_Zp ≫ edgeJ0 e)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hT0, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]; rfl
    · change (edgeExp e).δ 1 (SSet.yonedaEquiv (T_Zp ≫ edgeJ0 e)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hT1, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]; rfl
  rw [mapHomotopyCategory_map_homMk, HomotopyCategory.homMk_comp_homMk hComp]

/-- Helper for Part B of `edge_comp_right_cyl`: transports `μ` along `pre lwf` into `edgeExp e`. -/
private theorem edge_comp_right_cyl_partB {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    (lwf : spacesLifted.{u} ⟶ rTopFiber (vertexBase v))
    (g_p : rTopFiber (vertexBase v) ⟶ rTopFiber (vertexBase w))
    (H_comp : (vertexCorr v).Cylinder ((g_p ≫ vertexRightFun w) ≫ (vertexCorr v).sourceInclusion)
      (vertexCorr v).targetInclusion)
    (hHcomp_cart : ∀ a : (rTopFiber (vertexBase v)) _⦋0⦌,
      IsCartesianEdge (vertexCorr v).projection (IntervalCorrespondence.intervalEdge a ≫ H_comp.hom)) :
    let eHcomp_σ : (edgeExp e).Edge
        ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (lwf ≫ g_p ≫ vertexRightFun w)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ lwf)) :=
      castEdge ((expMkEdge (vertexCorr v) (preRightCyl (vertexCorr v) H_comp lwf)).map (edgeJ1 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
    let eGv'_σ : (edgeExp e).Edge
        ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (lwf ≫ vertexRightFun v)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ lwf)) :=
      castEdge ((expMkEdge (vertexCorr v)
        (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) lwf)).map (edgeJ1 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
    ∃ μ : oneCell (g_p ≫ vertexRightFun w) ≅ oneCell (vertexRightFun v),
      (mapHomotopyCategory (edgeK0 e)).map
        (twoCellEquiv (lwf ≫ g_p ≫ vertexRightFun w) (lwf ≫ vertexRightFun v)
          (oneCell lwf ◁ μ.hom)) ≫
        HomotopyCategory.homMk eGv'_σ =
      HomotopyCategory.homMk eHcomp_σ := by
  intro eHcomp_σ eGv'_σ
  let x := vertexBase v
  have : IsIso (vertexCorr v).source := edgeCorr_isIso_source _ _ _
  have : IsIso (vertexCorr v).target := edgeCorr_isIso_target _ _ _
  let H_comp1 : (vertexCorr v).Cylinder ((g_p ≫ vertexRightFun w) ≫ (vertexCorr v).sourceInclusion)
      (𝟙 (rTopFiber x) ≫ (vertexCorr v).targetInclusion) :=
    { H_comp with atTarget := H_comp.atTarget.trans (Category.id_comp _).symm }
  let G_v1 : (vertexCorr v).Cylinder (vertexRightFun v ≫ (vertexCorr v).sourceInclusion)
      (𝟙 (rTopFiber x) ≫ (vertexCorr v).targetInclusion) :=
    { vertexRightAssocCyl v with
      atTarget := (vertexRightAssocCyl v).atTarget.trans (Category.id_comp _).symm }
  obtain ⟨μ, hμ_spec⟩ := exists_cartesianCylinderIso (vertexCorr v)
    (edgeCorr_isCartesianFibration _ _ _) H_comp1 hHcomp_cart G_v1 (vertexRightAssocCyl_cart v)
  refine ⟨μ, ?_⟩
  let eHcomp_Mv := expMkEdge (vertexCorr v) (preRightCyl (vertexCorr v) H_comp lwf)
  let Z'_v := pullback ((ihom (rTopFiber x)).map (vertexCorr v).projection)
    (curry (snd (rTopFiber x) (Δ[1] : SSet.{u + 2})))
  have : InnerFibration (pullback.snd ((ihom (rTopFiber x)).map (vertexCorr v).projection)
      (curry (snd (rTopFiber x) (Δ[1] : SSet.{u + 2})))) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_ihom_map (edgeCorr_isCartesianFibration _ _ _) _)).innerFibration
  have : Z'_v.Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let preLwfZ : Z'_v ⟶ expCorr (vertexCorr v) :=
    pullback.lift (pullback.fst _ _ ≫ (pre lwf).app (vertexCorr v).total) (pullback.snd _ _) (by
      rw [Category.assoc, ← (pre lwf).naturality (vertexCorr v).projection,
        pullback.condition_assoc]
      apply uncurry_injective
      rw [← Category.assoc (pullback.snd _ _), uncurry_comp_pre, uncurry_natural_left, uncurry_curry,
        uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
        ← Category.assoc, whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_snd])
  let i0'_v : (ihom (rTopFiber x)).obj rTopSpacesFiber.{u} ⟶ Z'_v :=
    pullback.lift ((ihom (rTopFiber x)).map (vertexCorr v).sourceInclusion)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (by
        have hSrcProj : (vertexCorr v).sourceInclusion ≫ (vertexCorr v).projection =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
          dsimp [IntervalCorrespondence.sourceInclusion]
          rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
          ← Category.id_comp ((ihom (rTopFiber x)).map (vertexCorr v).sourceInclusion),
          uncurry_natural_right, uncurry_id_eq_ev, Category.assoc, hSrcProj, SSet.comp_const,
          CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
  let i1'_v : (ihom (rTopFiber x)).obj (rTopFiber x) ⟶ Z'_v :=
    pullback.lift ((ihom (rTopFiber x)).map (vertexCorr v).targetInclusion)
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (by
        have hTgtProj : (vertexCorr v).targetInclusion ≫ (vertexCorr v).projection =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
          dsimp [IntervalCorrespondence.targetInclusion]
          rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry,
          ← Category.id_comp ((ihom (rTopFiber x)).map (vertexCorr v).targetInclusion),
          uncurry_natural_right, uncurry_id_eq_ev, Category.assoc, hTgtProj, SSet.comp_const,
          CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const])
  have hi0'_comm : i0'_v ≫ preLwfZ = (pre lwf).app rTopSpacesFiber.{u} ≫ expI0 (vertexCorr v) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        expI0, pullback.lift_fst, (pre lwf).naturality]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, expI0,
        pullback.lift_snd, SSet.comp_const]
  have hi1'_comm : i1'_v ≫ preLwfZ = (pre lwf).app (rTopFiber x) ≫ expI1 (vertexCorr v) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        expI1, pullback.lift_fst, (pre lwf).naturality]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.assoc, expI1,
        pullback.lift_snd, SSet.comp_const]
  let liftH' : (Δ[1] : SSet.{u + 2}) ⟶ Z'_v :=
    pullback.lift (curry H_comp.hom) (𝟙 Δ[1]) (by rw [← curry_natural_right, H_comp.over, Category.id_comp])
  let liftGv' : (Δ[1] : SSet.{u + 2}) ⟶ Z'_v :=
    pullback.lift (curry (vertexRightAssocCyl v).hom) (𝟙 Δ[1])
      (by rw [← curry_natural_right, (vertexRightAssocCyl v).over, Category.id_comp])
  have hEnd' {g₀ : rTopFiber x ⟶ rTopSpacesFiber.{u}}
      (c : (vertexCorr v).Cylinder (g₀ ≫ (vertexCorr v).sourceInclusion) (vertexCorr v).targetInclusion)
      (hL : (Δ[1] : SSet.{u + 2}) ⟶ Z'_v) (hFst : hL ≫ pullback.fst _ _ = curry c.hom)
      (hSnd : hL ≫ pullback.snd _ _ = 𝟙 Δ[1]) :
      Z'_v.δ 1 (SSet.yonedaEquiv hL) =
        i0'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv (rTopFiber x) rTopSpacesFiber.{u} g₀) ∧
      Z'_v.δ 0 (SSet.yonedaEquiv hL) =
        i1'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv (rTopFiber x) (rTopFiber x) (𝟙 _)) := by
    constructor
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, Category.assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h0 : (rTopFiber x ◁ stdSimplex.δ (1 : Fin 2)) ≫ c.hom =
            fst (rTopFiber x) Δ[0] ≫ g₀ ≫ (vertexCorr v).sourceInclusion := by
          have hF : rTopFiber x ◁ stdSimplex.δ (1 : Fin 2) =
              fst (rTopFiber x) Δ[0] ≫ IntervalCorrespondence.intervalFace (rTopFiber x) 0 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atSource]
        rw [h0]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv _ _ g₀)) = fst _ Δ[0] ≫ g₀ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv g₀
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          Category.assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_one_eq_const]
    · apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
      apply pullback.hom_ext
      · rw [Category.assoc, hFst, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, Category.assoc,
          pullback.lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
        have h1 : (rTopFiber x ◁ stdSimplex.δ (0 : Fin 2)) ≫ c.hom =
            fst (rTopFiber x) Δ[0] ≫ 𝟙 _ ≫ (vertexCorr v).targetInclusion := by
          have hF : rTopFiber x ◁ stdSimplex.δ (0 : Fin 2) =
              fst (rTopFiber x) Δ[0] ≫ IntervalCorrespondence.intervalFace (rTopFiber x) 1 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [hF, Category.assoc, c.atTarget, Category.id_comp]
        rw [h1]
        have hV : uncurry (SSet.const (functionSpaceVertexEquiv _ _ (𝟙 (rTopFiber x)))) =
            fst _ Δ[0] ≫ 𝟙 _ := by
          rw [← SSet.yonedaEquiv_symm_zero]; exact uncurry_functionSpaceVertexEquiv (𝟙 _)
        rw [hV, Category.assoc]
      · rw [Category.assoc, hSnd, Category.comp_id, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
          Category.assoc, pullback.lift_snd, SSet.comp_const, stdSimplex.δ_zero_eq_const]
  let eH' : Z'_v.Edge (i0'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (g_p ≫ vertexRightFun w)))
      (i1'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 _))) :=
    ⟨SSet.yonedaEquiv liftH',
      (hEnd' H_comp liftH' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEnd' H_comp liftH' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  let eGv' : Z'_v.Edge (i0'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexRightFun v)))
      (i1'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 _))) :=
    ⟨SSet.yonedaEquiv liftGv',
      (hEnd' (vertexRightAssocCyl v) liftGv' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).1,
      (hEnd' (vertexRightAssocCyl v) liftGv' (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).2⟩
  have hμ0 : (mapHomotopyCategory i0'_v).map (twoCellEquiv _ _ μ.hom) ≫
      HomotopyCategory.homMk eGv' = HomotopyCategory.homMk eH' :=
    hμ_spec eH' eGv' rfl rfl
  have hμ_Zσ := congrArg (mapHomotopyCategory (preLwfZ ≫ edgeJ1 e)).map hμ0
  rw [CategoryTheory.Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at hμ_Zσ
  have hPreK0 : i0'_v ≫ preLwfZ ≫ edgeJ1 e = (pre lwf).app rTopSpacesFiber.{u} ≫ edgeK0 e := by
    rw [← Category.assoc, hi0'_comm, Category.assoc, edgeI0v_j1 e]
  have hMapF : mapHomotopyCategory i0'_v ⋙ mapHomotopyCategory (preLwfZ ≫ edgeJ1 e) =
      mapHomotopyCategory ((pre lwf).app rTopSpacesFiber.{u}) ⋙ mapHomotopyCategory (edgeK0 e) := by
    rw [← mapHo_comp, ← mapHo_comp, hPreK0]
  have hC := Functor.congr_hom hMapF (twoCellEquiv _ _ μ.hom)
  dsimp only [Functor.comp_map] at hC
  have hEdgeEqH : (eH'.map (preLwfZ ≫ edgeJ1 e)).edge = eHcomp_σ.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_edge_map]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv liftH') ≫ preLwfZ ≫ edgeJ1 e =
      SSet.yonedaEquiv.symm (eHcomp_Mv.map (edgeJ1 e)).edge
    rw [yonedaEquiv_symm_edge_map]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv liftH') ≫ preLwfZ ≫ edgeJ1 e =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ edgeJ1 e
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
      apply uncurry_injective; rw [uncurry_comp_pre, uncurry_curry, uncurry_curry]; rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have hEdgeEqGv : (eGv'.map (preLwfZ ≫ edgeJ1 e)).edge = eGv'_σ.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_edge_map]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv liftGv') ≫ preLwfZ ≫ edgeJ1 e =
      SSet.yonedaEquiv.symm ((expMkEdge (vertexCorr v)
        (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) lwf)).map (edgeJ1 e)).edge
    rw [yonedaEquiv_symm_edge_map]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv liftGv') ≫ preLwfZ ≫ edgeJ1 e =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift _ _ _)) ≫ edgeJ1 e
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]
      apply uncurry_injective; rw [uncurry_comp_pre, uncurry_curry, uncurry_curry]; rfl
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
  have hPreApp {C : SSet.{u + 2}} (g : rTopFiber x ⟶ C) :
      ((pre lwf).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g) =
        functionSpaceVertexEquiv _ _ (lwf ≫ g) := by
    apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_comp_pre,
      ← SSet.yonedaEquiv_symm_zero, uncurry_functionSpaceVertexEquiv,
      uncurry_functionSpaceVertexEquiv, ← Category.assoc, whiskerRight_fst, Category.assoc]
  have hSrcEq (g : rTopFiber x ⟶ rTopSpacesFiber.{u}) :
      (preLwfZ ≫ edgeJ1 e).app (op ⦋0⦌) (i0'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g)) =
        (edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (lwf ≫ g)) := by
    have h1 : (preLwfZ ≫ edgeJ1 e).app (op ⦋0⦌) (i0'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g)) =
        (i0'_v ≫ preLwfZ ≫ edgeJ1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g) := rfl
    rw [h1, hPreK0]
    exact congrArg ((edgeK0 e).app (op ⦋0⦌)) (hPreApp g)
  have hTgtEq :
      (preLwfZ ≫ edgeJ1 e).app (op ⦋0⦌) (i1'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 (rTopFiber x)))) =
        (edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ lwf) := by
    have h1 : (preLwfZ ≫ edgeJ1 e).app (op ⦋0⦌) (i1'_v.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 _))) =
        (i1'_v ≫ preLwfZ ≫ edgeJ1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 _)) := rfl
    rw [h1, ← Category.assoc, hi1'_comm, Category.assoc, edgeI1v_j1 e]
    apply congrArg ((edgeK2 e).app (op ⦋0⦌))
    exact (hPreApp (𝟙 (rTopFiber x))).trans (congrArg (functionSpaceVertexEquiv _ _) (Category.comp_id _))
  have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : (edgeExp e) _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (u₁ : (edgeExp e).Edge a₁ b₁) (u₂ : (edgeExp e).Edge a₂ b₂), u₁.edge = u₂.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk u₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk u₂ := by
    rintro a₁ _ b₁ _ rfl rfl u₁ u₂ hu; cases u₁; cases u₂; cases hu; simp
  have hH_cast := hEdgeCast (hSrcEq (g_p ≫ vertexRightFun w)) hTgtEq _ eHcomp_σ hEdgeEqH
  have hGv_cast := hEdgeCast (hSrcEq (vertexRightFun v)) hTgtEq _ eGv'_σ hEdgeEqGv
  have hWhisk : (mapHomotopyCategory (edgeK0 e)).map
        (twoCellEquiv (lwf ≫ g_p ≫ vertexRightFun w) (lwf ≫ vertexRightFun v)
          (oneCell lwf ◁ μ.hom)) =
      (mapHomotopyCategory (edgeK0 e)).map
        ((mapHomotopyCategory ((pre lwf).app rTopSpacesFiber.{u})).map (twoCellEquiv _ _ μ.hom)) :=
    congrArg (mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv_whiskerLeft lwf μ.hom)
  have h1 : (mapHomotopyCategory (edgeK0 e)).map
        ((mapHomotopyCategory ((pre lwf).app rTopSpacesFiber.{u})).map (twoCellEquiv _ _ μ.hom)) =
      eqToHom (congrArg HomotopyCategory.mk (hSrcEq (g_p ≫ vertexRightFun w)).symm) ≫
        (mapHomotopyCategory (preLwfZ ≫ edgeJ1 e)).map
          ((mapHomotopyCategory i0'_v).map (twoCellEquiv _ _ μ.hom)) ≫
        eqToHom (congrArg HomotopyCategory.mk (hSrcEq (vertexRightFun v))) := by
    rw [hC]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  have hNatK : (mapHomotopyCategory (edgeK0 e)).map
        (twoCellEquiv (lwf ≫ g_p ≫ vertexRightFun w) (lwf ≫ vertexRightFun v)
          (oneCell lwf ◁ μ.hom)) ≫
      eqToHom (congrArg HomotopyCategory.mk (hSrcEq (vertexRightFun v)).symm) =
      eqToHom (congrArg HomotopyCategory.mk (hSrcEq (g_p ≫ vertexRightFun w)).symm) ≫
        (mapHomotopyCategory (preLwfZ ≫ edgeJ1 e)).map
          ((mapHomotopyCategory i0'_v).map (twoCellEquiv _ _ μ.hom)) := by
    rw [hWhisk.trans h1]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  calc
    (mapHomotopyCategory (edgeK0 e)).map
          (twoCellEquiv (lwf ≫ g_p ≫ vertexRightFun w) (lwf ≫ vertexRightFun v)
            (oneCell lwf ◁ μ.hom)) ≫
        HomotopyCategory.homMk eGv'_σ
        = (mapHomotopyCategory (edgeK0 e)).map
              (twoCellEquiv (lwf ≫ g_p ≫ vertexRightFun w) (lwf ≫ vertexRightFun v)
                (oneCell lwf ◁ μ.hom)) ≫
            eqToHom (congrArg HomotopyCategory.mk (hSrcEq (vertexRightFun v)).symm) ≫
            HomotopyCategory.homMk (eGv'.map (preLwfZ ≫ edgeJ1 e)) ≫
            eqToHom (congrArg HomotopyCategory.mk hTgtEq) := by rw [hGv_cast]
    _ = ((mapHomotopyCategory (edgeK0 e)).map
            (twoCellEquiv (lwf ≫ g_p ≫ vertexRightFun w) (lwf ≫ vertexRightFun v)
              (oneCell lwf ◁ μ.hom)) ≫
            eqToHom (congrArg HomotopyCategory.mk (hSrcEq (vertexRightFun v)).symm)) ≫
          HomotopyCategory.homMk (eGv'.map (preLwfZ ≫ edgeJ1 e)) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq) := by
        simp only [Category.assoc]
    _ = (eqToHom (congrArg HomotopyCategory.mk (hSrcEq (g_p ≫ vertexRightFun w)).symm) ≫
            (mapHomotopyCategory (preLwfZ ≫ edgeJ1 e)).map
              ((mapHomotopyCategory i0'_v).map (twoCellEquiv _ _ μ.hom))) ≫
          HomotopyCategory.homMk (eGv'.map (preLwfZ ≫ edgeJ1 e)) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq) := by rw [hNatK]
    _ = eqToHom (congrArg HomotopyCategory.mk (hSrcEq (g_p ≫ vertexRightFun w)).symm) ≫
          ((mapHomotopyCategory (preLwfZ ≫ edgeJ1 e)).map
            ((mapHomotopyCategory i0'_v).map (twoCellEquiv _ _ μ.hom)) ≫
            HomotopyCategory.homMk (eGv'.map (preLwfZ ≫ edgeJ1 e))) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq) := by
        simp only [Category.assoc]
    _ = eqToHom (congrArg HomotopyCategory.mk (hSrcEq (g_p ≫ vertexRightFun w)).symm) ≫
          HomotopyCategory.homMk (eH'.map (preLwfZ ≫ edgeJ1 e)) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq) := by rw [hμ_Zσ]
    _ = HomotopyCategory.homMk eHcomp_σ := hH_cast

/-- **(Eq 5) in `Ho(edgeExp e)`:** composes the Cartesian cylinders `g_p ◁ G_w` and `G_p` in
`edgeTotal e`, compares with `G_v` to produce `μ : oneCell (g_p ≫ g_w) ≅ oneCell g_v`, and proves
`eGw'_σ ≫ eGp_σ = k₀((ℓ_w ≫ f_p) ◁ μ) ≫ eGv'_σ`. -/
private theorem edge_comp_right_cyl {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    (f_p : rTopFiber (vertexBase w) ⟶ rTopFiber (vertexBase v))
    (g_p : rTopFiber (vertexBase v) ⟶ rTopFiber (vertexBase w))
    (G_p : (edgeCorrP e).Cylinder (g_p ≫ (edgeCorrP e).sourceInclusion) (edgeCorrP e).targetInclusion)
    (hG_p : ∀ a : (rTopFiber (vertexBase v)) _⦋0⦌,
      IsCartesianEdge (edgeCorrP e).projection (IntervalCorrespondence.intervalEdge a ≫ G_p.hom)) :
    let eGw'_σ : (edgeExp e).Edge
        ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _
          ((vertexLeftFun w ≫ f_p ≫ g_p) ≫ vertexRightFun w)))
        ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p ≫ g_p))) :=
      castEdge ((expMkEdge (vertexCorr w)
        (preRightCyl (vertexCorr w) (vertexRightAssocCyl w) (vertexLeftFun w ≫ f_p ≫ g_p))).map (edgeJ2 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0w_j2 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1w_j2 e) (op ⦋0⦌)) _)
    let eGp_σ : (edgeExp e).Edge
        ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ ((vertexLeftFun w ≫ f_p) ≫ g_p)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p))) :=
      castEdge ((expMkEdge (edgeCorrP e)
        (preRightCyl (edgeCorrP e) G_p (vertexLeftFun w ≫ f_p))).map (edgeJ0 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1p_j0 e) (op ⦋0⦌)) _)
    let eGv'_σ : (edgeExp e).Edge
        ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _
          ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)))
        ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p))) :=
      castEdge ((expMkEdge (vertexCorr v)
        (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) (vertexLeftFun w ≫ f_p))).map (edgeJ1 e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
    ∃ μ : oneCell (g_p ≫ vertexRightFun w) ≅ oneCell (vertexRightFun v),
      HomotopyCategory.homMk eGw'_σ ≫ HomotopyCategory.homMk eGp_σ =
        (mapHomotopyCategory (edgeK0 e)).map
          (twoCellEquiv ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
            ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
            (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom)) ≫
        HomotopyCategory.homMk eGv'_σ := by
  intro eGw'_σ eGp_σ eGv'_σ
  let x := vertexBase v
  let y := vertexBase w
  let U_c : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (rTopFiber x)).obj (edgeTotal e) :=
    curry ((g_p ▷ (Δ[1] : SSet.{u + 2})) ≫ (vertexRightAssocCyl w).hom ≫ edgeFace2E e)
  let V_c : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (rTopFiber x)).obj (edgeTotal e) :=
    curry (G_p.hom ≫ edgeFace0E e)
  have hMeet_c : stdSimplex.δ (0 : Fin 2) ≫ U_c = stdSimplex.δ (1 : Fin 2) ≫ V_c := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry]
    have h1 : (rTopFiber x ◁ stdSimplex.δ (0 : Fin 2)) ≫ (g_p ▷ Δ[1]) =
        fst (rTopFiber x) Δ[0] ≫ g_p ≫ IntervalCorrespondence.intervalFace (rTopFiber y) 1 := by
      dsimp only [x, y]
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    have h0 : (rTopFiber x ◁ stdSimplex.δ (1 : Fin 2)) =
        fst (rTopFiber x) Δ[0] ≫ IntervalCorrespondence.intervalFace (rTopFiber x) 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalFace]
      · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, h1, h0, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (IntervalCorrespondence.intervalFace _ 1), (vertexRightAssocCyl w).atTarget,
      edgeFace2_tgt e, ← Category.assoc (IntervalCorrespondence.intervalFace _ 0), G_p.atSource,
      Category.assoc, edgeFace0_src e]
  let b_c : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (rTopFiber x)).obj (Δ[2] : SSet.{u + 2}) :=
    curry (snd (rTopFiber x) (Δ[2] : SSet.{u + 2}))
  have hFrontBase_c : stdSimplex.δ (2 : Fin 3) ≫ b_c = U_c ≫ (ihom (rTopFiber x)).map (edgeProj e) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry,
      Category.assoc, Category.assoc, edgeFace2E, pullback.lift_snd,
      ← Category.assoc _ (vertexCorr w).projection, (vertexRightAssocCyl w).over,
      whiskerRight_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd]
  have hLastBase_c : stdSimplex.δ (0 : Fin 3) ≫ b_c = V_c ≫ (ihom (rTopFiber x)).map (edgeProj e) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, uncurry_curry,
      Category.assoc, edgeFace0E, pullback.lift_snd, ← Category.assoc _ (edgeCorrP e).projection,
      G_p.over, CartesianMonoidalCategory.whiskerLeft_snd]
  let P21 := horn₂₁.isPushout.{u + 2}
  let p_c := (ihom (rTopFiber x)).map (edgeProj e)
  have : InnerFibration p_c := (isCartesianFibration_ihom_map (edgeProj_cart e) (rTopFiber x)).innerFibration
  let sq_c : CommSq (P21.desc U_c V_c hMeet_c) (horn 2 1).ι p_c b_c := ⟨by
    apply P21.hom_ext
    · rw [← Category.assoc, P21.inl_desc, ← Category.assoc, horn.ι_ι, hFrontBase_c]
    · rw [← Category.assoc, P21.inr_desc, ← Category.assoc, horn.ι_ι, hLastBase_c]⟩
  obtain ⟨L_c⟩ := ((mem_innerFibrations p_c (horn 2 1).ι
    (innerHornInclusions.intro 1 (by decide) (by decide))).sq_hasLift sq_c).exists_lift
  let W_c : (Δ[2] : SSet.{u + 2}) ⟶ (ihom (rTopFiber x)).obj (edgeTotal e) := L_c.l
  have hW_δ2 : stdSimplex.δ (2 : Fin 3) ≫ W_c = U_c := by
    rw [← horn.ι_ι (1 : Fin 3) (2 : Fin 3) (by decide), Category.assoc, L_c.fac_left]
    exact P21.inl_desc _ _ _
  have hW_δ0 : stdSimplex.δ (0 : Fin 3) ≫ W_c = V_c := by
    rw [← horn.ι_ι (1 : Fin 3) (0 : Fin 3) (by decide), Category.assoc, L_c.fac_left]
    exact P21.inr_desc _ _ _
  have hW_proj : W_c ≫ p_c = b_c := L_c.fac_right
  let H_comp : (vertexCorr v).Cylinder ((g_p ≫ vertexRightFun w) ≫ (vertexCorr v).sourceInclusion)
      (vertexCorr v).targetInclusion :=
    { hom := pullback.lift
        (uncurry (stdSimplex.δ (1 : Fin 3) ≫ W_c) ≫
          pullback.fst rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e))
        (snd (rTopFiber x) Δ[1])
        (by
          dsimp only [x]
          rw [Category.assoc, pullback.condition, ← Category.assoc, ← uncurry_natural_right,
            Category.assoc, hW_proj, uncurry_natural_left, uncurry_curry,
            CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
            overSpacesEdgeOpTwoSimplex_δ1 e]; rfl)
      over := pullback.lift_snd _ _ _
      atSource := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.assoc]
          dsimp only [vertexCorr]; rw [edgeCorr_sourceInclusion_fst]
          have h0 : IntervalCorrespondence.intervalFace (rTopFiber x) 0 ≫
                uncurry (stdSimplex.δ (1 : Fin 3) ≫ W_c) =
              IntervalCorrespondence.intervalFace (rTopFiber x) 0 ≫ uncurry U_c := by
            have hFace : IntervalCorrespondence.intervalFace (rTopFiber x) 0 =
                lift (𝟙 (rTopFiber x)) (stdSimplex.isTerminalObj₀.from _) ≫
                  (rTopFiber x ◁ stdSimplex.δ (1 : Fin 2)) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [IntervalCorrespondence.intervalFace]
              · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_one_eq_const, SSet.comp_const]
            have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
                stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
            rw [hFace, Category.assoc, Category.assoc, ← uncurry_natural_left,
              ← uncurry_natural_left, ← Category.assoc, hSimp, Category.assoc, hW_δ2]
          rw [← Category.assoc, h0, Category.assoc]
          dsimp only [U_c]; rw [uncurry_curry]
          have hFace : IntervalCorrespondence.intervalFace (rTopFiber x) 0 ≫ (g_p ▷ Δ[1]) =
              g_p ≫ IntervalCorrespondence.intervalFace (rTopFiber y) 0 := by
            dsimp only [x, y]
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          dsimp only [x, y]
          rw [← Category.assoc, ← Category.assoc, hFace, Category.assoc g_p,
            ← Category.assoc (IntervalCorrespondence.intervalFace _ 0),
            (vertexRightAssocCyl w).atSource, Category.assoc, Category.assoc, edgeFace2E,
            pullback.lift_fst]
          dsimp only [vertexCorr]
          rw [Category.assoc (vertexRightFun w), edgeCorr_sourceInclusion_fst, Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
          change _ = ((g_p ≫ vertexRightFun w) ≫ (vertexCorr v).sourceInclusion) ≫
            (vertexCorr v).projection
          dsimp only [IntervalCorrespondence.sourceInclusion, vertexCorr, edgeCorr]
          rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition,
            SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const]
      atTarget := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          dsimp only [vertexCorr]; rw [edgeCorr_targetInclusion_fst]
          have h1 : IntervalCorrespondence.intervalFace (rTopFiber x) 1 ≫
                uncurry (stdSimplex.δ (1 : Fin 3) ≫ W_c) =
              IntervalCorrespondence.intervalFace (rTopFiber x) 1 ≫ uncurry V_c := by
            have hFace : IntervalCorrespondence.intervalFace (rTopFiber x) 1 =
                lift (𝟙 (rTopFiber x)) (stdSimplex.isTerminalObj₀.from _) ≫
                  (rTopFiber x ◁ stdSimplex.δ (0 : Fin 2)) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp [IntervalCorrespondence.intervalFace]
              · simp [IntervalCorrespondence.intervalFace, stdSimplex.δ_zero_eq_const, SSet.comp_const]
            have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
                stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
              apply SSet.yonedaEquiv.injective; refine stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
            rw [hFace, Category.assoc, Category.assoc, ← uncurry_natural_left,
              ← uncurry_natural_left, ← Category.assoc, hSimp, Category.assoc, hW_δ0]
          rw [← Category.assoc, h1, Category.assoc]
          dsimp only [V_c, x]
          rw [uncurry_curry, ← Category.assoc _ (G_p.hom ≫ _), ← Category.assoc _ G_p.hom,
            G_p.atTarget, Category.assoc, edgeFace0E, pullback.lift_fst]
          dsimp only [edgeCorrP]; rw [edgeCorr_targetInclusion_fst]
        · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
          change _ = (vertexCorr v).targetInclusion ≫ (vertexCorr v).projection
          dsimp only [IntervalCorrespondence.targetInclusion, vertexCorr, edgeCorr]
          rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const] }
  have hHcomp_face1 : H_comp.hom ≫ edgeFace1E e = uncurry (stdSimplex.δ (1 : Fin 3) ≫ W_c) := by
    apply pullback.hom_ext
    · rw [Category.assoc, edgeFace1E, pullback.lift_fst]; exact pullback.lift_fst _ _ _
    · rw [Category.assoc, edgeFace1E, pullback.lift_snd, ← Category.assoc, H_comp.over,
        ← uncurry_natural_right, Category.assoc, hW_proj, uncurry_natural_left, uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd]
  have hHcomp_cart (a : (rTopFiber x) _⦋0⦌) :
      IsCartesianEdge (vertexCorr v).projection (IntervalCorrespondence.intervalEdge a ≫ H_comp.hom) := by
    let τ_a : (Δ[2] : SSet.{u + 2}) ⟶ edgeTotal e := W_c ≫ evalAtVertex a (edgeTotal e)
    have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ τ_a =
        IntervalCorrespondence.intervalEdge (g_p.app (op ⦋0⦌) a) ≫
          (vertexRightAssocCyl w).hom ≫ edgeFace2E e := by
      dsimp only [τ_a]; rw [← Category.assoc, hW_δ2]
      dsimp only [U_c]; rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
        rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
      · simp [IntervalCorrespondence.intervalEdge]
    have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ τ_a =
        IntervalCorrespondence.intervalEdge a ≫ G_p.hom ≫ edgeFace0E e := by
      dsimp only [τ_a]; rw [← Category.assoc, hW_δ0]
      dsimp only [V_c]; rw [comp_evalAtVertex, uncurry_curry]
    have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ τ_a =
        IntervalCorrespondence.intervalEdge a ≫ H_comp.hom ≫ edgeFace1E e := by
      dsimp only [τ_a]; rw [← Category.assoc, comp_evalAtVertex, hHcomp_face1]
    have hCart2 : IsCartesianEdge (edgeProj e) (stdSimplex.δ (2 : Fin 3) ≫ τ_a) := by
      rw [hδ2]
      refine isCartesianEdge_of_isPullback
        (IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)) _ ?_
      rw [Category.assoc, Category.assoc, edgeFace2E, pullback.lift_fst, ← Category.assoc]
      have hPb := IsPullback.of_hasPullback rTopUniversalProjection.{u} (vertexOpEdge w)
      exact isCartesianEdge_of_isPullback_fwd hPb isCartesianFibration_rTopUniversalProjection.{u} _
        (vertexRightAssocCyl_cart w _)
    have hCart0 : IsCartesianEdge (edgeProj e) (stdSimplex.δ (0 : Fin 3) ≫ τ_a) := by
      rw [hδ0]
      refine isCartesianEdge_of_isPullback
        (IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)) _ ?_
      rw [Category.assoc, Category.assoc, edgeFace0E, pullback.lift_fst, ← Category.assoc]
      have hPb := IsPullback.of_hasPullback rTopUniversalProjection.{u} (edgeBaseOp e)
      exact isCartesianEdge_of_isPullback_fwd hPb isCartesianFibration_rTopUniversalProjection.{u} _
        (hG_p a)
    have hCart1 : IsCartesianEdge (edgeProj e) (stdSimplex.δ (1 : Fin 3) ≫ τ_a) :=
      ((edgeProj_cart e).isCartesianEdge_first_iff_long τ_a hCart0).1 hCart2
    rw [hδ1] at hCart1
    refine isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback rTopUniversalProjection.{u} (vertexOpEdge v)) _ ?_
    have hPbσ := IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)
    have hU := isCartesianEdge_of_isPullback_fwd hPbσ isCartesianFibration_rTopUniversalProjection.{u}
      _ hCart1
    simpa only [Category.assoc, edgeFace1E, pullback.lift_fst] using hU
  let lwf : spacesLifted.{u} ⟶ rTopFiber x := vertexLeftFun w ≫ f_p
  let eHcomp_Mv := expMkEdge (vertexCorr v) (preRightCyl (vertexCorr v) H_comp lwf)
  let eHcomp_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (lwf ≫ g_p ≫ vertexRightFun w)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ lwf)) :=
    castEdge (eHcomp_Mv.map (edgeJ1 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
  -- Part A: `eGw'_σ ≫ eGp_σ = eHcomp_σ`
  let W_Zσ : (Δ[2] : SSet.{u + 2}) ⟶ edgeExp e :=
    pullback.lift (W_c ≫ (pre lwf).app (edgeTotal e)) (𝟙 Δ[2]) (by
      rw [Category.assoc, ← (pre lwf).naturality (edgeProj e), ← Category.assoc, hW_proj,
        Category.id_comp]
      apply uncurry_injective
      rw [uncurry_comp_pre, uncurry_curry, uncurry_curry, whiskerRight_snd])
  have hPartA : HomotopyCategory.homMk eGw'_σ ≫ HomotopyCategory.homMk eGp_σ =
      HomotopyCategory.homMk eHcomp_σ := by
    have hComp : Edge.CompStruct eGw'_σ eGp_σ eHcomp_σ := by
      refine ⟨SSet.yonedaEquiv W_Zσ, ?_, ?_, ?_⟩
      · change (edgeExp e).δ 2 (SSet.yonedaEquiv W_Zσ) = eGw'_σ.edge
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
        have hE : SSet.yonedaEquiv.symm eGw'_σ.edge =
            pullback.lift (curry (preRightCyl (vertexCorr w) (vertexRightAssocCyl w)
              (vertexLeftFun w ≫ f_p ≫ g_p)).hom) (𝟙 Δ[1])
              (by rw [← curry_natural_right, (preRightCyl _ _ _).over, Category.id_comp]) ≫
              edgeJ2 e := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
        rw [hE]
        apply pullback.hom_ext
        · dsimp only [W_Zσ]
          rw [Category.assoc, pullback.lift_fst, Category.assoc, edgeJ2, edgeMkFaceZ,
            pullback.lift_fst, pullback.lift_fst_assoc, ← Category.assoc, hW_δ2]
          apply uncurry_injective
          dsimp only [U_c, preRightCyl, lwf]
          rw [uncurry_comp_pre, uncurry_curry, uncurry_natural_right, uncurry_curry]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        · dsimp only [W_Zσ]
          rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, edgeJ2,
            edgeMkFaceZ, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
      · change (edgeExp e).δ 0 (SSet.yonedaEquiv W_Zσ) = eGp_σ.edge
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
        have hE : SSet.yonedaEquiv.symm eGp_σ.edge =
            pullback.lift (curry (preRightCyl (edgeCorrP e) G_p lwf).hom) (𝟙 Δ[1])
              (by rw [← curry_natural_right, (preRightCyl _ _ _).over, Category.id_comp]) ≫
              edgeJ0 e := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
        rw [hE]
        apply pullback.hom_ext
        · dsimp only [W_Zσ]
          rw [Category.assoc, pullback.lift_fst, Category.assoc, edgeJ0, edgeMkFaceZ,
            pullback.lift_fst, pullback.lift_fst_assoc, ← Category.assoc, hW_δ0]
          apply uncurry_injective
          dsimp only [V_c, preRightCyl]
          rw [uncurry_comp_pre, uncurry_curry, uncurry_natural_right, uncurry_curry, Category.assoc]
        · dsimp only [W_Zσ]
          rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, edgeJ0,
            edgeMkFaceZ, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
      · change (edgeExp e).δ 1 (SSet.yonedaEquiv W_Zσ) = eHcomp_σ.edge
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
        have hE : SSet.yonedaEquiv.symm eHcomp_σ.edge =
            pullback.lift (curry (preRightCyl (vertexCorr v) H_comp lwf).hom) (𝟙 Δ[1])
              (by rw [← curry_natural_right, (preRightCyl _ _ _).over, Category.id_comp]) ≫
              edgeJ1 e := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
        rw [hE]
        apply pullback.hom_ext
        · dsimp only [W_Zσ]
          rw [Category.assoc, pullback.lift_fst, Category.assoc, edgeJ1, edgeMkFaceZ,
            pullback.lift_fst, pullback.lift_fst_assoc]
          apply uncurry_injective
          dsimp only [preRightCyl]
          rw [← Category.assoc (stdSimplex.δ (1 : Fin 3)), uncurry_comp_pre,
            uncurry_natural_right, uncurry_curry, Category.assoc, hHcomp_face1]
        · dsimp only [W_Zσ]
          rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc, edgeJ1,
            edgeMkFaceZ, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
    exact HomotopyCategory.homMk_comp_homMk hComp
  obtain ⟨μ, hPartB⟩ := edge_comp_right_cyl_partB e lwf g_p H_comp hHcomp_cart
  exact ⟨μ, hPartA.trans hPartB.symm⟩

private theorem mapHo_push_left {A B Z : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    [Z.Quasicategory] {i : A ⟶ B} {j : B ⟶ Z} {k : A ⟶ Z} (h : i ≫ j = k)
    {a₁ a₂ : A _⦋0⦌} {b : B _⦋0⦌} {z : Z _⦋0⦌} (hb : j.app (op ⦋0⦌) b = z)
    (α : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk a₂)
    (e₁ : B.Edge (i.app (op ⦋0⦌) a₁) b) (e₂ : B.Edge (i.app (op ⦋0⦌) a₂) b)
    (heq : (mapHomotopyCategory i).map α ≫ HomotopyCategory.homMk e₂ = HomotopyCategory.homMk e₁) :
    (mapHomotopyCategory k).map α ≫
        HomotopyCategory.homMk (castEdge (e₂.map j)
          (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a₂) hb) =
      HomotopyCategory.homMk (castEdge (e₁.map j)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a₁) hb) := by
  subst h hb
  have h1 := congrArg (mapHomotopyCategory j).map heq
  rw [CategoryTheory.Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h1
  have hF : mapHomotopyCategory (i ≫ j) = mapHomotopyCategory i ⋙ mapHomotopyCategory j :=
    mapHo_comp i j
  have hC := Functor.congr_hom hF α
  dsimp only [Functor.comp_map] at hC
  have hEdge {x y : B _⦋0⦌} (u : B.Edge x y) : castEdge (u.map j) rfl rfl = u.map j := by
    cases u; rfl
  simpa only [hC, hEdge, eqToHom_refl, Category.id_comp, Category.comp_id] using h1

private theorem mapHo_push_right {A B Z : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    [Z.Quasicategory] {i : A ⟶ B} {j : B ⟶ Z} {k : A ⟶ Z} (h : i ≫ j = k)
    {a : B _⦋0⦌} {z : Z _⦋0⦌} (ha : j.app (op ⦋0⦌) a = z) {b₁ b₂ : A _⦋0⦌}
    (β : HomotopyCategory.mk b₁ ⟶ HomotopyCategory.mk b₂)
    (e₁ : B.Edge a (i.app (op ⦋0⦌) b₁)) (e₂ : B.Edge a (i.app (op ⦋0⦌) b₂))
    (heq : HomotopyCategory.homMk e₁ ≫ (mapHomotopyCategory i).map β = HomotopyCategory.homMk e₂) :
    HomotopyCategory.homMk (castEdge (e₁.map j) ha
          (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) b₁)) ≫
        (mapHomotopyCategory k).map β =
      HomotopyCategory.homMk (castEdge (e₂.map j) ha
        (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) b₂)) := by
  subst h ha
  have h1 := congrArg (mapHomotopyCategory j).map heq
  rw [CategoryTheory.Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at h1
  have hF : mapHomotopyCategory (i ≫ j) = mapHomotopyCategory i ⋙ mapHomotopyCategory j :=
    mapHo_comp i j
  have hC := Functor.congr_hom hF β
  dsimp only [Functor.comp_map] at hC
  have hEdge {x y : B _⦋0⦌} (u : B.Edge x y) : castEdge (u.map j) rfl rfl = u.map j := by
    cases u; rfl
  simpa only [hC, hEdge, eqToHom_refl, Category.id_comp, Category.comp_id] using h1

private theorem mapHo_push_square {A B C Z : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    [C.Quasicategory] [Z.Quasicategory] {i0 : A ⟶ C} {i1 : B ⟶ C} {j : C ⟶ Z}
    {k0 : A ⟶ Z} {k1 : B ⟶ Z} (h0 : i0 ≫ j = k0) (h1 : i1 ≫ j = k1)
    {a₁ a₂ : A _⦋0⦌} {b₁ b₂ : B _⦋0⦌}
    (α : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk a₂)
    (β : HomotopyCategory.mk b₁ ⟶ HomotopyCategory.mk b₂)
    (e₁ : C.Edge (i0.app (op ⦋0⦌) a₁) (i1.app (op ⦋0⦌) b₁))
    (e₂ : C.Edge (i0.app (op ⦋0⦌) a₂) (i1.app (op ⦋0⦌) b₂))
    (heq : (mapHomotopyCategory i0).map α ≫ HomotopyCategory.homMk e₂ =
      HomotopyCategory.homMk e₁ ≫ (mapHomotopyCategory i1).map β) :
    (mapHomotopyCategory k0).map α ≫
        HomotopyCategory.homMk (castEdge (e₂.map j)
          (ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) a₂)
          (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) b₂)) =
      HomotopyCategory.homMk (castEdge (e₁.map j)
          (ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) a₁)
          (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) b₁)) ≫
        (mapHomotopyCategory k1).map β := by
  subst h0 h1
  have hm := congrArg (mapHomotopyCategory j).map heq
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hm
  have hC0 := Functor.congr_hom (mapHo_comp i0 j) α
  have hC1 := Functor.congr_hom (mapHo_comp i1 j) β
  dsimp only [Functor.comp_map] at hC0 hC1
  have hEdge {x y : C _⦋0⦌} (u : C.Edge x y) : castEdge (u.map j) rfl rfl = u.map j := by
    cases u; rfl
  simpa only [hC0, hC1, hEdge, eqToHom_refl, Category.id_comp, Category.comp_id] using hm

/-- Postcomposition with `eGv_σ` in `Ho(edgeExp e)` is injective on morphisms from `vertexFiberMap w`
to `vertexLeftFun v ≫ vertexRightFun v` in `Ho(Fun(𝒮↑, F_𝒮))`. -/
private theorem edge_cancel_eGv {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    (m₁ m₂ : functorClass (vertexFiberMap w) ⟶
      functorClass (vertexLeftFun v ≫ vertexRightFun v))
    (hEq : (mapHomotopyCategory (edgeK0 e)).map m₁ ≫
        HomotopyCategory.homMk (castEdge
          ((expMkEdge (vertexCorr v)
            (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) (vertexLeftFun v))).map (edgeJ1 e))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)) =
      (mapHomotopyCategory (edgeK0 e)).map m₂ ≫
        HomotopyCategory.homMk (castEdge
          ((expMkEdge (vertexCorr v)
            (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) (vertexLeftFun v))).map (edgeJ1 e))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _))) :
    m₁ = m₂ := by
  let x := vertexBase v
  let eGv_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v ≫ vertexRightFun v)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v))) :=
    castEdge ((expMkEdge (vertexCorr v)
        (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) (vertexLeftFun v))).map (edgeJ1 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
  let toFib0 : (ihom spacesLifted.{u}).obj rTopSpacesFiber.{u} ⟶ twoSimplexFiber (edgeExpProj e) 0 :=
    pullback.lift (edgeK0 e) (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [edgeK0, edgeMkK, edgeExpProj]; rw [pullback.lift_snd])
  let toFib2 : (ihom spacesLifted.{u}).obj (rTopFiber x) ⟶ twoSimplexFiber (edgeExpProj e) 2 :=
    pullback.lift (edgeK2 e) (stdSimplex.isTerminalObj₀.from _) (by
      dsimp only [edgeK2, edgeMkK, edgeExpProj]; rw [pullback.lift_snd])
  have hToFib0_iso : IsIso toFib0 :=
    isIso_expFiberLift (K := spacesLifted.{u}) (edgeProj e) (twoSimplexVertex 0) (edgeFib0E e)
      (edgePbFib0E e) (stdSimplex.isTerminalObj₀.from _ ≫ twoSimplexVertex 0) rfl _
  have hK0_factor : toFib0 ≫ twoSimplexFiberIncl (edgeExpProj e) 0 = edgeK0 e :=
    pullback.lift_fst _ _ _
  have hK2_factor : toFib2 ≫ twoSimplexFiberIncl (edgeExpProj e) 2 = edgeK2 e :=
    pullback.lift_fst _ _ _
  let eGv_fib : (edgeExp e).Edge
      ((twoSimplexFiberIncl (edgeExpProj e) 0).app (op ⦋0⦌) (toFib0.app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (vertexLeftFun v ≫ vertexRightFun v))))
      ((twoSimplexFiberIncl (edgeExpProj e) 2).app (op ⦋0⦌) (toFib2.app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ _ (vertexLeftFun v)))) :=
    castEdge eGv_σ
      (ConcreteCategory.congr_hom (NatTrans.congr_app hK0_factor.symm (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hK2_factor.symm (op ⦋0⦌)) _)
  have heGv_cart : IsCartesianEdge (edgeExpProj e) (SSet.yonedaEquiv.symm eGv_fib.edge) := by
    have hE : SSet.yonedaEquiv.symm eGv_fib.edge =
        pullback.lift (curry (preRightCyl (vertexCorr v) (vertexRightAssocCyl v)
          (vertexLeftFun v)).hom) (𝟙 Δ[1])
          (by rw [← curry_natural_right, (preRightCyl _ _ _).over, Category.id_comp]) ≫
          edgeJ1 e := by
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
    rw [hE]
    refine isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _) _ ?_
    rw [Category.assoc, edgeJ1, edgeMkFaceZ, pullback.lift_fst, pullback.lift_fst_assoc,
      ← curry_natural_right]
    refine (isCartesianEdge_ihom_map_iff (edgeProj_cart e) spacesLifted.{u} _).2 fun k ↦ ?_
    rw [comp_evalAtVertex, uncurry_curry]
    refine isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback rTopUniversalProjection.{u} (overSpacesEdgeOpTwoSimplex e)) _ ?_
    rw [Category.assoc, Category.assoc, edgeFace1E, pullback.lift_fst, ← Category.assoc]
    have hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ (vertexLeftFun v ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge ((vertexLeftFun v).app (op ⦋0⦌) k) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
        rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
      · simp [IntervalCorrespondence.intervalEdge]
    dsimp only [preRightCyl]
    rw [← Category.assoc _ (vertexLeftFun v ▷ Δ[1]), hk]
    have hPb := IsPullback.of_hasPullback rTopUniversalProjection.{u} (vertexOpEdge v)
    exact isCartesianEdge_of_isPullback_fwd hPb isCartesianFibration_rTopUniversalProjection.{u} _
      (vertexRightAssocCyl_cart v _)
  have hInj := injective_postcomp_cartesianEdge_twoSimplex (edgeExpProj e) eGv_fib heGv_cart
    (toFib0.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexFiberMap w)))
  have hMapToFib : (mapHomotopyCategory toFib0).map m₁ = (mapHomotopyCategory toFib0).map m₂ := by
    apply hInj
    have hCompF : mapHomotopyCategory toFib0 ⋙
          mapHomotopyCategory (twoSimplexFiberIncl (edgeExpProj e) 0) =
        mapHomotopyCategory (edgeK0 e) := by rw [← mapHo_comp, hK0_factor]
    have hEqApp (m : functorClass (vertexFiberMap w) ⟶
        functorClass (vertexLeftFun v ≫ vertexRightFun v)) :
        (mapHomotopyCategory (twoSimplexFiberIncl (edgeExpProj e) 0)).map
            ((mapHomotopyCategory toFib0).map m) ≫ HomotopyCategory.homMk eGv_fib =
        eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (NatTrans.congr_app hK0_factor (op ⦋0⦌)) _)) ≫
          ((mapHomotopyCategory (edgeK0 e)).map m ≫ HomotopyCategory.homMk eGv_σ) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (NatTrans.congr_app hK2_factor.symm (op ⦋0⦌)) _)) := by
      have hC := Functor.congr_hom hCompF m
      dsimp only [Functor.comp_map] at hC
      rw [homMk_castEdge]
      simp only [← Category.assoc]
      congr 1
      rw [Category.assoc, hC]; simp
    dsimp only
    rw [hEqApp, hEqApp, hEq]
  have hEquiv : (mapHomotopyCategory toFib0).IsEquivalence :=
    inferInstanceAs (Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso toFib0))).functor.IsEquivalence
  exact (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory toFib0)).map_injective hMapToFib

private theorem twoCellEquiv_whiskeredUnit_gen {S T X Y : SSet.{u}} [S.Quasicategory]
    [T.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (l : S ⟶ X) (r : X ⟶ T) (h : X ⟶ Y) (h' : Y ⟶ X)
    (η : 𝟙 (HoQCat.of X) ⟶ oneCell h ≫ oneCell h') :
    twoCellEquiv (l ≫ r) ((l ≫ h) ≫ h' ≫ r)
      (oneCell l ◁
          ((Bicategory.leftUnitor (oneCell r)).inv ≫ η ▷ oneCell r ≫
            (Bicategory.associator (oneCell h) (oneCell h') (oneCell r)).hom) ≫
        (Bicategory.associator (oneCell l) (oneCell h) (oneCell (h' ≫ r))).inv) =
      (mapHomotopyCategory ((pre l).app T)).map
        ((mapHomotopyCategory ((ihom X).map r)).map (twoCellEquiv (𝟙 X) (h ≫ h') η)) := by
  have h₁ := twoCellEquiv_whiskerLeft l (g := r) (h := h ≫ h' ≫ r)
    ((Bicategory.leftUnitor (oneCell r)).inv ≫ η ▷ oneCell r ≫
      (Bicategory.associator (oneCell h) (oneCell h') (oneCell r)).hom)
  have h₂ : twoCellEquiv r (h ≫ h' ≫ r)
      ((Bicategory.leftUnitor (oneCell r)).inv ≫ η ▷ oneCell r ≫
        (Bicategory.associator (oneCell h) (oneCell h') (oneCell r)).hom) =
      𝟙 (functorClass r) ≫ twoCellEquiv (𝟙 X ≫ r) ((h ≫ h') ≫ r) (η ▷ oneCell r) ≫
        𝟙 (functorClass (h ≫ h' ≫ r)) := rfl
  have h₃ := twoCellEquiv_whiskerRight (f := 𝟙 X) (g := h ≫ h') η r
  exact (Category.comp_id _).trans (h₁.trans (congrArg _
    (h₂.trans (((Category.id_comp _).trans (Category.comp_id _)).trans h₃))))

private theorem bicategory_C_fib_whisk {B : Type*} [Bicategory B]
    {S X Y T : B} (l_w : S ⟶ Y) (l_v : S ⟶ X) (f_p : Y ⟶ X) (g_p : X ⟶ Y)
    (r_w : Y ⟶ T) (r_v : X ⟶ T) (v₀ : T ⟶ S)
    (η : 𝟙 Y ⟶ f_p ≫ g_p) (μ : g_p ≫ r_w ⟶ r_v) (θ : l_w ≫ f_p ⟶ l_v) :
    (Bicategory.associator l_w r_w v₀).inv ≫
      (((l_w ◁ ((Bicategory.leftUnitor r_w).inv ≫ (η ▷ r_w) ≫
          (Bicategory.associator f_p g_p r_w).hom)) ≫
        (Bicategory.associator l_w f_p (g_p ≫ r_w)).inv ≫
        ((l_w ≫ f_p) ◁ μ) ≫ (θ ▷ r_v)) ▷ v₀) ≫
      (Bicategory.associator l_v r_v v₀).hom =
    (l_w ◁ ((Bicategory.leftUnitor (r_w ≫ v₀)).inv ≫ (η ▷ (r_w ≫ v₀)) ≫
        (Bicategory.associator f_p g_p (r_w ≫ v₀)).hom)) ≫
      (Bicategory.associator l_w f_p (g_p ≫ (r_w ≫ v₀))).inv ≫
      ((l_w ≫ f_p) ◁ ((Bicategory.associator g_p r_w v₀).inv ≫ (μ ▷ v₀))) ≫
      (θ ▷ (r_v ≫ v₀)) := by
  bicategory

/-- Helper: pasting the fiber-level naturality equation `hHoFib` with the left square gives
edge naturality of `vertexPsi` in `Ho(Fun(𝒮↑, 𝒮↑))`. -/
private theorem shapeOverSpacesLifted_naturality_paste {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    (f_p : rTopFiber (vertexBase w) ⟶ rTopFiber (vertexBase v))
    (g_p : rTopFiber (vertexBase v) ⟶ rTopFiber (vertexBase w))
    (hf_p : (edgeCorrP e).IsAssociatedLeft f_p)
    (adj_p : oneCell f_p ⊣ oneCell g_p)
    (θ : oneCell (vertexLeftFun w ≫ f_p) ≅ oneCell (vertexLeftFun v))
    (μ : oneCell (g_p ≫ vertexRightFun w) ≅ oneCell (vertexRightFun v))
    (hHoFib :
      (twoCellEquiv (vertexFiberMap w) (vertexFiberMap v)).symm
          (HomotopyCategory.homMk (edgeAlphaFib e)) ≫ (vertexRho v).hom =
        (vertexRho w).hom ≫
          (oneCell (vertexLeftFun w) ◁
            ((Bicategory.leftUnitor (oneCell (vertexRightFun w))).inv ≫
              adj_p.unit ▷ oneCell (vertexRightFun w) ≫
              (Bicategory.associator (oneCell f_p) (oneCell g_p) (oneCell (vertexRightFun w))).hom) ≫
            (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell f_p)
              (oneCell (g_p ≫ vertexRightFun w))).inv ≫
            (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom) ≫
            (θ.hom ▷ oneCell (vertexRightFun v)))) :
    have : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
    have : (vertexCarrier (vertexBase w).1).Quasicategory := vertexCarrier_quasicategory _
    let eBif : ((ihom spacesLifted.{u}).obj spacesLifted.{u}).Edge
        (functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u} (shapeOverSpacesLiftedFun w))
        (functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u} (shapeOverSpacesLiftedFun v)) :=
      { edge := ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).edge
        src_eq := by
          have h := ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).src_eq
          refine h.trans ?_
          apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
          rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
            uncurry_functionSpaceVertexEquiv]
          dsimp only [shapeOverSpacesLiftedFun]
          rw [← Category.assoc]
          refine congrArg (· ≫ shapeOverSpacesBifunctor.{u}) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        tgt_eq := by
          have h := ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).tgt_eq
          refine h.trans ?_
          apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
          rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
            uncurry_functionSpaceVertexEquiv]
          dsimp only [shapeOverSpacesLiftedFun]
          rw [← Category.assoc]
          refine congrArg (· ≫ shapeOverSpacesBifunctor.{u}) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const] }
    twoCellEquiv _ _ (vertexPsi w).hom ≫ HomotopyCategory.homMk eBif =
      twoCellEquiv _ _ (uliftTwoCell (shapeCell (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
        (overSpacesMorphism (vertexBase w)) (overSpacesMorphism (vertexBase v)))) ≫
        twoCellEquiv _ _ (vertexPsi v).hom := by
  intro _ _ eBif
  let p := edgeGeometricMorphism rTopOverSpacesProjection.{u} e
  let q_v := overSpacesMorphism (vertexBase v)
  let q_w := overSpacesMorphism (vertexBase w)
  let αFibCell : oneCell (vertexFiberMap w) ⟶ oneCell (vertexFiberMap v) :=
    (twoCellEquiv _ _).symm (HomotopyCategory.homMk (edgeAlphaFib e))
  let C_fib : oneCell (vertexLeftFun w ≫ vertexRightFun w) ⟶
      oneCell (vertexLeftFun v ≫ vertexRightFun v) :=
    oneCell (vertexLeftFun w) ◁
      ((Bicategory.leftUnitor (oneCell (vertexRightFun w))).inv ≫
        adj_p.unit ▷ oneCell (vertexRightFun w) ≫
        (Bicategory.associator (oneCell f_p) (oneCell g_p) (oneCell (vertexRightFun w))).hom) ≫
      (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell f_p)
        (oneCell (g_p ≫ vertexRightFun w))).inv ≫
      (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom) ≫
      (θ.hom ▷ oneCell (vertexRightFun v))
  let v₀ := oneCell rTopSpacesFiberInverse.{u}
  let μ' : oneCell g_p ≫ oneCell (vertexRightFun w ≫ rTopSpacesFiberInverse.{u}) ≅
      oneCell (vertexRightFun v ≫ rTopSpacesFiberInverse.{u}) :=
    (Bicategory.associator (oneCell g_p) (oneCell (vertexRightFun w)) v₀).symm ≪≫
      Bicategory.whiskerRightIso μ v₀
  have hSubV : Subsingleton (oneCell (vertexLeftFun v) ⟶ oneCell (vertexLeftFun v)) :=
    subsingleton_vertexLeftFun_hom v
  have hCompMate := comparison_eq_unit_comp_mate (vertexAdj w) adj_p (vertexAdj v) θ μ'
  have hRightSq :
      (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
        ((vertexRho w).inv ▷ v₀) ≫ (αFibCell ▷ v₀) =
      comparison (vertexAdj w) (vertexAdj v) (oneCell f_p) θ ≫
        (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).inv ≫
        ((vertexRho v).inv ▷ v₀) := by
    have hC_whisk : (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
        (C_fib ▷ v₀) ≫ (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).hom =
        comparison (vertexAdj w) (vertexAdj v) (oneCell f_p) θ := by
      rw [hCompMate]
      dsimp only [C_fib, μ', Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
      exact bicategory_C_fib_whisk (oneCell (vertexLeftFun w)) (oneCell (vertexLeftFun v))
        (oneCell f_p) (oneCell g_p) (oneCell (vertexRightFun w)) (oneCell (vertexRightFun v))
        v₀ adj_p.unit μ.hom θ.hom
    have hHoFib' : αFibCell ≫ (vertexRho v).hom = (vertexRho w).hom ≫ C_fib := hHoFib
    have hWhisk : (αFibCell ▷ v₀) ≫ ((vertexRho v).hom ▷ v₀) =
        ((vertexRho w).hom ▷ v₀) ≫ (C_fib ▷ v₀) := by
      rw [← Bicategory.comp_whiskerRight, ← Bicategory.comp_whiskerRight, hHoFib']
    calc
      (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
          ((vertexRho w).inv ▷ v₀) ≫ (αFibCell ▷ v₀)
          = (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
              ((vertexRho w).inv ▷ v₀) ≫ (αFibCell ▷ v₀) ≫
              ((vertexRho v).hom ▷ v₀) ≫ ((vertexRho v).inv ▷ v₀) := by
            rw [← Bicategory.comp_whiskerRight (vertexRho v).hom (vertexRho v).inv,
              Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.comp_id]
      _ = (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
            ((vertexRho w).inv ▷ v₀) ≫
            (((vertexRho w).hom ▷ v₀) ≫ (C_fib ▷ v₀)) ≫ ((vertexRho v).inv ▷ v₀) := by
            rw [← Category.assoc (αFibCell ▷ v₀), hWhisk]
      _ = (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
            (C_fib ▷ v₀) ≫ ((vertexRho v).inv ▷ v₀) := by
            rw [← Category.assoc ((vertexRho w).inv ▷ v₀),
              ← Category.assoc ((vertexRho w).inv ▷ v₀),
              ← Bicategory.comp_whiskerRight (vertexRho w).inv (vertexRho w).hom,
              Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.id_comp]
      _ = ((Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
            (C_fib ▷ v₀) ≫
            (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).hom) ≫
            (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).inv ≫
            ((vertexRho v).inv ▷ v₀) := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = comparison (vertexAdj w) (vertexAdj v) (oneCell f_p) θ ≫
            (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).inv ≫
            ((vertexRho v).inv ▷ v₀) := by rw [hC_whisk]
  have hLeftSq := leftSquare_comm e (edgeBaseOp_zero e) (edgeBaseOp_one e) f_p hf_p θ
  let eqW := eqToIso (congrArg (fun f : spacesLifted.{u} ⟶ spacesLifted.{u} ↦ oneCell f)
    (vertexFiberMap_comp_inverse w))
  let eqV := eqToIso (congrArg (fun f : spacesLifted.{u} ⟶ spacesLifted.{u} ↦ oneCell f)
    (vertexFiberMap_comp_inverse v))
  have hPasted : (vertexPsi w).hom ≫ (eqW.inv ≫ (αFibCell ▷ v₀) ≫ eqV.hom) =
      uliftTwoCell (shapeCell p q_w q_v) ≫ (vertexPsi v).hom := by
    have hPsiW : (vertexPsi w).hom =
        (vertexLeftCompIso w).hom ≫
          (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
          ((vertexRho w).inv ▷ v₀) ≫ eqW.hom := rfl
    have hPsiV : (vertexPsi v).hom =
        (vertexLeftCompIso v).hom ≫
          (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).inv ≫
          ((vertexRho v).inv ▷ v₀) ≫ eqV.hom := rfl
    rw [hPsiW, hPsiV]
    calc
      ((vertexLeftCompIso w).hom ≫
          (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
          ((vertexRho w).inv ▷ v₀) ≫ eqW.hom) ≫
          (eqW.inv ≫ (αFibCell ▷ v₀) ≫ eqV.hom)
          = (vertexLeftCompIso w).hom ≫
              ((Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell (vertexRightFun w)) v₀).inv ≫
                ((vertexRho w).inv ▷ v₀) ≫ (αFibCell ▷ v₀)) ≫ eqV.hom := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = ((vertexLeftCompIso w).hom ≫ comparison (vertexAdj w) (vertexAdj v) (oneCell f_p) θ) ≫
            (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).inv ≫
            ((vertexRho v).inv ▷ v₀) ≫ eqV.hom := by
            rw [hRightSq]; simp only [Category.assoc]
      _ = uliftTwoCell (shapeCell p q_w q_v) ≫
            (vertexLeftCompIso v).hom ≫
            (Bicategory.associator (oneCell (vertexLeftFun v)) (oneCell (vertexRightFun v)) v₀).inv ≫
            ((vertexRho v).inv ▷ v₀) ≫ eqV.hom := by
            rw [hLeftSq]; simp only [Category.assoc]; rfl
  have hBifTwoCell : twoCellEquiv (shapeOverSpacesLiftedFun w) (shapeOverSpacesLiftedFun v)
        (eqW.inv ≫ (αFibCell ▷ v₀) ≫ eqV.hom) =
      HomotopyCategory.homMk eBif := by
    have hEqCast : ∀ {f₁ f₂ g₁ g₂ : spacesLifted.{u} ⟶ spacesLifted.{u}}
        (hf : f₁ = f₂) (hg : g₁ = g₂) (m : oneCell f₁ ⟶ oneCell g₁),
        twoCellEquiv f₂ g₂ (eqToHom (congrArg oneCell hf.symm) ≫ m ≫ eqToHom (congrArg oneCell hg)) =
          eqToHom (congrArg functorClass hf.symm) ≫ twoCellEquiv f₁ g₁ m ≫
            eqToHom (congrArg functorClass hg) := by
      rintro f₁ _ g₁ _ rfl rfl m; simp
    have h1 := hEqCast (vertexFiberMap_comp_inverse w) (vertexFiberMap_comp_inverse v) (αFibCell ▷ v₀)
    dsimp only [eqW, eqV, eqToIso.hom, eqToIso.inv]
    rw [h1, twoCellEquiv_whiskerRight]
    have hα : twoCellEquiv (vertexFiberMap w) (vertexFiberMap v) αFibCell =
        HomotopyCategory.homMk (edgeAlphaFib e) := Equiv.apply_symm_apply _ _
    rw [hα, mapHomotopyCategory_map_homMk]
    have hEdgeEq : ((edgeAlphaFib e).map ((ihom spacesLifted.{u}).map rTopSpacesFiberInverse.{u})).edge =
        eBif.edge := by
      apply SSet.yonedaEquiv.symm.injective
      have hCurry : curry shapeOverSpacesFiberMap.{u} ≫
            (ihom spacesLifted.{u}).map rTopSpacesFiberInverse.{u} =
          curry shapeOverSpacesBifunctor.{u} :=
        (curry_natural_right shapeOverSpacesFiberMap.{u} rTopSpacesFiberInverse.{u}).symm
      change SSet.yonedaEquiv.symm ((opEdge e).map (curry shapeOverSpacesFiberMap.{u})).edge ≫
          (ihom spacesLifted.{u}).map rTopSpacesFiberInverse.{u} =
        SSet.yonedaEquiv.symm ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).edge
      rw [yonedaEquiv_symm_edge_map, yonedaEquiv_symm_edge_map, Category.assoc, hCurry]
    have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : ((ihom spacesLifted.{u}).obj spacesLifted.{u}) _⦋0⦌}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (u₁ : Edge a₁ b₁) (u₂ : Edge a₂ b₂), u₁.edge = u₂.edge →
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk u₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk u₂ := by
      rintro a₁ _ b₁ _ rfl rfl u₁ u₂ hu; cases u₁; cases u₂; cases hu; simp
    have hAppMap (v' : rTopOverSpaces.{u} _⦋0⦌) :
        ((ihom spacesLifted.{u}).map rTopSpacesFiberInverse.{u}).app (op ⦋0⦌)
          (functionSpaceVertexEquiv spacesLifted.{u} rTopSpacesFiber.{u} (vertexFiberMap v')) =
        functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u}
          (vertexFiberMap v' ≫ rTopSpacesFiberInverse.{u}) := by
      apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
      rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_right,
        ← SSet.yonedaEquiv_symm_zero, uncurry_functionSpaceVertexEquiv,
        uncurry_functionSpaceVertexEquiv, Category.assoc]
    have hSrc := (hAppMap w).trans (congrArg (functionSpaceVertexEquiv _ _) (vertexFiberMap_comp_inverse w))
    have hTgt := (hAppMap v).trans (congrArg (functionSpaceVertexEquiv _ _) (vertexFiberMap_comp_inverse v))
    have hCast := hEdgeCast hSrc hTgt _ eBif hEdgeEq
    refine Eq.trans ?_ hCast
    congr 1
  have hFinal := congrArg (twoCellEquiv
    (L.map (q_w.inverseImage ≫ q_w.pushforward)) (shapeOverSpacesLiftedFun v)) hPasted
  rw [twoCellEquiv_comp (f := L.map (q_w.inverseImage ≫ q_w.pushforward))
      (g := shapeOverSpacesLiftedFun w) (h := shapeOverSpacesLiftedFun v),
    twoCellEquiv_comp (f := L.map (q_w.inverseImage ≫ q_w.pushforward))
      (g := L.map (q_v.inverseImage ≫ q_v.pushforward)) (h := shapeOverSpacesLiftedFun v),
    hBifTwoCell] at hFinal
  exact hFinal

/-- Edge naturality of `vertexPsi` in `Ho(Fun(𝒮↑, 𝒮↑))`. -/
private theorem shapeOverSpacesLifted_naturality {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    have : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
    have : (vertexCarrier (vertexBase w).1).Quasicategory := vertexCarrier_quasicategory _
    let eBif : ((ihom spacesLifted.{u}).obj spacesLifted.{u}).Edge
        (functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u} (shapeOverSpacesLiftedFun w))
        (functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u} (shapeOverSpacesLiftedFun v)) :=
      { edge := ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).edge
        src_eq := by
          have h := ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).src_eq
          refine h.trans ?_
          apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
          rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
            uncurry_functionSpaceVertexEquiv]
          dsimp only [shapeOverSpacesLiftedFun]
          rw [← Category.assoc]
          refine congrArg (· ≫ shapeOverSpacesBifunctor.{u}) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        tgt_eq := by
          have h := ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).tgt_eq
          refine h.trans ?_
          apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
          rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry,
            uncurry_functionSpaceVertexEquiv]
          dsimp only [shapeOverSpacesLiftedFun]
          rw [← Category.assoc]
          refine congrArg (· ≫ shapeOverSpacesBifunctor.{u}) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const] }
    twoCellEquiv _ _ (vertexPsi w).hom ≫ HomotopyCategory.homMk eBif =
      twoCellEquiv _ _ (uliftTwoCell (shapeCell (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
        (overSpacesMorphism (vertexBase w)) (overSpacesMorphism (vertexBase v)))) ≫
        twoCellEquiv _ _ (vertexPsi v).hom := by
  intro _ _ eBif
  let x := vertexBase v
  let y := vertexBase w
  let p := edgeGeometricMorphism rTopOverSpacesProjection.{u} e
  let q_v := overSpacesMorphism x
  let q_w := overSpacesMorphism y
  let M_p := edgeCorrP e
  have : IsIso M_p.source := edgeCorr_isIso_source _ _ _
  have : IsIso M_p.target := edgeCorr_isIso_target _ _ _
  have hCart_p : IsCartesianFibration M_p.projection := edgeCorr_isCartesianFibration _ _ _
  have hCocart_p : IsCocartesianFibration M_p.projection := edgeCorr_isCocartesianFibration _ _ _
  have : InnerFibration M_p.projection := hCart_p.innerFibration
  have : IsIso (vertexCorr w).source := edgeCorr_isIso_source _ _ _
  have : IsIso (vertexCorr w).target := edgeCorr_isIso_target _ _ _
  have : IsIso (vertexCorr v).source := edgeCorr_isIso_source _ _ _
  have : IsIso (vertexCorr v).target := edgeCorr_isIso_target _ _ _
  have : InnerFibration (vertexCorr w).projection := (edgeCorr_isCartesianFibration _ _ _).innerFibration
  have : InnerFibration (vertexCorr v).projection := (edgeCorr_isCartesianFibration _ _ _).innerFibration
  have : (expCorr M_p).Quasicategory := expCorr_quasicategory M_p hCart_p
  have : (expCorr (vertexCorr w)).Quasicategory :=
    expCorr_quasicategory (vertexCorr w) (edgeCorr_isCartesianFibration _ _ _)
  have : (expCorr (vertexCorr v)).Quasicategory :=
    expCorr_quasicategory (vertexCorr v) (edgeCorr_isCartesianFibration _ _ _)
  obtain ⟨f_p, F_p, hF_p⟩ := M_p.exists_isAssociatedLeft hCocart_p
  obtain ⟨g_p, G_p, hG_p⟩ := M_p.exists_isAssociatedRight hCart_p
  obtain ⟨η_p, hη_p, T_p, hT_p0, hT_p1, hT_pOver, hT_p2⟩ :=
    exists_isUnit_triangle_of_isIso_source M_p hCart_p F_p hF_p G_p hG_p
  obtain ⟨adj_p, hadj_p⟩ := exists_adjunction_oneCell η_p hη_p
  -- Canonical edges in `edgeExp e`
  let eRw_Mw := expMkEdge (vertexCorr w) (vertexRightCyl w)
  let eRv_Mv := expMkEdge (vertexCorr v) (vertexRightCyl v)
  let eGw_Mw := expMkEdge (vertexCorr w) (preRightCyl (vertexCorr w) (vertexRightAssocCyl w) (vertexLeftFun w))
  let eGw'_Mw := expMkEdge (vertexCorr w)
    (preRightCyl (vertexCorr w) (vertexRightAssocCyl w) (vertexLeftFun w ≫ f_p ≫ g_p))
  let eGv_Mv := expMkEdge (vertexCorr v) (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) (vertexLeftFun v))
  let eGv'_Mv := expMkEdge (vertexCorr v)
    (preRightCyl (vertexCorr v) (vertexRightAssocCyl v) (vertexLeftFun w ≫ f_p))
  let eFp_Mp := expMkEdge M_p (preLeftCyl M_p F_p (vertexLeftFun w))
  let eGp_Mp := expMkEdge M_p (preRightCyl M_p G_p (vertexLeftFun w ≫ f_p))
  let eL1_Mp := expMkEdge M_p (edgeL1Cyl e)
  let eRw_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexFiberMap w)))
      ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w))) :=
    castEdge (eRw_Mw.map (edgeJ2 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0w_j2 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1w_j2 e) (op ⦋0⦌)) _)
  let eRv_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexFiberMap v)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v))) :=
    castEdge (eRv_Mv.map (edgeJ1 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
  let eGw_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ vertexRightFun w)))
      ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w))) :=
    castEdge (eGw_Mw.map (edgeJ2 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0w_j2 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1w_j2 e) (op ⦋0⦌)) _)
  let eGw'_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ ((vertexLeftFun w ≫ f_p ≫ g_p) ≫ vertexRightFun w)))
      ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p ≫ g_p))) :=
    castEdge (eGw'_Mw.map (edgeJ2 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0w_j2 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1w_j2 e) (op ⦋0⦌)) _)
  let eGv_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v ≫ vertexRightFun v)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v))) :=
    castEdge (eGv_Mv.map (edgeJ1 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
  let eGv'_σ : (edgeExp e).Edge
      ((edgeK0 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p))) :=
    castEdge (eGv'_Mv.map (edgeJ1 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0v_j1 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
  let eFp_σ : (edgeExp e).Edge
      ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p))) :=
    castEdge (eFp_Mp.map (edgeJ0 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1p_j0 e) (op ⦋0⦌)) _)
  let eGp_σ : (edgeExp e).Edge
      ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ ((vertexLeftFun w ≫ f_p) ≫ g_p)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w ≫ f_p))) :=
    castEdge (eGp_Mp.map (edgeJ0 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1p_j0 e) (op ⦋0⦌)) _)
  let eL1_σ : (edgeExp e).Edge
      ((edgeK1 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun w)))
      ((edgeK2 e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (vertexLeftFun v))) :=
    castEdge (eL1_Mp.map (edgeJ0 e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1p_j0 e) (op ⦋0⦌)) _)
  -- Obtain `θ` and (Eq 2)
  have hFp_cocart (k : spacesLifted.{u} _⦋0⦌) :
      IsCocartesianEdge M_p.projection
        (IntervalCorrespondence.intervalEdge k ≫ (preLeftCyl M_p F_p (vertexLeftFun w)).hom) := by
    dsimp only [preLeftCyl]
    have hk : IntervalCorrespondence.intervalEdge k ≫ (vertexLeftFun w ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge ((vertexLeftFun w).app (op ⦋0⦌) k) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
        rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, hk]; exact hF_p _
  obtain ⟨θ, hθ_spec⟩ := exists_cocartesianCylinderIso M_p hCart_p hCocart_p
    (preLeftCyl M_p F_p (vertexLeftFun w)) hFp_cocart (edgeL1Cyl e) (edgeL1Cyl_cocart e)
  have hEq2 : HomotopyCategory.homMk eFp_σ ≫
      (mapHomotopyCategory (edgeK2 e)).map (twoCellEquiv _ _ θ.hom) = HomotopyCategory.homMk eL1_σ :=
    mapHo_push_right (edgeI1p_j0 e)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI0p_j0 e) (op ⦋0⦌)) _)
      (twoCellEquiv _ _ θ.hom) eFp_Mp eL1_Mp (hθ_spec eFp_Mp eL1_Mp rfl rfl)
  -- (Eq 1), (Eq 3w), (Eq 3v), (Eq 4), (Eq 5)
  have hEq1 := edge_eq1 e
  have hEq3w : (mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho w).hom) ≫
      HomotopyCategory.homMk eGw_σ = HomotopyCategory.homMk eRw_σ :=
    mapHo_push_left (edgeI0w_j2 e)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1w_j2 e) (op ⦋0⦌)) _)
      (twoCellEquiv _ _ (vertexRho w).hom) eRw_Mw eGw_Mw
      ((exists_vertexRho w).choose_spec eRw_Mw eGw_Mw rfl rfl)
  have hEq3v : (mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho v).hom) ≫
      HomotopyCategory.homMk eGv_σ = HomotopyCategory.homMk eRv_σ :=
    mapHo_push_left (edgeI0v_j1 e)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (edgeI1v_j1 e) (op ⦋0⦌)) _)
      (twoCellEquiv _ _ (vertexRho v).hom) eRv_Mv eGv_Mv
      ((exists_vertexRho v).choose_spec eRv_Mv eGv_Mv rfl rfl)
  let eη : ((ihom spacesLifted.{u}).obj (rTopFiber y)).Edge
      (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber y) (vertexLeftFun w))
      (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber y) (vertexLeftFun w ≫ f_p ≫ g_p)) :=
    (η_p.postcompose spacesLifted.{u}).component
      (functionSpaceVertexEquiv spacesLifted.{u} (rTopFiber y) (vertexLeftFun w))
  have heη_class : HomotopyCategory.homMk eη =
      (mapHomotopyCategory ((pre (vertexLeftFun w)).app (rTopFiber y))).map (unitClass η_p) := by
    rw [unitClass, mapHomotopyCategory_map_homMk]
    exact (congrArg HomotopyCategory.homMk (Edge.ext
      (η_p.postcompose_component_pre (vertexLeftFun w)
        (functionSpaceVertexEquiv (rTopFiber y) (rTopFiber y) (𝟙 _))))).symm
  have hEq4 := edge_eq4 e F_p G_p η_p T_p hT_p0 hT_p1 hT_pOver hT_p2
  obtain ⟨μ, hEq5⟩ := edge_comp_right_cyl e f_p g_p G_p hG_p
  -- (Eq 6a) and (Eq 6b) from `rightCylinder_naturality_in_exp`
  have hEq6a : (mapHomotopyCategory (edgeK0 e)).map
        ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w))).map
          (HomotopyCategory.homMk eη)) ≫
      HomotopyCategory.homMk eGw'_σ =
      HomotopyCategory.homMk eGw_σ ≫ (mapHomotopyCategory (edgeK1 e)).map (HomotopyCategory.homMk eη) := by
    have hNat := rightCylinder_naturality_in_exp (vertexCorr w) (vertexRightAssocCyl w) eη
    rw [← mapHomotopyCategory_map_homMk] at hNat
    exact mapHo_push_square (edgeI0w_j2 e) (edgeI1w_j2 e)
      ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w))).map
        (HomotopyCategory.homMk eη))
      (HomotopyCategory.homMk eη) eGw_Mw eGw'_Mw hNat
  have hEq6b : (mapHomotopyCategory (edgeK0 e)).map
        ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun v))).map
          (twoCellEquiv _ _ θ.hom)) ≫
      HomotopyCategory.homMk eGv_σ =
      HomotopyCategory.homMk eGv'_σ ≫ (mapHomotopyCategory (edgeK2 e)).map (twoCellEquiv _ _ θ.hom) := by
    obtain ⟨eθ, heθ⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (twoCellEquiv _ _ θ.hom)
    rw [← heθ]
    have hNat := rightCylinder_naturality_in_exp (vertexCorr v) (vertexRightAssocCyl v) eθ
    rw [← mapHomotopyCategory_map_homMk] at hNat
    exact mapHo_push_square (edgeI0v_j1 e) (edgeI1v_j1 e)
      ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun v))).map
        (HomotopyCategory.homMk eθ))
      (HomotopyCategory.homMk eθ) eGv'_Mv eGv_Mv hNat
  -- Define `C_fib` and chain (Eq 1)–(Eq 6)
  let C_fib : oneCell (vertexLeftFun w ≫ vertexRightFun w) ⟶
      oneCell (vertexLeftFun v ≫ vertexRightFun v) :=
    oneCell (vertexLeftFun w) ◁
      ((Bicategory.leftUnitor (oneCell (vertexRightFun w))).inv ≫
        adj_p.unit ▷ oneCell (vertexRightFun w) ≫
        (Bicategory.associator (oneCell f_p) (oneCell g_p) (oneCell (vertexRightFun w))).hom) ≫
      (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell f_p)
        (oneCell (g_p ≫ vertexRightFun w))).inv ≫
      (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom) ≫
      (θ.hom ▷ oneCell (vertexRightFun v))
  have hC_fib_twoCell : twoCellEquiv (vertexLeftFun w ≫ vertexRightFun w)
        (vertexLeftFun v ≫ vertexRightFun v) C_fib =
      (mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w))).map
          (HomotopyCategory.homMk eη) ≫
        twoCellEquiv ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
          ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
          (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom) ≫
        (mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun v))).map
          (twoCellEquiv (vertexLeftFun w ≫ f_p) (vertexLeftFun v) θ.hom) := by
    have hUnit : twoCellEquiv (vertexLeftFun w ≫ vertexRightFun w)
        ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
        (oneCell (vertexLeftFun w) ◁
          ((Bicategory.leftUnitor (oneCell (vertexRightFun w))).inv ≫
            adj_p.unit ▷ oneCell (vertexRightFun w) ≫
            (Bicategory.associator (oneCell f_p) (oneCell g_p) (oneCell (vertexRightFun w))).hom) ≫
          (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell f_p)
            (oneCell (g_p ≫ vertexRightFun w))).inv) =
        (mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w))).map
          (HomotopyCategory.homMk eη) := by
      have hW := twoCellEquiv_whiskeredUnit_gen (vertexLeftFun w) (vertexRightFun w) f_p g_p adj_p.unit
      have hNat : ((ihom (rTopFiber y)).map (vertexRightFun w)) ≫
            ((pre (vertexLeftFun w)).app rTopSpacesFiber.{u}) =
          ((pre (vertexLeftFun w)).app (rTopFiber y)) ≫
            ((ihom spacesLifted.{u}).map (vertexRightFun w)) :=
        ((pre (vertexLeftFun w)).naturality (vertexRightFun w)).symm
      have hF : mapHomotopyCategory ((ihom (rTopFiber y)).map (vertexRightFun w)) ⋙
            mapHomotopyCategory ((pre (vertexLeftFun w)).app rTopSpacesFiber.{u}) =
          mapHomotopyCategory ((pre (vertexLeftFun w)).app (rTopFiber y)) ⋙
            mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w)) := by
        rw [← mapHo_comp, ← mapHo_comp, hNat]
      have hC := Functor.congr_hom hF (unitClass η_p)
      dsimp only [Functor.comp_map] at hC
      have hUnitEq : twoCellEquiv (𝟙 (rTopFiber y)) (f_p ≫ g_p) adj_p.unit = unitClass η_p := by
        rw [hadj_p]; exact Equiv.apply_symm_apply _ _
      refine hW.trans ?_
      rw [hUnitEq, heη_class]
      exact hC
    have hComp1 : twoCellEquiv (vertexLeftFun w ≫ vertexRightFun w)
          (vertexLeftFun v ≫ vertexRightFun v) C_fib =
        twoCellEquiv (vertexLeftFun w ≫ vertexRightFun w)
          ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
          (oneCell (vertexLeftFun w) ◁
            ((Bicategory.leftUnitor (oneCell (vertexRightFun w))).inv ≫
              adj_p.unit ▷ oneCell (vertexRightFun w) ≫
              (Bicategory.associator (oneCell f_p) (oneCell g_p) (oneCell (vertexRightFun w))).hom) ≫
            (Bicategory.associator (oneCell (vertexLeftFun w)) (oneCell f_p)
              (oneCell (g_p ≫ vertexRightFun w))).inv) ≫
        twoCellEquiv ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
          ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
          (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom) ≫
        twoCellEquiv ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
          (vertexLeftFun v ≫ vertexRightFun v)
          (θ.hom ▷ oneCell (vertexRightFun v)) := by
      dsimp only [C_fib]
      rw [← Category.assoc (oneCell (vertexLeftFun w) ◁ _),
        twoCellEquiv_comp (f := vertexLeftFun w ≫ vertexRightFun w)
          (g := (vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
          (h := vertexLeftFun v ≫ vertexRightFun v),
        twoCellEquiv_comp (f := (vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
          (g := (vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
          (h := vertexLeftFun v ≫ vertexRightFun v)]
    rw [hComp1, hUnit, twoCellEquiv_whiskerRight]
  have hEq1' : (mapHomotopyCategory (edgeK0 e)).map (HomotopyCategory.homMk (edgeAlphaFib e)) ≫
        HomotopyCategory.homMk eRv_σ =
      HomotopyCategory.homMk eRw_σ ≫ HomotopyCategory.homMk eL1_σ := hEq1
  have hEq4' : (mapHomotopyCategory (edgeK1 e)).map (HomotopyCategory.homMk eη) ≫
        HomotopyCategory.homMk eGp_σ =
      HomotopyCategory.homMk eFp_σ := hEq4
  have hEq5' : HomotopyCategory.homMk eGw'_σ ≫ HomotopyCategory.homMk eGp_σ =
      (mapHomotopyCategory (edgeK0 e)).map
        (twoCellEquiv ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
          ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
          (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom)) ≫
      HomotopyCategory.homMk eGv'_σ := hEq5
  have hChain : (mapHomotopyCategory (edgeK0 e)).map
        (HomotopyCategory.homMk (edgeAlphaFib e) ≫ twoCellEquiv _ _ (vertexRho v).hom) ≫
      HomotopyCategory.homMk eGv_σ =
      (mapHomotopyCategory (edgeK0 e)).map
        (twoCellEquiv _ _ (vertexRho w).hom ≫ twoCellEquiv _ _ C_fib) ≫
      HomotopyCategory.homMk eGv_σ := by
    calc
      (mapHomotopyCategory (edgeK0 e)).map
            (HomotopyCategory.homMk (edgeAlphaFib e) ≫ twoCellEquiv _ _ (vertexRho v).hom) ≫
          HomotopyCategory.homMk eGv_σ
          = (mapHomotopyCategory (edgeK0 e)).map (HomotopyCategory.homMk (edgeAlphaFib e)) ≫
              ((mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho v).hom) ≫
                HomotopyCategory.homMk eGv_σ) := by
            rw [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = (mapHomotopyCategory (edgeK0 e)).map (HomotopyCategory.homMk (edgeAlphaFib e)) ≫
            HomotopyCategory.homMk eRv_σ := by rw [hEq3v]
      _ = HomotopyCategory.homMk eRw_σ ≫ HomotopyCategory.homMk eL1_σ := hEq1'
      _ = ((mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho w).hom) ≫
              HomotopyCategory.homMk eGw_σ) ≫
            (HomotopyCategory.homMk eFp_σ ≫
              (mapHomotopyCategory (edgeK2 e)).map (twoCellEquiv _ _ θ.hom)) := by
            rw [hEq3w, hEq2]
      _ = (mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho w).hom) ≫
            (HomotopyCategory.homMk eGw_σ ≫
              (mapHomotopyCategory (edgeK1 e)).map (HomotopyCategory.homMk eη)) ≫
            HomotopyCategory.homMk eGp_σ ≫
            (mapHomotopyCategory (edgeK2 e)).map (twoCellEquiv _ _ θ.hom) := by
            rw [← hEq4']; simp only [Category.assoc]
      _ = (mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho w).hom) ≫
            (mapHomotopyCategory (edgeK0 e)).map
              ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w))).map
                (HomotopyCategory.homMk eη)) ≫
            (HomotopyCategory.homMk eGw'_σ ≫ HomotopyCategory.homMk eGp_σ) ≫
            (mapHomotopyCategory (edgeK2 e)).map (twoCellEquiv _ _ θ.hom) := by
            rw [← hEq6a]; simp only [Category.assoc]
      _ = (mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho w).hom) ≫
            (mapHomotopyCategory (edgeK0 e)).map
              ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w))).map
                (HomotopyCategory.homMk eη)) ≫
            (mapHomotopyCategory (edgeK0 e)).map
              (twoCellEquiv ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
                ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
                (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom)) ≫
            (HomotopyCategory.homMk eGv'_σ ≫
              (mapHomotopyCategory (edgeK2 e)).map (twoCellEquiv _ _ θ.hom)) := by
            rw [hEq5']; simp only [Category.assoc]
      _ = (mapHomotopyCategory (edgeK0 e)).map (twoCellEquiv _ _ (vertexRho w).hom) ≫
            (mapHomotopyCategory (edgeK0 e)).map
              ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun w))).map
                (HomotopyCategory.homMk eη)) ≫
            (mapHomotopyCategory (edgeK0 e)).map
              (twoCellEquiv ((vertexLeftFun w ≫ f_p) ≫ g_p ≫ vertexRightFun w)
                ((vertexLeftFun w ≫ f_p) ≫ vertexRightFun v)
                (oneCell (vertexLeftFun w ≫ f_p) ◁ μ.hom)) ≫
            (mapHomotopyCategory (edgeK0 e)).map
              ((mapHomotopyCategory ((ihom spacesLifted.{u}).map (vertexRightFun v))).map
                (twoCellEquiv (vertexLeftFun w ≫ f_p) (vertexLeftFun v) θ.hom)) ≫
            HomotopyCategory.homMk eGv_σ := by rw [← hEq6b]
      _ = (mapHomotopyCategory (edgeK0 e)).map
            (twoCellEquiv _ _ (vertexRho w).hom ≫ twoCellEquiv _ _ C_fib) ≫
          HomotopyCategory.homMk eGv_σ := by
            rw [hC_fib_twoCell]
            simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  -- Cancel `eGv_σ` using `edge_cancel_eGv`
  have hFibEq : HomotopyCategory.homMk (edgeAlphaFib e) ≫ twoCellEquiv _ _ (vertexRho v).hom =
      twoCellEquiv _ _ (vertexRho w).hom ≫ twoCellEquiv _ _ C_fib :=
    edge_cancel_eGv e _ _ hChain
  -- Lift `hFibEq` to `HoQCat` and paste with the left square
  have hHoFib :
      (twoCellEquiv (vertexFiberMap w) (vertexFiberMap v)).symm
          (HomotopyCategory.homMk (edgeAlphaFib e)) ≫ (vertexRho v).hom =
        (vertexRho w).hom ≫ C_fib := by
    apply (twoCellEquiv _ _).injective
    rw [twoCellEquiv_comp, twoCellEquiv_comp]
    change HomotopyCategory.homMk (edgeAlphaFib e) ≫ twoCellEquiv _ _ (vertexRho v).hom = _
    exact hFibEq
  exact shapeOverSpacesLifted_naturality_paste e f_p g_p ⟨F_p, hF_p⟩ adj_p θ μ hHoFib

end EdgeNaturality

/-! ### Section 6: Natural isomorphism on homotopy categories (HTT Remark 7.1.6.6) -/

section PublicComparison

/-- The vertex isomorphism `functorClass (q_v^* q_{v*}) ≅ functorClass (shapeOverSpacesFun v)` in
`hFun(𝒮, 𝒮)`, obtained by transporting `vertexPsi v` down along the equivalence `uliftFunUp`. -/
private def vertexFunctorIso (v : rTopOverSpaces.{u} _⦋0⦌) :
    functorClass ((overSpacesMorphism (vertexBase v)).inverseImage ≫
        (overSpacesMorphism (vertexBase v)).pushforward) ≅
      functorClass (shapeOverSpacesFun v) :=
  let eqv := uliftFunUpEquivalence spaces.{u} spaces.{u}
  let f1 := (overSpacesMorphism (vertexBase v)).inverseImage ≫
    (overSpacesMorphism (vertexBase v)).pushforward
  let f2 := shapeOverSpacesFun v
  let hIso : (uliftFunUp spaces.{u} spaces.{u}).obj (functorClass f1) ≅
      (uliftFunUp spaces.{u} spaces.{u}).obj (functorClass f2) :=
    eqToIso (uliftFunUp_obj_functorClass f1) ≪≫
      { hom := twoCellEquiv _ _ (vertexPsi v).hom
        inv := twoCellEquiv _ _ (vertexPsi v).inv
        hom_inv_id := by rw [← twoCellEquiv_comp, Iso.hom_inv_id, twoCellEquiv_id]
        inv_hom_id := by rw [← twoCellEquiv_comp, Iso.inv_hom_id, twoCellEquiv_id] } ≪≫
      eqToIso (congrArg functorClass (uliftFunctor_map_shapeOverSpacesFun v).symm) ≪≫
      eqToIso (uliftFunUp_obj_functorClass f2).symm
  eqv.fullyFaithfulFunctor.preimageIso hIso

private theorem uliftFunUp_map_vertexFunctorIso (v : rTopOverSpaces.{u} _⦋0⦌) :
    (uliftFunUp spaces.{u} spaces.{u}).map (vertexFunctorIso v).hom =
      eqToHom (uliftFunUp_obj_functorClass _) ≫
        twoCellEquiv _ _ (vertexPsi v).hom ≫
        eqToHom (congrArg functorClass (uliftFunctor_map_shapeOverSpacesFun v).symm) ≫
        eqToHom (uliftFunUp_obj_functorClass _).symm := by
  dsimp only [vertexFunctorIso]
  rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  simp only [Iso.trans_hom, eqToIso.hom]

/-- The vertex isomorphism in `hPro(𝒮)` between `(homotopyCategoryULiftDown proSpaces).obj
(shapeOverSpaces v)` and `toposShape (overSpacesMorphism (vertexBase v))`. -/
private def vertexProIso (v : rTopOverSpaces.{u} _⦋0⦌) :
    (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).obj
        ((mapHomotopyCategory shapeOverSpaces.{u}).obj (HomotopyCategory.mk v)) ≅
      HomotopyCategory.mk (toposShape (overSpacesMorphism (vertexBase v))) :=
  let hObj : (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).obj
        ((mapHomotopyCategory shapeOverSpaces.{u}).obj (HomotopyCategory.mk v)) =
      HomotopyCategory.mk (proVertex (shapeOverSpacesFun v) (isProSpace_shapeOverSpacesFun v)) :=
    congrArg HomotopyCategory.mk (congrArg ULift.down (shapeOverSpaces_app_vertex v))
  let hPro := isProSpace_shapeFunctor (overSpacesMorphism (vertexBase v))
  let hSh := isProSpace_shapeOverSpacesFun v
  eqToIso hObj ≪≫
    { hom := proHomEquiv hPro hSh (vertexFunctorIso v).hom
      inv := proHomEquiv hSh hPro (vertexFunctorIso v).inv
      hom_inv_id := by
        rw [← proHomEquiv_comp hSh hPro hSh, (vertexFunctorIso v).inv_hom_id, proHomEquiv_id]
      inv_hom_id := by
        rw [← proHomEquiv_comp hPro hSh hPro, (vertexFunctorIso v).hom_inv_id, proHomEquiv_id]
        rfl }

private theorem uliftOp_map_edge {X : SSet.{u + 2}} {Y : SSet.{u + 1}}
    (f : X.op ⟶ L.obj Y) {v w : X _⦋0⦌} (e : Edge v w) :
    (edgeULiftDown (e.map (SSet.opFunctorCompOpFunctorIso.inv.app X ≫
      SSet.opFunctor.map f ≫ (uliftOpIso.{u + 1, u + 2} Y).hom))).edge =
    SSet.opObjEquiv.symm (f.app (op ⦋1⦌) (opEdge e).edge).down := rfl

private theorem ulift_comp_subcomplex_val {X : SSet.{u + 2}} {Y : SSet.{u + 1}}
    (A : Y.Subcomplex) (f : X ⟶ L.obj (A : SSet.{u + 1})) (g : X ⟶ L.obj Y)
    (h : f ≫ L.map A.ι = g) {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    (f.app n x).down.val = (g.app n x).down := by
  subst h; rfl

private def shapeOverSpacesFunEdge {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    ((ihom spaces.{u}).obj spaces.{u}).Edge
      (functionSpaceVertexEquiv spaces.{u} spaces.{u} (shapeOverSpacesFun w))
      (functionSpaceVertexEquiv spaces.{u} spaces.{u} (shapeOverSpacesFun v)) where
  edge := (edgeULiftDown ((opEdge e).map shapeOverSpacesOpToFun.{u})).edge
  src_eq := (edgeULiftDown ((opEdge e).map shapeOverSpacesOpToFun.{u})).src_eq.trans
    (congrArg ULift.down (shapeOverSpacesOpToFun_app_vertex w))
  tgt_eq := (edgeULiftDown ((opEdge e).map shapeOverSpacesOpToFun.{u})).tgt_eq.trans
    (congrArg ULift.down (shapeOverSpacesOpToFun_app_vertex v))

private def shapeOverSpacesBifEdge {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    ((ihom spacesLifted.{u}).obj spacesLifted.{u}).Edge
      (functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u} (shapeOverSpacesLiftedFun w))
      (functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u} (shapeOverSpacesLiftedFun v)) where
  edge := ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).edge
  src_eq := by
    refine ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).src_eq.trans ?_
    apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left,
      uncurry_curry, uncurry_functionSpaceVertexEquiv]
    dsimp only [shapeOverSpacesLiftedFun]
    rw [← Category.assoc]
    refine congrArg (· ≫ shapeOverSpacesBifunctor.{u}) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  tgt_eq := by
    refine ((opEdge e).map (curry shapeOverSpacesBifunctor.{u})).tgt_eq.trans ?_
    apply SSet.yonedaEquiv.symm.injective; apply uncurry_injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left,
      uncurry_curry, uncurry_functionSpaceVertexEquiv]
    dsimp only [shapeOverSpacesLiftedFun]
    rw [← Category.assoc]
    refine congrArg (· ≫ shapeOverSpacesBifunctor.{u}) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

private theorem shapeOverSpacesHomotopyIso_leftEdge {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    eqToHom (congrArg HomotopyCategory.mk (congrArg ULift.down (shapeOverSpaces_app_vertex v))).symm ≫
    (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
      ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ≫
    eqToHom (congrArg HomotopyCategory.mk (congrArg ULift.down (shapeOverSpaces_app_vertex w))) =
    proHomEquiv (isProSpace_shapeOverSpacesFun w) (isProSpace_shapeOverSpacesFun v)
      (HomotopyCategory.homMk (shapeOverSpacesFunEdge e)) := by
  have hMap : (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
        ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) =
      HomotopyCategory.homMk (edgeULiftDown (e.map shapeOverSpaces.{u})) := by
    rw [mapHomotopyCategory_map_homMk, homotopyCategoryULiftDown_map]
  rw [hMap, proHomEquiv_homMk]
  have hEqEdge : (edgeULiftDown (e.map shapeOverSpaces.{u})).edge =
      (opEdge (proSpaceEdge (isProSpace_shapeOverSpacesFun w)
        (isProSpace_shapeOverSpacesFun v) (shapeOverSpacesFunEdge e))).edge := by
    rw [show shapeOverSpaces.{u} = SSet.opFunctorCompOpFunctorIso.inv.app rTopOverSpaces.{u} ≫
        SSet.opFunctor.map shapeOverSpacesOp.{u} ≫
        (uliftOpIso.{u + 1, u + 2} (proSpaceFunctors.{u} : SSet.{u + 1})).hom from rfl,
      uliftOp_map_edge]
    apply SSet.opObjEquiv.injective
    change (shapeOverSpacesOp.{u}.app (op ⦋1⦌) (opEdge e).edge).down =
      (proSpaceEdge (isProSpace_shapeOverSpacesFun w)
        (isProSpace_shapeOverSpacesFun v) (shapeOverSpacesFunEdge e)).edge
    apply Subtype.ext
    exact ulift_comp_subcomplex_val proSpaceFunctors.{u} shapeOverSpacesOp.{u}
      shapeOverSpacesOpToFun.{u} shapeOverSpacesOp_comp_ι.{u} (opEdge e).edge
  have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : proSpaces.{u} _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (u₁ : proSpaces.{u}.Edge a₁ b₁) (u₂ : proSpaces.{u}.Edge a₂ b₂), u₁.edge = u₂.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ HomotopyCategory.homMk u₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = HomotopyCategory.homMk u₂ := by
    rintro a₁ _ b₁ _ rfl rfl u₁ u₂ hu; cases u₁; cases u₂; cases hu; simp
  exact hEdgeCast (congrArg ULift.down (shapeOverSpaces_app_vertex v))
    (congrArg ULift.down (shapeOverSpaces_app_vertex w)) _ _ hEqEdge

private theorem edge_ulift_inv_comp_hom {X B : SSet.{u + 2}} {C : SSet.{u + 1}}
    (g : X ⟶ B) (i : B ≅ L.obj C) {x y : X _⦋0⦌} (e : Edge x y) :
    (i.inv.app (op ⦋1⦌)) (ULift.up (((g ≫ i.hom).app (op ⦋1⦌) e.edge).down)) =
    g.app (op ⦋1⦌) e.edge := by
  have h : (g ≫ i.hom) ≫ i.inv = g := by
    rw [Category.assoc, i.hom_inv_id, Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge

private theorem uliftFunUp_map_homMk_of_edge_eq {A B : SSet.{u + 1}}
    {f g : A ⟶ B} {f' g' : L.obj A ⟶ L.obj B} (hf : L.map f = f') (hg : L.map g = g')
    (u₁ : ((ihom A).obj B).Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g))
    (u₂ : ((ihom (L.obj A)).obj (L.obj B)).Edge
      (functionSpaceVertexEquiv (L.obj A) (L.obj B) f')
      (functionSpaceVertexEquiv (L.obj A) (L.obj B) g'))
    (hu : ((edgeULiftUp u₁).map (uliftIhomIso.{u + 1, u + 2} A B).inv).edge = u₂.edge) :
    (uliftFunUp A B).map (HomotopyCategory.homMk u₁) =
      eqToHom (uliftFunUp_obj_functorClass f) ≫
      eqToHom (congrArg functorClass hf) ≫
      HomotopyCategory.homMk u₂ ≫
      eqToHom (congrArg functorClass hg).symm ≫
      eqToHom (uliftFunUp_obj_functorClass g).symm := by
  subst hf hg
  dsimp only [uliftFunUp, Functor.comp_map]
  rw [homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
  have hEdgeCast : ∀ {a₁ a₂ b₁ b₂ : ((ihom (L.obj A)).obj (L.obj B)) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂), e₁.edge = e₂.edge →
      HomotopyCategory.homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫
        HomotopyCategory.homMk e₂ ≫ eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    rintro a₁ _ b₁ _ rfl rfl e₁ e₂ h; cases e₁; cases e₂; cases h; simp
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    hEdgeCast (uliftIhomIso_inv_app_vertex f) (uliftIhomIso_inv_app_vertex g) _ u₂ hu

private theorem shapeOverSpacesHomotopyIso_uliftFunEdge {v w : rTopOverSpaces.{u} _⦋0⦌}
    (e : Edge v w) :
    (uliftFunUp spaces.{u} spaces.{u}).map (HomotopyCategory.homMk (shapeOverSpacesFunEdge e)) =
      eqToHom (uliftFunUp_obj_functorClass (shapeOverSpacesFun w)) ≫
      eqToHom (congrArg functorClass (uliftFunctor_map_shapeOverSpacesFun w)) ≫
      HomotopyCategory.homMk (shapeOverSpacesBifEdge e) ≫
      eqToHom (congrArg functorClass (uliftFunctor_map_shapeOverSpacesFun v)).symm ≫
      eqToHom (uliftFunUp_obj_functorClass (shapeOverSpacesFun v)).symm :=
  uliftFunUp_map_homMk_of_edge_eq (uliftFunctor_map_shapeOverSpacesFun w)
    (uliftFunctor_map_shapeOverSpacesFun v) (shapeOverSpacesFunEdge e) (shapeOverSpacesBifEdge e)
    (edge_ulift_inv_comp_hom (curry shapeOverSpacesBifunctor.{u})
      (uliftIhomIso.{u + 1, u + 2} spaces.{u} spaces.{u}) (opEdge e))

private theorem shapeOverSpacesHomotopyIso_shapeUlift {v w : rTopOverSpaces.{u} _⦋0⦌}
    (e : Edge v w) :
    let p := edgeGeometricMorphism rTopOverSpacesProjection.{u} e
    let q_v := overSpacesMorphism (vertexBase v)
    let q_w := overSpacesMorphism (vertexBase w)
    (uliftFunUp spaces.{u} spaces.{u}).map (shapeClass p q_w q_v) =
      eqToHom (uliftFunUp_obj_functorClass (q_w.inverseImage ≫ q_w.pushforward)) ≫
        twoCellEquiv (L.map (q_w.inverseImage ≫ q_w.pushforward))
          (L.map (q_v.inverseImage ≫ q_v.pushforward))
          (uliftTwoCell (shapeCell p q_w q_v)) ≫
        eqToHom (uliftFunUp_obj_functorClass (q_v.inverseImage ≫ q_v.pushforward)).symm := by
  intro p q_v q_w
  have : (vertexCarrier (vertexBase v).1).Quasicategory := vertexCarrier_quasicategory _
  have : (vertexCarrier (vertexBase w).1).Quasicategory := vertexCarrier_quasicategory _
  have h : twoCellEquiv (L.map (q_w.inverseImage ≫ q_w.pushforward))
        (L.map (q_v.inverseImage ≫ q_v.pushforward))
        (uliftTwoCell (shapeCell p q_w q_v)) =
      eqToHom (uliftFunUp_obj_functorClass (q_w.inverseImage ≫ q_w.pushforward)).symm ≫
        (uliftFunUp spaces.{u} spaces.{u}).map (shapeClass p q_w q_v) ≫
        eqToHom (uliftFunUp_obj_functorClass (q_v.inverseImage ≫ q_v.pushforward)) :=
    twoCellEquiv_uliftTwoCell (shapeCell p q_w q_v)
  rw [h]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem shapeOverSpacesHomotopyIso_naturality {v w : rTopOverSpaces.{u} _⦋0⦌}
    (e : Edge v w) :
    (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
        ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ≫
      (vertexProIso w).hom =
    (vertexProIso v).hom ≫
      shapeMap (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
        (overSpacesMorphism (vertexBase w)) (overSpacesMorphism (vertexBase v)) := by
  let p := edgeGeometricMorphism rTopOverSpacesProjection.{u} e
  let q_v := overSpacesMorphism (vertexBase v)
  let q_w := overSpacesMorphism (vertexBase w)
  rw [shapeMap_eq_proHomEquiv]
  have hLeftEdge := shapeOverSpacesHomotopyIso_leftEdge e
  dsimp only [vertexProIso, Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc]
  have hGoal :
      proHomEquiv (isProSpace_shapeOverSpacesFun w) (isProSpace_shapeOverSpacesFun v)
          (HomotopyCategory.homMk (shapeOverSpacesFunEdge e)) ≫
        proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeOverSpacesFun w)
          (vertexFunctorIso w).hom =
      proHomEquiv (isProSpace_shapeFunctor q_v) (isProSpace_shapeOverSpacesFun v)
          (vertexFunctorIso v).hom ≫
        proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeFunctor q_v)
          (shapeClass p q_w q_v) := by
    rw [← proHomEquiv_comp (isProSpace_shapeFunctor q_w) (isProSpace_shapeOverSpacesFun w)
          (isProSpace_shapeOverSpacesFun v),
        ← proHomEquiv_comp (isProSpace_shapeFunctor q_w) (isProSpace_shapeFunctor q_v)
          (isProSpace_shapeOverSpacesFun v)]
    congr 1
    apply (uliftFunUpEquivalence spaces.{u} spaces.{u}).fullyFaithfulFunctor.map_injective
    change (uliftFunUp spaces.{u} spaces.{u}).map
        ((vertexFunctorIso w).hom ≫ HomotopyCategory.homMk (shapeOverSpacesFunEdge e)) =
      (uliftFunUp spaces.{u} spaces.{u}).map (shapeClass p q_w q_v ≫ (vertexFunctorIso v).hom)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      uliftFunUp_map_vertexFunctorIso w, uliftFunUp_map_vertexFunctorIso v,
      shapeOverSpacesHomotopyIso_shapeUlift e, shapeOverSpacesHomotopyIso_uliftFunEdge e]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact shapeOverSpacesLifted_naturality e
  let hObj (z : rTopOverSpaces.{u} _⦋0⦌) :
      (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).obj
          ((mapHomotopyCategory shapeOverSpaces.{u}).obj (HomotopyCategory.mk z)) =
        HomotopyCategory.mk (proVertex (shapeOverSpacesFun z) (isProSpace_shapeOverSpacesFun z)) :=
    congrArg HomotopyCategory.mk (congrArg ULift.down (shapeOverSpaces_app_vertex z))
  calc
    ((homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
          ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ≫
        eqToHom (hObj w)) ≫
      proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeOverSpacesFun w)
        (vertexFunctorIso w).hom
        = eqToHom (hObj v) ≫
            (eqToHom (hObj v).symm ≫ (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
                ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ≫
              eqToHom (hObj w)) ≫
            proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeOverSpacesFun w)
              (vertexFunctorIso w).hom := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    _ = eqToHom (hObj v) ≫
          proHomEquiv (isProSpace_shapeOverSpacesFun w) (isProSpace_shapeOverSpacesFun v)
            (HomotopyCategory.homMk (shapeOverSpacesFunEdge e)) ≫
          proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeOverSpacesFun w)
            (vertexFunctorIso w).hom :=
        congrArg (eqToHom (hObj v) ≫ · ≫
          proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeOverSpacesFun w)
            (vertexFunctorIso w).hom) hLeftEdge
    _ = eqToHom (hObj v) ≫
          proHomEquiv (isProSpace_shapeFunctor q_v) (isProSpace_shapeOverSpacesFun v)
            (vertexFunctorIso v).hom ≫
          proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeFunctor q_v)
            (shapeClass p q_w q_v) :=
        congrArg (eqToHom (hObj v) ≫ ·) hGoal
    _ = (eqToHom (hObj v) ≫
          proHomEquiv (isProSpace_shapeFunctor q_v) (isProSpace_shapeOverSpacesFun v)
            (vertexFunctorIso v).hom) ≫
          proHomEquiv (isProSpace_shapeFunctor q_w) (isProSpace_shapeFunctor q_v)
            (shapeClass p q_w q_v) := (Category.assoc _ _ _).symm

private theorem shapeFunctor_map_homMk_eqToHom {K : SSet.{u + 2}}
    (ι : K ⟶ (rTop.{u} : SSet.{u + 2}))
    (Q : ∀ v : K _⦋0⦌, GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ v).1) spaces.{u})
    {x y : K _⦋0⦌} (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier (ι.app _ x).1) (vertexCarrier (ι.app _ y).1))
    (hp : AreHomotopic p.pushforward (edgePushforward (e.map ι))) :
    shapeMap p (Q y) (Q x) ≫ eqToHom (shapeFunctor_obj_mk ι Q y).symm =
      eqToHom (shapeFunctor_obj_mk ι Q x).symm ≫ (shapeFunctor ι Q).map (HomotopyCategory.homMk e) := by
  rw [shapeFunctor_map_homMk ι Q e p hp]; simp

private theorem overSpacesObjEq (v : rTopOverSpaces.{u} _⦋0⦌) :
    HomotopyCategory.mk (toposShape (overSpacesMorphism (vertexBase v))) =
    (shapeFunctor rTopOverSpacesProjection.{u}
      (fun z ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) z))).obj
        (HomotopyCategory.mk v) :=
  (shapeFunctor_obj_mk rTopOverSpacesProjection.{u}
    (fun z ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) z)) v).symm

set_option backward.isDefEq.respectTransparency true in
private theorem shapeOverSpacesHomotopyIso_nat {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w) :
    (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
        ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ≫
      (vertexProIso w ≪≫ eqToIso (overSpacesObjEq w)).hom =
    (vertexProIso v ≪≫ eqToIso (overSpacesObjEq v)).hom ≫
      (shapeFunctor rTopOverSpacesProjection.{u}
        (fun z ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) z))).map
          (HomotopyCategory.homMk e) := by
  have hNat := shapeOverSpacesHomotopyIso_naturality e
  have hStep :
      shapeMap (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
        (overSpacesMorphism (vertexBase w)) (overSpacesMorphism (vertexBase v)) ≫
        eqToHom (overSpacesObjEq w) =
      eqToHom (overSpacesObjEq v) ≫
        (shapeFunctor rTopOverSpacesProjection.{u}
          (fun z ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) z))).map
            (HomotopyCategory.homMk e) :=
    shapeFunctor_map_homMk_eqToHom rTopOverSpacesProjection.{u}
      (fun z ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) z)) e
      (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
      (areHomotopic_edgeGeometricMorphism_pushforward rTopOverSpacesProjection.{u} e)
  calc
    (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
          ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ≫
        (vertexProIso w ≪≫ eqToIso (overSpacesObjEq w)).hom
        = ((homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
              ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ≫
            (vertexProIso w).hom) ≫ eqToHom (overSpacesObjEq w) :=
          (Category.assoc _ _ _).symm
    _ = ((vertexProIso v).hom ≫
            shapeMap (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
              (overSpacesMorphism (vertexBase w)) (overSpacesMorphism (vertexBase v))) ≫
          eqToHom (overSpacesObjEq w) := congrArg (· ≫ eqToHom (overSpacesObjEq w)) hNat
    _ = (vertexProIso v).hom ≫
          shapeMap (edgeGeometricMorphism rTopOverSpacesProjection.{u} e)
            (overSpacesMorphism (vertexBase w)) (overSpacesMorphism (vertexBase v)) ≫
          eqToHom (overSpacesObjEq w) := Category.assoc _ _ _
    _ = (vertexProIso v).hom ≫ eqToHom (overSpacesObjEq v) ≫
          (shapeFunctor rTopOverSpacesProjection.{u}
            (fun z ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) z))).map
              (HomotopyCategory.homMk e) := congrArg ((vertexProIso v).hom ≫ ·) hStep
    _ = (vertexProIso v ≪≫ eqToIso (overSpacesObjEq v)).hom ≫
          (shapeFunctor rTopOverSpacesProjection.{u}
            (fun z ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) z))).map
              (HomotopyCategory.homMk e) := (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency true in
/-- **HTT Remark 7.1.6.6 (over `𝒮`, comparison on homotopy categories).** The homotopy-category
functor induced by the coherent ∞-functor `shapeOverSpaces : RTop_{/𝒮} ⟶ Pro(𝒮)` is naturally
isomorphic to `shapeFunctor` (HTT Remarks 7.1.6.3–7.1.6.6). -/
def shapeOverSpacesHomotopyIso :
    mapHomotopyCategory shapeOverSpaces.{u} ⋙ homotopyCategoryULiftDown.{u + 2} proSpaces.{u} ≅
      shapeFunctor rTopOverSpacesProjection.{u}
        (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v)) :=
  Truncated.HomotopyCategory.mkNatIso (V := (truncation 2).obj rTopOverSpaces.{u})
    (fun v ↦ vertexProIso v ≪≫ eqToIso (overSpacesObjEq v))
    fun _ _ eT ↦ shapeOverSpacesHomotopyIso_nat (Edge.ofTruncated (X := rTopOverSpaces.{u}) eT)

/-- **HTT Remark 7.1.6.6 (over `𝒮`, lifted form).** `mapHomotopyCategory shapeOverSpaces` is
naturally isomorphic to `shapeFunctor ... ⋙ homotopyCategoryULiftUp proSpaces`. -/
def shapeOverSpacesHomotopyIsoUp :
    mapHomotopyCategory shapeOverSpaces.{u} ≅
      shapeFunctor rTopOverSpacesProjection.{u}
          (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v)) ⋙
        homotopyCategoryULiftUp.{u + 2} proSpaces.{u} :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (mapHomotopyCategory shapeOverSpaces.{u})
      (homotopyCategoryULiftEquivalence.{u + 2} proSpaces.{u}).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight shapeOverSpacesHomotopyIso.{u}
      (homotopyCategoryULiftUp.{u + 2} proSpaces.{u})

private theorem sectionProjEq (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    rTopOverSpacesProjection.{u}.app (op ⦋0⦌) (rTopOverSpacesSection.{u}.app (op ⦋0⦌) x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app rTopOverSpacesSection_projection.{u} (op ⦋0⦌)) x

set_option backward.isDefEq.respectTransparency true in
private theorem sectionObjEq (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (shapeFunctor rTopOverSpacesProjection.{u}
      (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v))).obj
        ((mapHomotopyCategory rTopOverSpacesSection.{u}).obj (HomotopyCategory.mk x)) =
      shapeFunctorRTop.{u}.obj (HomotopyCategory.mk x) :=
  (shapeFunctor_obj_mk rTopOverSpacesProjection.{u} _ _).trans
    ((congrArg (fun z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦
      HomotopyCategory.mk (toposShape (overSpacesMorphism z))) (sectionProjEq x)).trans
      (shapeFunctorRTop_obj_mk x).symm)

set_option backward.isDefEq.respectTransparency true in
private theorem sectionCompShapeFunctorIso_naturality {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge x y) :
    (shapeFunctor rTopOverSpacesProjection.{u}
        (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v))).map
        ((mapHomotopyCategory rTopOverSpacesSection.{u}).map (HomotopyCategory.homMk e)) ≫
      eqToHom (sectionObjEq y) =
    eqToHom (sectionObjEq x) ≫ shapeFunctorRTop.{u}.map (HomotopyCategory.homMk e) := by
  have hProj (z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
      rTopOverSpacesProjection.{u}.app (op ⦋0⦌) (rTopOverSpacesSection.{u}.app (op ⦋0⦌) z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app rTopOverSpacesSection_projection.{u} (op ⦋0⦌)) z
  let p := edgeGeometricMorphism (𝟙 (rTop.{u} : SSet.{u + 2})) e
  have hp : AreHomotopic p.pushforward (edgePushforward e) := by
    have h := areHomotopic_edgeGeometricMorphism_pushforward (𝟙 (rTop.{u} : SSet.{u + 2})) e
    have hId : e.map (𝟙 (rTop.{u} : SSet.{u + 2})) = e := Edge.ext rfl
    rwa [hId] at h
  have hp' := areHomotopic_edgeGeometricMorphism_pushforward rTopOverSpacesProjection.{u}
    (e.map rTopOverSpacesSection.{u})
  have hSecMap : (shapeFunctor rTopOverSpacesProjection.{u}
        (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v))).map
        ((mapHomotopyCategory rTopOverSpacesSection.{u}).map (HomotopyCategory.homMk e)) =
      shapeMap (edgeGeometricMorphism rTopOverSpacesProjection.{u} (e.map rTopOverSpacesSection.{u}))
        (overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌)
          (rTopOverSpacesSection.{u}.app (op ⦋0⦌) y)))
        (overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌)
          (rTopOverSpacesSection.{u}.app (op ⦋0⦌) x))) :=
    (congrArg (shapeFunctor rTopOverSpacesProjection.{u}
        (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v))).map
      (mapHomotopyCategory_map_homMk rTopOverSpacesSection.{u} e)).trans
      (shapeFunctor_map_homMk rTopOverSpacesProjection.{u}
        (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v))
        (e.map rTopOverSpacesSection.{u}) _ hp')
  rw [hSecMap, shapeFunctorRTop_map_homMk e p hp]
  have hEdgeProj : (e.map rTopOverSpacesSection.{u}).map rTopOverSpacesProjection.{u} =
      ⟨e.edge, e.src_eq.trans (hProj x).symm, e.tgt_eq.trans (hProj y).symm⟩ := by
    apply Edge.ext
    change (rTopOverSpacesSection.{u} ≫ rTopOverSpacesProjection.{u}).app (op ⦋1⦌) e.edge = e.edge
    rw [rTopOverSpacesSection_projection.{u}]; rfl
  let x' := rTopOverSpacesProjection.{u}.app (op ⦋0⦌) (rTopOverSpacesSection.{u}.app (op ⦋0⦌) x)
  let y' := rTopOverSpacesProjection.{u}.app (op ⦋0⦌) (rTopOverSpacesSection.{u}.app (op ⦋0⦌) y)
  have hx' : x' = x := hProj x
  have hy' : y' = y := hProj y
  have hGeneral : ∀ (x₀ y₀ : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (hx : x₀ = x) (hy : y₀ = y)
      (e' : Edge x₀ y₀), e'.edge = e.edge →
      ∀ (p' : GeometricMorphism.{u, u + 1} (vertexCarrier x₀.1) (vertexCarrier y₀.1)),
        AreHomotopic p'.pushforward (edgePushforward e') →
        shapeMap p' (overSpacesMorphism y₀) (overSpacesMorphism x₀) ≫
          eqToHom (congrArg (fun z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦
            HomotopyCategory.mk (toposShape (overSpacesMorphism z))) hy) =
        eqToHom (congrArg (fun z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ ↦
          HomotopyCategory.mk (toposShape (overSpacesMorphism z))) hx) ≫
          shapeMap p (overSpacesMorphism y) (overSpacesMorphism x) := by
    rintro _ _ rfl rfl e' he' p' hp₀
    cases e'; cases e; cases he'
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact shapeMap_congr (overSpacesMorphism _) (overSpacesMorphism _) p
      ((p'.areHomotopic_pushforward_iff_inverseImage p).1 (hp₀.trans hp.symm))
  exact hGeneral x' y' hx' hy' ((e.map rTopOverSpacesSection.{u}).map rTopOverSpacesProjection.{u})
    (by rw [hEdgeProj]; rfl) _ hp'

set_option backward.isDefEq.respectTransparency true in
private def sectionCompShapeFunctorIso :
    mapHomotopyCategory rTopOverSpacesSection.{u} ⋙
        shapeFunctor rTopOverSpacesProjection.{u}
          (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v)) ≅
      shapeFunctorRTop.{u} :=
  Truncated.HomotopyCategory.mkNatIso (V := (truncation 2).obj (rTop.{u} : SSet.{u + 2}))
    (fun x ↦ eqToIso (sectionObjEq x)) fun _ _ eT ↦
      sectionCompShapeFunctorIso_naturality (Edge.ofTruncated (X := (rTop.{u} : SSet.{u + 2})) eT)

/-- **HTT Remark 7.1.6.6 (comparison on homotopy categories).** The homotopy-category functor
induced by the coherent ∞-functor `coherentShapeFunctor : RTop ⟶ Pro(𝒮)` is naturally isomorphic
to `shapeFunctorRTop : hRTop ⥤ hPro(𝒮)`. -/
def coherentShapeFunctorHomotopyIso :
    mapHomotopyCategory coherentShapeFunctor.{u} ⋙ homotopyCategoryULiftDown.{u + 2} proSpaces.{u} ≅
      shapeFunctorRTop.{u} :=
  Functor.isoWhiskerRight
      (IntervalCorrespondence.mapHomotopyCategoryCompIso rTopOverSpacesSection.{u}
        shapeOverSpaces.{u})
      (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (mapHomotopyCategory rTopOverSpacesSection.{u})
      shapeOverSpacesHomotopyIso.{u} ≪≫
    sectionCompShapeFunctorIso.{u}

/-- **HTT Remark 7.1.6.6 (lifted form).** `mapHomotopyCategory coherentShapeFunctor` is naturally
isomorphic to `shapeFunctorRTop ⋙ homotopyCategoryULiftUp proSpaces`. -/
def coherentShapeFunctorHomotopyIsoUp :
    mapHomotopyCategory coherentShapeFunctor.{u} ≅
      shapeFunctorRTop.{u} ⋙ homotopyCategoryULiftUp.{u + 2} proSpaces.{u} :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (mapHomotopyCategory coherentShapeFunctor.{u})
      (homotopyCategoryULiftEquivalence.{u + 2} proSpaces.{u}).unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight coherentShapeFunctorHomotopyIso.{u}
      (homotopyCategoryULiftUp.{u + 2} proSpaces.{u})

/-- **HTT Remark 7.1.6.6 (independence of geometric morphisms to `𝒮`).** `coherentShapeFunctor`
agrees on homotopy categories with `shapeFunctor (𝟙 _) Q` for any choice `Q` of geometric morphisms
to `𝒮`. -/
def coherentShapeFunctorHomotopyIso_of_choices
    (Q : ∀ v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌,
      GeometricMorphism.{u, u + 1} (vertexCarrier v.1) spaces.{u}) :
    mapHomotopyCategory coherentShapeFunctor.{u} ⋙ homotopyCategoryULiftDown.{u + 2} proSpaces.{u} ≅
      shapeFunctor (𝟙 _) Q :=
  coherentShapeFunctorHomotopyIso.{u} ≪≫ shapeFunctorRTopIso Q

/-- On the vertex of any ∞-topos `X`, `coherentShapeFunctor` agrees up to equivalence in `Pro(𝒮)`
with `toposShape q` for any geometric morphism `q : X ⟶ 𝒮`. -/
theorem nonempty_coherentShapeFunctor_obj_iso {X : SSet.{u + 1}}
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Nonempty ((homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).obj
        ((mapHomotopyCategory coherentShapeFunctor.{u}).obj
          (HomotopyCategory.mk (toposVertex q.sourceTopos))) ≅
      HomotopyCategory.mk (toposShape q)) := by
  obtain ⟨e⟩ := nonempty_shapeFunctorRTop_obj_iso q
  exact ⟨(coherentShapeFunctorHomotopyIso.{u}.app
    (HomotopyCategory.mk (toposVertex q.sourceTopos))) ≪≫ e⟩

/-- An edge of `RTop_{/𝒮}` is sent by `shapeOverSpaces` to an equivalence in `Pro(𝒮)` if and only
if its underlying geometric morphism is a shape equivalence. -/
theorem isIso_shapeOverSpaces_map_homMk_iff {v w : rTopOverSpaces.{u} _⦋0⦌} (e : Edge v w)
    (p : GeometricMorphism.{u, u + 1}
      (vertexCarrier (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v).1)
      (vertexCarrier (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) w).1))
    (hp : AreHomotopic p.pushforward (edgePushforward (e.map rTopOverSpacesProjection.{u})))
    (q : GeometricMorphism.{u, u + 1}
      (vertexCarrier (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) w).1) spaces.{u}) :
    IsIso ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ↔
      IsShapeEquivalence p q := by
  have hDown : IsIso ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) ↔
      IsIso ((homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
        ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e))) :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_reflects_iso _ (homotopyCategoryULiftDown.{u + 2} proSpaces.{u})⟩
  rw [hDown]
  have hNat := shapeOverSpacesHomotopyIso.{u}.hom.naturality (HomotopyCategory.homMk e)
  have hEq : (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
        ((mapHomotopyCategory shapeOverSpaces.{u}).map (HomotopyCategory.homMk e)) =
      shapeOverSpacesHomotopyIso.{u}.hom.app (HomotopyCategory.mk v) ≫
        (shapeFunctor rTopOverSpacesProjection.{u}
          (fun u ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) u))).map
          (HomotopyCategory.homMk e) ≫
        shapeOverSpacesHomotopyIso.{u}.inv.app (HomotopyCategory.mk w) := by
    change (mapHomotopyCategory shapeOverSpaces.{u} ⋙ homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
      (HomotopyCategory.homMk e) = _
    rw [← Category.assoc, ← hNat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [hEq]
  constructor
  · intro h
    have : IsIso ((shapeFunctor rTopOverSpacesProjection.{u}
        (fun u ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) u))).map
        (HomotopyCategory.homMk e)) := by
      have h1 : (shapeFunctor rTopOverSpacesProjection.{u}
          (fun u ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) u))).map
          (HomotopyCategory.homMk e) =
          shapeOverSpacesHomotopyIso.{u}.inv.app (HomotopyCategory.mk v) ≫
          (shapeOverSpacesHomotopyIso.{u}.hom.app (HomotopyCategory.mk v) ≫
            (shapeFunctor rTopOverSpacesProjection.{u}
              (fun u ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) u))).map
              (HomotopyCategory.homMk e) ≫
            shapeOverSpacesHomotopyIso.{u}.inv.app (HomotopyCategory.mk w)) ≫
          shapeOverSpacesHomotopyIso.{u}.hom.app (HomotopyCategory.mk w) := by
        simp only [Iso.inv_hom_id_app_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      rw [h1]; infer_instance
    exact (isIso_shapeFunctor_map_homMk_iff rTopOverSpacesProjection.{u} _ e p hp q).1 this
  · intro h
    have : IsIso ((shapeFunctor rTopOverSpacesProjection.{u}
        (fun u ↦ overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) u))).map
        (HomotopyCategory.homMk e)) :=
      (isIso_shapeFunctor_map_homMk_iff rTopOverSpacesProjection.{u} _ e p hp q).2 h
    infer_instance

/-- **HTT Remark 7.1.6.6 (shape equivalences).** An edge of `RTop` is sent by
`coherentShapeFunctor` to an equivalence in `Pro(𝒮)` if and only if its underlying geometric
morphism is a shape equivalence. -/
theorem isIso_coherentShapeFunctor_map_homMk_iff {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : Edge x y)
    (p : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) (vertexCarrier y.1))
    (hp : AreHomotopic p.pushforward (edgePushforward e))
    (q : GeometricMorphism.{u, u + 1} (vertexCarrier y.1) spaces.{u}) :
    IsIso ((mapHomotopyCategory coherentShapeFunctor.{u}).map (HomotopyCategory.homMk e)) ↔
      IsShapeEquivalence p q := by
  have hDown : IsIso ((mapHomotopyCategory coherentShapeFunctor.{u}).map (HomotopyCategory.homMk e)) ↔
      IsIso ((homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
        ((mapHomotopyCategory coherentShapeFunctor.{u}).map (HomotopyCategory.homMk e))) :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ isIso_of_reflects_iso _ (homotopyCategoryULiftDown.{u + 2} proSpaces.{u})⟩
  rw [hDown]
  have hNat := coherentShapeFunctorHomotopyIso.{u}.hom.naturality (HomotopyCategory.homMk e)
  have hEq : (homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
        ((mapHomotopyCategory coherentShapeFunctor.{u}).map (HomotopyCategory.homMk e)) =
      coherentShapeFunctorHomotopyIso.{u}.hom.app (HomotopyCategory.mk x) ≫
        shapeFunctorRTop.{u}.map (HomotopyCategory.homMk e) ≫
        coherentShapeFunctorHomotopyIso.{u}.inv.app (HomotopyCategory.mk y) := by
    change (mapHomotopyCategory coherentShapeFunctor.{u} ⋙ homotopyCategoryULiftDown.{u + 2} proSpaces.{u}).map
      (HomotopyCategory.homMk e) = _
    rw [← Category.assoc, ← hNat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [hEq]
  constructor
  · intro h
    have : IsIso (shapeFunctorRTop.{u}.map (HomotopyCategory.homMk e)) := by
      have h1 : shapeFunctorRTop.{u}.map (HomotopyCategory.homMk e) =
          coherentShapeFunctorHomotopyIso.{u}.inv.app (HomotopyCategory.mk x) ≫
          (coherentShapeFunctorHomotopyIso.{u}.hom.app (HomotopyCategory.mk x) ≫
            shapeFunctorRTop.{u}.map (HomotopyCategory.homMk e) ≫
            coherentShapeFunctorHomotopyIso.{u}.inv.app (HomotopyCategory.mk y)) ≫
          coherentShapeFunctorHomotopyIso.{u}.hom.app (HomotopyCategory.mk y) := by
        simp only [Iso.inv_hom_id_app_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
      rw [h1]; infer_instance
    exact (isIso_shapeFunctorRTop_map_homMk_iff e p hp q).1 this
  · intro h
    have : IsIso (shapeFunctorRTop.{u}.map (HomotopyCategory.homMk e)) :=
      (isIso_shapeFunctorRTop_map_homMk_iff e p hp q).2 h
    infer_instance

end PublicComparison

end

end HigherToposTheory.ToposShape
