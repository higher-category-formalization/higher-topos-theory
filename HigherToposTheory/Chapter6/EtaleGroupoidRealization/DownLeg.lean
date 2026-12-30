module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Terminal shift comparison following
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

Descend the four `ShiftLegs` classifier actions (`ClassifierRight.rightFunctor` on the two rows
and two columns of `square e` at the shared `op` corner labels of
`s := reverseShift (shiftOpSquare X e)`) through `homotopyCategoryULiftDown` and
`JoinedLeg.joinedValueDownFunctor` to the actual `ShiftReturn.CornerFaces` sides:
1. Establish naturality of `mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f) ⋙
   homotopyCategoryULiftDown.{w} D` against `homotopyCategoryULiftDown.{w} C ⋙
   mapHomotopyCategory f` as an exact functor equality (and canonical `eqToIso` with identity
   components on `HomotopyCategory.mk`), and extend it across endpoint casts and
   `JoinedLeg.joinedValueDownFunctor`.
2. Given any lifted comparison `old : I ⋙ C ≅ A ⋙ mapHomotopyCategory ((SSet.uliftFunctor).map f)`
   (or along `g` with `g = (SSet.uliftFunctor).map f`), construct the canonical descended
   isomorphism `I ⋙ (C ⋙ downD) ≅ (A ⋙ downC) ⋙ mapHomotopyCategory f`, identify its component
   as `downD.map (old.hom.app x)` up to the endpoint cast, and collapse the two-edge `CornerFaces`
   composites into `downN.map (...)` for direct use with `JoinedTopLegEq.faceCoordinates`.
3. Specialize to `ClassifierRight.rightFunctor` for any `ShiftLegs.ShiftLeg` and simultaneously
   across all four sides `(ci, cg, cr, ck)` of `ShiftLegs.shiftLegs` and
   `ShiftLegs.shiftCylinderLegs`, preserving categorical equivalences under postcomposition with
   `homotopyCategoryULiftDown` and `joinedValueDownFunctor`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section

/-! ### 1. Naturality of `homotopyCategoryULiftDown` and equivalence preservation -/

private theorem functor_eq_map_eqToHom
    {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    {F G : 𝒜 ⥤ ℬ} (h : F = G) {z₁ z₂ : 𝒜} (α : z₁ ⟶ z₂) :
    F.map α ≫ eqToHom (Functor.congr_obj h z₂) =
      eqToHom (Functor.congr_obj h z₁) ≫ G.map α := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Exact functor-level naturality of `homotopyCategoryULiftDown` against `mapHomotopyCategory`
on `SSet.uliftFunctor.map f`. -/
private theorem mapHomotopyCategory_uliftFunctor_comp_down
    {C D : SSet.{v}} (f : C ⟶ D) :
    mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f) ⋙
      homotopyCategoryULiftDown.{w} D =
    homotopyCategoryULiftDown.{w} C ⋙ mapHomotopyCategory f := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem mapHomotopyCategory_uliftFunctor_comp_down_obj
    {C D : SSet.{v}} (f : C ⟶ D)
    (z : HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C)) :
    (homotopyCategoryULiftDown.{w} D).obj
      ((mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f)).obj z) =
    (mapHomotopyCategory f).obj ((homotopyCategoryULiftDown.{w} C).obj z) :=
  Functor.congr_obj (mapHomotopyCategory_uliftFunctor_comp_down.{v, w} f) z

@[simp]
private theorem mapHomotopyCategory_uliftFunctor_comp_down_obj_mk
    {C D : SSet.{v}} (f : C ⟶ D)
    (x : ((SSet.uliftFunctor.{w, v}).obj C) _⦋0⦌) :
    (homotopyCategoryULiftDown.{w} D).obj
      ((mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f)).obj (HomotopyCategory.mk x)) =
    (mapHomotopyCategory f).obj
      ((homotopyCategoryULiftDown.{w} C).obj (HomotopyCategory.mk x)) :=
  rfl

private theorem mapHomotopyCategory_uliftFunctor_comp_down_map
    {C D : SSet.{v}} (f : C ⟶ D)
    {z₁ z₂ : HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C)} (α : z₁ ⟶ z₂) :
    (homotopyCategoryULiftDown.{w} D).map
        ((mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f)).map α) ≫
      eqToHom (mapHomotopyCategory_uliftFunctor_comp_down_obj f z₂) =
    eqToHom (mapHomotopyCategory_uliftFunctor_comp_down_obj f z₁) ≫
      (mapHomotopyCategory f).map ((homotopyCategoryULiftDown.{w} C).map α) :=
  functor_eq_map_eqToHom (mapHomotopyCategory_uliftFunctor_comp_down.{v, w} f) α

set_option backward.isDefEq.respectTransparency false in
private theorem mapHomotopyCategory_uliftFunctor_comp_down_map_mk
    {C D : SSet.{v}} (f : C ⟶ D)
    {x₁ x₂ : ((SSet.uliftFunctor.{w, v}).obj C) _⦋0⦌}
    (α : HomotopyCategory.mk x₁ ⟶ HomotopyCategory.mk x₂) :
    (homotopyCategoryULiftDown.{w} D).map
      ((mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f)).map α) =
    (mapHomotopyCategory f).map ((homotopyCategoryULiftDown.{w} C).map α) := by
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using
    mapHomotopyCategory_uliftFunctor_comp_down_map f α

/-- The canonical natural isomorphism witnessing naturality of `homotopyCategoryULiftDown`,
whose components on `HomotopyCategory.mk x` are literally identities. -/
private def mapHomotopyCategoryULiftDownIso {C D : SSet.{v}} (f : C ⟶ D) :
    mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f) ⋙
      homotopyCategoryULiftDown.{w} D ≅
    homotopyCategoryULiftDown.{w} C ⋙ mapHomotopyCategory f :=
  eqToIso (mapHomotopyCategory_uliftFunctor_comp_down.{v, w} f)

@[simp]
private theorem mapHomotopyCategoryULiftDownIso_hom_app
    {C D : SSet.{v}} (f : C ⟶ D)
    (z : HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C)) :
    (mapHomotopyCategoryULiftDownIso.{v, w} f).hom.app z =
      eqToHom (mapHomotopyCategory_uliftFunctor_comp_down_obj f z) := by
  simp only [mapHomotopyCategoryULiftDownIso, eqToIso.hom, eqToHom_app]

@[simp]
private theorem mapHomotopyCategoryULiftDownIso_inv_app
    {C D : SSet.{v}} (f : C ⟶ D)
    (z : HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C)) :
    (mapHomotopyCategoryULiftDownIso.{v, w} f).inv.app z =
      eqToHom (mapHomotopyCategory_uliftFunctor_comp_down_obj f z).symm := by
  simp only [mapHomotopyCategoryULiftDownIso, eqToIso.inv, eqToHom_app]

@[simp]
private theorem mapHomotopyCategoryULiftDownIso_hom_app_mk
    {C D : SSet.{v}} (f : C ⟶ D)
    (x : ((SSet.uliftFunctor.{w, v}).obj C) _⦋0⦌) :
    (mapHomotopyCategoryULiftDownIso.{v, w} f).hom.app (HomotopyCategory.mk x) =
      𝟙 ((mapHomotopyCategory f).obj
        ((homotopyCategoryULiftDown.{w} C).obj (HomotopyCategory.mk x))) := by
  simp only [mapHomotopyCategoryULiftDownIso_hom_app]
  rfl

@[simp]
private theorem mapHomotopyCategoryULiftDownIso_inv_app_mk
    {C D : SSet.{v}} (f : C ⟶ D)
    (x : ((SSet.uliftFunctor.{w, v}).obj C) _⦋0⦌) :
    (mapHomotopyCategoryULiftDownIso.{v, w} f).inv.app (HomotopyCategory.mk x) =
      𝟙 ((homotopyCategoryULiftDown.{w} D).obj
        ((mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f)).obj
          (HomotopyCategory.mk x))) := by
  simp only [mapHomotopyCategoryULiftDownIso_inv_app]
  rfl

/-- Naturality of `homotopyCategoryULiftDown` for a map `g` equal to `(SSet.uliftFunctor).map f`. -/
private theorem mapHomotopyCategory_comp_down_of_eq
    {C D : SSet.{v}} (f : C ⟶ D)
    {g : (SSet.uliftFunctor.{w, v}).obj C ⟶ (SSet.uliftFunctor.{w, v}).obj D}
    (hg : g = (SSet.uliftFunctor.{w, v}).map f) :
    mapHomotopyCategory g ⋙ homotopyCategoryULiftDown.{w} D =
      homotopyCategoryULiftDown.{w} C ⋙ mapHomotopyCategory f :=
  (congrArg (· ⋙ homotopyCategoryULiftDown.{w} D) (congrArg mapHomotopyCategory hg)).trans
    (mapHomotopyCategory_uliftFunctor_comp_down.{v, w} f)

private def mapHomotopyCategoryULiftDownIsoOfEq
    {C D : SSet.{v}} (f : C ⟶ D)
    {g : (SSet.uliftFunctor.{w, v}).obj C ⟶ (SSet.uliftFunctor.{w, v}).obj D}
    (hg : g = (SSet.uliftFunctor.{w, v}).map f) :
    mapHomotopyCategory g ⋙ homotopyCategoryULiftDown.{w} D ≅
      homotopyCategoryULiftDown.{w} C ⋙ mapHomotopyCategory f :=
  eqToIso (mapHomotopyCategory_comp_down_of_eq f hg)

/-- Universe-down functor across an endpoint simplicial-set equality
`hM : M = (SSet.uliftFunctor.{w, v}).obj C`, generalizing `JoinedLeg.joinedValueDownFunctor`. -/
private abbrev castULiftDownFunctor
    {M : SSet.{max v w}} {C : SSet.{v}} (hM : M = (SSet.uliftFunctor.{w, v}).obj C) :
    HomotopyCategory M ⥤ HomotopyCategory C :=
  mapHomotopyCategory (eqToHom hM) ⋙ homotopyCategoryULiftDown.{w} C

set_option backward.isDefEq.respectTransparency false in
private theorem castULiftDownFunctor_rfl (C : SSet.{v}) :
    castULiftDownFunctor.{v, w} (rfl : (SSet.uliftFunctor.{w, v}).obj C = _) =
      homotopyCategoryULiftDown.{w} C := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem joinedValueDownFunctor_rfl (C₂ : SmallQuasicategory.{u + 1}) :
    joinedValueDownFunctor (rfl : (op C₂ : ambientOppositeQuasicategories.{u + 1}) = op C₂) =
      homotopyCategoryULiftDown.{u + 2} C₂.1 :=
  castULiftDownFunctor_rfl.{u + 1, u + 2} C₂.1

/-- Naturality of `castULiftDownFunctor` across endpoint casts `hM₀` and `hM₁`. -/
private theorem mapHomotopyCategory_comp_castULiftDownFunctor
    {M₀ M₁ : SSet.{max v w}} {C D : SSet.{v}}
    (hM₀ : M₀ = (SSet.uliftFunctor.{w, v}).obj C)
    (hM₁ : M₁ = (SSet.uliftFunctor.{w, v}).obj D)
    (f : C ⟶ D) (g : M₀ ⟶ M₁)
    (hg : g ≫ eqToHom hM₁ = eqToHom hM₀ ≫ (SSet.uliftFunctor.{w, v}).map f) :
    mapHomotopyCategory g ⋙ castULiftDownFunctor hM₁ =
      castULiftDownFunctor hM₀ ⋙ mapHomotopyCategory f := by
  subst hM₀ hM₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hg
  rw [castULiftDownFunctor_rfl, castULiftDownFunctor_rfl]
  exact mapHomotopyCategory_comp_down_of_eq f hg

/-- Naturality of `JoinedLeg.joinedValueDownFunctor` across ambient vertex equalities
`hv₀ : v₀ = op C₀` and `hv₁ : v₁ = op C₁`. -/
private theorem mapHomotopyCategory_comp_joinedValueDownFunctor
    {v₀ v₁ : ambientOppositeQuasicategories.{u + 1}}
    {C₀ C₁ : SmallQuasicategory.{u + 1}}
    (hv₀ : v₀ = op C₀) (hv₁ : v₁ = op C₁)
    (f : C₀.1 ⟶ C₁.1)
    (g : ambientPresheaf.{u + 1}.value v₀ ⟶ ambientPresheaf.{u + 1}.value v₁)
    (hg : g ≫ eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₁) =
      eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₀) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map f) :
    mapHomotopyCategory g ⋙ joinedValueDownFunctor hv₁ =
      joinedValueDownFunctor hv₀ ⋙ mapHomotopyCategory f :=
  mapHomotopyCategory_comp_castULiftDownFunctor
    (congrArg ambientPresheaf.{u + 1}.value hv₀)
    (congrArg ambientPresheaf.{u + 1}.value hv₁) f g hg

/-- Postcomposition with `homotopyCategoryULiftDown` preserves categorical equivalences. -/
private theorem isEquivalence_comp_homotopyCategoryULiftDown
    {𝒜 : Type*} [Category* 𝒜] {C : SSet.{v}}
    (F : 𝒜 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C))
    (hF : F.IsEquivalence) :
    (F ⋙ homotopyCategoryULiftDown.{w} C).IsEquivalence :=
  ((@Functor.asEquivalence _ _ _ _ F hF).trans
    (homotopyCategoryULiftDown.{w} C).asEquivalence).isEquivalence_functor

private theorem isEquivalence_comp_mapHomotopyCategory_eqToHom
    {𝒜 : Type*} [Category* 𝒜] {M N : SSet.{v}} (hMN : M = N)
    (F : 𝒜 ⥤ HomotopyCategory M) (hF : F.IsEquivalence) :
    (F ⋙ mapHomotopyCategory (eqToHom hMN)).IsEquivalence := by
  subst hMN
  have hId : mapHomotopyCategory (eqToHom (rfl : M = M)) = 𝟭 (HomotopyCategory M) :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id M)
  rw [hId]
  exact hF

private theorem isEquivalence_castULiftDownFunctor
    {M : SSet.{max v w}} {C : SSet.{v}} (hM : M = (SSet.uliftFunctor.{w, v}).obj C) :
    (castULiftDownFunctor hM).IsEquivalence := by
  subst hM
  rw [castULiftDownFunctor_rfl]
  infer_instance

private theorem isEquivalence_comp_castULiftDownFunctor
    {𝒜 : Type*} [Category* 𝒜] {M : SSet.{max v w}} {C : SSet.{v}}
    (hM : M = (SSet.uliftFunctor.{w, v}).obj C)
    (F : 𝒜 ⥤ HomotopyCategory M) (hF : F.IsEquivalence) :
    (F ⋙ castULiftDownFunctor hM).IsEquivalence :=
  ((@Functor.asEquivalence _ _ _ _ F hF).trans
    (@Functor.asEquivalence _ _ _ _ (castULiftDownFunctor hM)
      (isEquivalence_castULiftDownFunctor hM))).isEquivalence_functor

private theorem isEquivalence_joinedValueDownFunctor
    {v : ambientOppositeQuasicategories.{u + 1}} {C₂ : SmallQuasicategory.{u + 1}}
    (hv : v = op C₂) :
    (joinedValueDownFunctor hv).IsEquivalence :=
  isEquivalence_castULiftDownFunctor (congrArg ambientPresheaf.{u + 1}.value hv)

private theorem isEquivalence_comp_joinedValueDownFunctor
    {𝒜 : Type*} [Category* 𝒜]
    {v : ambientOppositeQuasicategories.{u + 1}} {C₂ : SmallQuasicategory.{u + 1}}
    (hv : v = op C₂)
    (F : 𝒜 ⥤ HomotopyCategory (ambientPresheaf.{u + 1}.value v))
    (hF : F.IsEquivalence) :
    (F ⋙ joinedValueDownFunctor hv).IsEquivalence :=
  isEquivalence_comp_castULiftDownFunctor
    (congrArg ambientPresheaf.{u + 1}.value hv) F hF

/-! ### 2. Descent of lifted comparisons and component formulas -/

/-- Canonical descent of a lifted comparison
`old : I ⋙ C ≅ A ⋙ mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f)` through
`homotopyCategoryULiftDown` to `I ⋙ (C ⋙ downD) ≅ (A ⋙ downC) ⋙ mapHomotopyCategory f`. -/
private def downLegIso
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {C₀ D₀ : SSet.{v}} (f : C₀ ⟶ D₀)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj D₀)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f)) :
    I ⋙ (C ⋙ homotopyCategoryULiftDown.{w} D₀) ≅
      (A ⋙ homotopyCategoryULiftDown.{w} C₀) ⋙ mapHomotopyCategory f :=
  (Functor.associator I C (homotopyCategoryULiftDown.{w} D₀)).symm ≪≫
    Functor.isoWhiskerRight old (homotopyCategoryULiftDown.{w} D₀) ≪≫
    Functor.associator A (mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f))
      (homotopyCategoryULiftDown.{w} D₀) ≪≫
    Functor.isoWhiskerLeft A (mapHomotopyCategoryULiftDownIso.{v, w} f) ≪≫
    (Functor.associator A (homotopyCategoryULiftDown.{w} C₀) (mapHomotopyCategory f)).symm

private theorem downLegIso_hom_app
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {C₀ D₀ : SSet.{v}} (f : C₀ ⟶ D₀)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj D₀)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f))
    (x : 𝒰) :
    (downLegIso f old).hom.app x =
      (homotopyCategoryULiftDown.{w} D₀).map (old.hom.app x) ≫
        eqToHom (mapHomotopyCategory_uliftFunctor_comp_down_obj f (A.obj x)) := by
  simp only [downLegIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    mapHomotopyCategoryULiftDownIso_hom_app, Category.comp_id, Category.id_comp]

private theorem downLegIso_inv_app
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {C₀ D₀ : SSet.{v}} (f : C₀ ⟶ D₀)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj D₀)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory ((SSet.uliftFunctor.{w, v}).map f))
    (x : 𝒰) :
    (downLegIso f old).inv.app x =
      eqToHom (mapHomotopyCategory_uliftFunctor_comp_down_obj f (A.obj x)).symm ≫
        (homotopyCategoryULiftDown.{w} D₀).map (old.inv.app x) := by
  simp only [downLegIso, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv,
    Functor.isoWhiskerLeft_inv, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    mapHomotopyCategoryULiftDownIso_inv_app, Category.comp_id, Category.id_comp]

/-- Canonical descent of a lifted comparison `old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g`
along `hg : g = (SSet.uliftFunctor.{w, v}).map f`. -/
private def downLegIsoOfEq
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {C₀ D₀ : SSet.{v}} (f : C₀ ⟶ D₀)
    {g : (SSet.uliftFunctor.{w, v}).obj C₀ ⟶ (SSet.uliftFunctor.{w, v}).obj D₀}
    (hg : g = (SSet.uliftFunctor.{w, v}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj D₀)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g) :
    I ⋙ (C ⋙ homotopyCategoryULiftDown.{w} D₀) ≅
      (A ⋙ homotopyCategoryULiftDown.{w} C₀) ⋙ mapHomotopyCategory f :=
  (Functor.associator I C (homotopyCategoryULiftDown.{w} D₀)).symm ≪≫
    Functor.isoWhiskerRight old (homotopyCategoryULiftDown.{w} D₀) ≪≫
    Functor.associator A (mapHomotopyCategory g) (homotopyCategoryULiftDown.{w} D₀) ≪≫
    Functor.isoWhiskerLeft A (mapHomotopyCategoryULiftDownIsoOfEq f hg) ≪≫
    (Functor.associator A (homotopyCategoryULiftDown.{w} C₀) (mapHomotopyCategory f)).symm

/-- `downLegIsoOfEq` agrees identically with transporting `old` along `hg` and applying
`downLegIso` (no alternate isomorphism choice). -/
private theorem downLegIsoOfEq_eq_downLegIso
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {C₀ D₀ : SSet.{v}} (f : C₀ ⟶ D₀)
    {g : (SSet.uliftFunctor.{w, v}).obj C₀ ⟶ (SSet.uliftFunctor.{w, v}).obj D₀}
    (hg : g = (SSet.uliftFunctor.{w, v}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj D₀)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g) :
    downLegIsoOfEq f hg old =
      downLegIso f
        (old ≪≫ Functor.isoWhiskerLeft A (eqToIso (congrArg mapHomotopyCategory hg))) := by
  subst hg
  apply Iso.ext
  ext x
  simp only [downLegIsoOfEq, downLegIso, eqToIso_refl, Functor.isoWhiskerLeft_refl, Iso.trans_refl]
  rfl

private theorem downLegIsoOfEq_hom_app
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {C₀ D₀ : SSet.{v}} (f : C₀ ⟶ D₀)
    {g : (SSet.uliftFunctor.{w, v}).obj C₀ ⟶ (SSet.uliftFunctor.{w, v}).obj D₀}
    (hg : g = (SSet.uliftFunctor.{w, v}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj D₀)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g)
    (x : 𝒰) :
    (downLegIsoOfEq f hg old).hom.app x =
      (homotopyCategoryULiftDown.{w} D₀).map (old.hom.app x) ≫
        eqToHom (Functor.congr_obj (mapHomotopyCategory_comp_down_of_eq f hg) (A.obj x)) := by
  simp only [downLegIsoOfEq, mapHomotopyCategoryULiftDownIsoOfEq, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, eqToIso.hom, eqToHom_app, Category.comp_id, Category.id_comp]

private theorem downLegIsoOfEq_inv_app
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {C₀ D₀ : SSet.{v}} (f : C₀ ⟶ D₀)
    {g : (SSet.uliftFunctor.{w, v}).obj C₀ ⟶ (SSet.uliftFunctor.{w, v}).obj D₀}
    (hg : g = (SSet.uliftFunctor.{w, v}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj C₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj D₀)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g)
    (x : 𝒰) :
    (downLegIsoOfEq f hg old).inv.app x =
      eqToHom (Functor.congr_obj (mapHomotopyCategory_comp_down_of_eq f hg) (A.obj x)).symm ≫
        (homotopyCategoryULiftDown.{w} D₀).map (old.inv.app x) := by
  simp only [downLegIsoOfEq, mapHomotopyCategoryULiftDownIsoOfEq, Iso.trans_inv, Iso.symm_inv,
    Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, eqToIso.inv, eqToHom_app, Category.comp_id, Category.id_comp]

/-- Descent of a lifted comparison across endpoint casts `hM₀` and `hM₁` (in particular
`JoinedLeg.joinedValueDownFunctor` when `hM₀`, `hM₁` come from ambient vertex equalities). -/
private def castDownLegIso
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {M₀ M₁ : SSet.{max v w}} {C₀ D₀ : SSet.{v}}
    (hM₀ : M₀ = (SSet.uliftFunctor.{w, v}).obj C₀)
    (hM₁ : M₁ = (SSet.uliftFunctor.{w, v}).obj D₀)
    (f : C₀ ⟶ D₀) (g : M₀ ⟶ M₁)
    (hg : g ≫ eqToHom hM₁ = eqToHom hM₀ ≫ (SSet.uliftFunctor.{w, v}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory M₀}
    {C : 𝒲 ⥤ HomotopyCategory M₁}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g) :
    I ⋙ (C ⋙ castULiftDownFunctor hM₁) ≅
      (A ⋙ castULiftDownFunctor hM₀) ⋙ mapHomotopyCategory f :=
  (Functor.associator I C (castULiftDownFunctor hM₁)).symm ≪≫
    Functor.isoWhiskerRight old (castULiftDownFunctor hM₁) ≪≫
    Functor.associator A (mapHomotopyCategory g) (castULiftDownFunctor hM₁) ≪≫
    Functor.isoWhiskerLeft A
      (eqToIso (mapHomotopyCategory_comp_castULiftDownFunctor hM₀ hM₁ f g hg)) ≪≫
    (Functor.associator A (castULiftDownFunctor hM₀) (mapHomotopyCategory f)).symm

private theorem castDownLegIso_hom_app
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {M₀ M₁ : SSet.{max v w}} {C₀ D₀ : SSet.{v}}
    (hM₀ : M₀ = (SSet.uliftFunctor.{w, v}).obj C₀)
    (hM₁ : M₁ = (SSet.uliftFunctor.{w, v}).obj D₀)
    (f : C₀ ⟶ D₀) (g : M₀ ⟶ M₁)
    (hg : g ≫ eqToHom hM₁ = eqToHom hM₀ ≫ (SSet.uliftFunctor.{w, v}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory M₀}
    {C : 𝒲 ⥤ HomotopyCategory M₁}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g)
    (x : 𝒰) :
    (castDownLegIso hM₀ hM₁ f g hg old).hom.app x =
      (castULiftDownFunctor hM₁).map (old.hom.app x) ≫
        eqToHom (Functor.congr_obj
          (mapHomotopyCategory_comp_castULiftDownFunctor hM₀ hM₁ f g hg) (A.obj x)) := by
  simp only [castDownLegIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    eqToIso.hom, eqToHom_app, Category.comp_id, Category.id_comp]

/-- Specialization of `castDownLegIso` to `JoinedLeg.joinedValueDownFunctor`. -/
private def joinedValueDownLegIso
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {v₀ v₁ : ambientOppositeQuasicategories.{u + 1}}
    {C₀ C₁ : SmallQuasicategory.{u + 1}}
    (hv₀ : v₀ = op C₀) (hv₁ : v₁ = op C₁)
    (f : C₀.1 ⟶ C₁.1)
    (g : ambientPresheaf.{u + 1}.value v₀ ⟶ ambientPresheaf.{u + 1}.value v₁)
    (hg : g ≫ eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₁) =
      eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₀) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory (ambientPresheaf.{u + 1}.value v₀)}
    {C : 𝒲 ⥤ HomotopyCategory (ambientPresheaf.{u + 1}.value v₁)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g) :
    I ⋙ (C ⋙ joinedValueDownFunctor hv₁) ≅
      (A ⋙ joinedValueDownFunctor hv₀) ⋙ mapHomotopyCategory f :=
  castDownLegIso
    (congrArg ambientPresheaf.{u + 1}.value hv₀)
    (congrArg ambientPresheaf.{u + 1}.value hv₁) f g hg old

private theorem joinedValueDownLegIso_hom_app
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {v₀ v₁ : ambientOppositeQuasicategories.{u + 1}}
    {C₀ C₁ : SmallQuasicategory.{u + 1}}
    (hv₀ : v₀ = op C₀) (hv₁ : v₁ = op C₁)
    (f : C₀.1 ⟶ C₁.1)
    (g : ambientPresheaf.{u + 1}.value v₀ ⟶ ambientPresheaf.{u + 1}.value v₁)
    (hg : g ≫ eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₁) =
      eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₀) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map f)
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory (ambientPresheaf.{u + 1}.value v₀)}
    {C : 𝒲 ⥤ HomotopyCategory (ambientPresheaf.{u + 1}.value v₁)}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory g)
    (x : 𝒰) :
    (joinedValueDownLegIso hv₀ hv₁ f g hg old).hom.app x =
      (joinedValueDownFunctor hv₁).map (old.hom.app x) ≫
        eqToHom (Functor.congr_obj
          (mapHomotopyCategory_comp_joinedValueDownFunctor hv₀ hv₁ f g hg) (A.obj x)) :=
  castDownLegIso_hom_app
    (congrArg ambientPresheaf.{u + 1}.value hv₀)
    (congrArg ambientPresheaf.{u + 1}.value hv₁) f g hg old x

/-! ### 3. Two-edge pasting components for `CornerFaces` and `JoinedTopLegEq.faceCoordinates` -/

section
variable {𝒰 𝒱 𝒲 𝒵 : Type*} [Category* 𝒰] [Category* 𝒱] [Category* 𝒲] [Category* 𝒵]

private theorem comp_down_two
    {ℳ_X ℳ_M ℳ_N 𝒳 ℳ 𝒩 : Type*}
    [Category* ℳ_X] [Category* ℳ_M] [Category* ℳ_N]
    [Category* 𝒳] [Category* ℳ] [Category* 𝒩]
    {G_i : ℳ_X ⥤ ℳ_M} {G_k : ℳ_M ⥤ ℳ_N}
    {F_i : 𝒳 ⥤ ℳ} {F_k : ℳ ⥤ 𝒩}
    {dX : ℳ_X ⥤ 𝒳} {dM : ℳ_M ⥤ ℳ} {dN : ℳ_N ⥤ 𝒩}
    (hNat_i : G_i ⋙ dM = dX ⋙ F_i)
    (hNat_k : G_k ⋙ dN = dM ⋙ F_k) :
    G_i ⋙ G_k ⋙ dN = dX ⋙ F_i ⋙ F_k := by
  rw [hNat_k, ← Functor.assoc, hNat_i, Functor.assoc]

private theorem paste_down_lower
    {ℳ_X ℳ_M ℳ_N 𝒳 ℳ 𝒩 : Type*}
    [Category* ℳ_X] [Category* ℳ_M] [Category* ℳ_N]
    [Category* 𝒳] [Category* ℳ] [Category* 𝒩]
    {I : 𝒰 ⥤ 𝒲} {L : 𝒲 ⥤ 𝒵}
    {A : 𝒰 ⥤ ℳ_X} {C : 𝒲 ⥤ ℳ_M} {D : 𝒵 ⥤ ℳ_N}
    {G_i : ℳ_X ⥤ ℳ_M} {G_k : ℳ_M ⥤ ℳ_N}
    {F_i : 𝒳 ⥤ ℳ} {F_k : ℳ ⥤ 𝒩}
    {dX : ℳ_X ⥤ 𝒳} {dM : ℳ_M ⥤ ℳ} {dN : ℳ_N ⥤ 𝒩}
    (hNat_i : G_i ⋙ dM = dX ⋙ F_i)
    (hNat_k : G_k ⋙ dN = dM ⋙ F_k)
    (ci : I ⋙ C ≅ A ⋙ G_i) (ck : L ⋙ D ≅ C ⋙ G_k)
    (ci' : I ⋙ (C ⋙ dM) ≅ (A ⋙ dX) ⋙ F_i)
    (ck' : L ⋙ (D ⋙ dN) ≅ (C ⋙ dM) ⋙ F_k)
    (y : 𝒰)
    (hci' : ci'.hom.app y =
      dM.map (ci.hom.app y) ≫ eqToHom (Functor.congr_obj hNat_i (A.obj y)))
    (hck' : ck'.hom.app (I.obj y) =
      dN.map (ck.hom.app (I.obj y)) ≫ eqToHom (Functor.congr_obj hNat_k (C.obj (I.obj y)))) :
    ck'.hom.app (I.obj y) ≫ F_k.map (ci'.hom.app y) =
      dN.map (ck.hom.app (I.obj y) ≫ G_k.map (ci.hom.app y)) ≫
        eqToHom (Functor.congr_obj (comp_down_two hNat_i hNat_k) (A.obj y)) := by
  rw [hck', hci', Functor.map_comp, eqToHom_map]
  have hMid :
      eqToHom (Functor.congr_obj hNat_k (C.obj (I.obj y))) ≫ F_k.map (dM.map (ci.hom.app y)) =
        dN.map (G_k.map (ci.hom.app y)) ≫
          eqToHom (Functor.congr_obj hNat_k (G_i.obj (A.obj y))) :=
    (functor_eq_map_eqToHom hNat_k (ci.hom.app y)).symm
  rw [Category.assoc, ← Category.assoc (eqToHom (Functor.congr_obj hNat_k _)), hMid,
    Category.assoc, eqToHom_trans, ← Category.assoc, ← Functor.map_comp]

private theorem paste_down_upper
    {ℳ_X ℳ_Y ℳ_N 𝒳 𝒴 𝒩 : Type*}
    [Category* ℳ_X] [Category* ℳ_Y] [Category* ℳ_N]
    [Category* 𝒳] [Category* 𝒴] [Category* 𝒩]
    {I : 𝒰 ⥤ 𝒲} {G : 𝒰 ⥤ 𝒱} {J : 𝒱 ⥤ 𝒵} {L : 𝒲 ⥤ 𝒵}
    (w_cell : I ⋙ L ⟶ G ⋙ J)
    {A : 𝒰 ⥤ ℳ_X} {B : 𝒱 ⥤ ℳ_Y} {D : 𝒵 ⥤ ℳ_N}
    {G_g : ℳ_X ⥤ ℳ_Y} {G_r : ℳ_Y ⥤ ℳ_N}
    {F_g : 𝒳 ⥤ 𝒴} {F_r : 𝒴 ⥤ 𝒩}
    {dX : ℳ_X ⥤ 𝒳} {dY : ℳ_Y ⥤ 𝒴} {dN : ℳ_N ⥤ 𝒩}
    (hNat_g : G_g ⋙ dY = dX ⋙ F_g)
    (hNat_r : G_r ⋙ dN = dY ⋙ F_r)
    (cg : G ⋙ B ≅ A ⋙ G_g) (cr : J ⋙ D ≅ B ⋙ G_r)
    (cg' : G ⋙ (B ⋙ dY) ≅ (A ⋙ dX) ⋙ F_g)
    (cr' : J ⋙ (D ⋙ dN) ≅ (B ⋙ dY) ⋙ F_r)
    (y : 𝒰)
    (hcg' : cg'.hom.app y =
      dY.map (cg.hom.app y) ≫ eqToHom (Functor.congr_obj hNat_g (A.obj y)))
    (hcr' : cr'.hom.app (G.obj y) =
      dN.map (cr.hom.app (G.obj y)) ≫ eqToHom (Functor.congr_obj hNat_r (B.obj (G.obj y)))) :
    (((D ⋙ dN).map (w_cell.app y) ≫ cr'.hom.app (G.obj y)) ≫ F_r.map (cg'.hom.app y)) =
      dN.map ((D.map (w_cell.app y) ≫ cr.hom.app (G.obj y)) ≫ G_r.map (cg.hom.app y)) ≫
        eqToHom (Functor.congr_obj (comp_down_two hNat_g hNat_r) (A.obj y)) := by
  have hTail := paste_down_lower hNat_g hNat_r cg cr cg' cr' y hcg' hcr'
  rw [Category.assoc, hTail]
  change dN.map (D.map (w_cell.app y)) ≫
      (dN.map (cr.hom.app (G.obj y) ≫ G_r.map (cg.hom.app y)) ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp, Category.assoc]

/-- Lower `CornerFaces` path `ck.hom.app (I.obj y) ≫ k.map (ci.hom.app y)` for descended
comparisons `ci = downLegIsoOfEq f_i hg_i ci_lift` and `ck = downLegIsoOfEq f_k hg_k ck_lift`:
the intermediate `eqToHom` cancels against naturality of `homotopyCategoryULiftDown`, collapsing
the composite into `(homotopyCategoryULiftDown N₀).map (...) ≫ eqToHom _`. -/
private theorem downLegIsoOfEq_lower_side
    {X₀ M₀ N₀ : SSet.{v}}
    (f_i : X₀ ⟶ M₀) (f_k : M₀ ⟶ N₀)
    {g_i : (SSet.uliftFunctor.{w, v}).obj X₀ ⟶ (SSet.uliftFunctor.{w, v}).obj M₀}
    {g_k : (SSet.uliftFunctor.{w, v}).obj M₀ ⟶ (SSet.uliftFunctor.{w, v}).obj N₀}
    (hg_i : g_i = (SSet.uliftFunctor.{w, v}).map f_i)
    (hg_k : g_k = (SSet.uliftFunctor.{w, v}).map f_k)
    {I : 𝒰 ⥤ 𝒲} {L : 𝒲 ⥤ 𝒵}
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj X₀)}
    {C : 𝒲 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj M₀)}
    {D : 𝒵 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj N₀)}
    (ci : I ⋙ C ≅ A ⋙ mapHomotopyCategory g_i)
    (ck : L ⋙ D ≅ C ⋙ mapHomotopyCategory g_k)
    (y : 𝒰) :
    let ci' := downLegIsoOfEq f_i hg_i ci
    let ck' := downLegIsoOfEq f_k hg_k ck
    let hNat_i := mapHomotopyCategory_comp_down_of_eq f_i hg_i
    let hNat_k := mapHomotopyCategory_comp_down_of_eq f_k hg_k
    let hEnd :
        (homotopyCategoryULiftDown.{w} N₀).obj
          ((mapHomotopyCategory g_k).obj ((mapHomotopyCategory g_i).obj (A.obj y))) =
        (mapHomotopyCategory f_k).obj
          ((mapHomotopyCategory f_i).obj ((homotopyCategoryULiftDown.{w} X₀).obj (A.obj y))) :=
      (Functor.congr_obj hNat_k ((mapHomotopyCategory g_i).obj (A.obj y))).trans
        (congrArg (mapHomotopyCategory f_k).obj (Functor.congr_obj hNat_i (A.obj y)))
    ck'.hom.app (I.obj y) ≫ (mapHomotopyCategory f_k).map (ci'.hom.app y) =
      (homotopyCategoryULiftDown.{w} N₀).map
        (ck.hom.app (I.obj y) ≫ (mapHomotopyCategory g_k).map (ci.hom.app y)) ≫
      eqToHom hEnd := by
  intro ci' ck' hNat_i hNat_k hEnd
  rw [downLegIsoOfEq_hom_app, downLegIsoOfEq_hom_app, Functor.map_comp, eqToHom_map]
  have hMid :
      eqToHom (Functor.congr_obj hNat_k (C.obj (I.obj y))) ≫
        (mapHomotopyCategory f_k).map ((homotopyCategoryULiftDown.{w} M₀).map (ci.hom.app y)) =
      (homotopyCategoryULiftDown.{w} N₀).map ((mapHomotopyCategory g_k).map (ci.hom.app y)) ≫
        eqToHom (Functor.congr_obj hNat_k ((mapHomotopyCategory g_i).obj (A.obj y))) :=
    (functor_eq_map_eqToHom hNat_k (ci.hom.app y)).symm
  rw [Category.assoc, ← Category.assoc (eqToHom (Functor.congr_obj hNat_k _)), hMid,
    Category.assoc, eqToHom_trans, ← Category.assoc, ← Functor.map_comp]

/-- Upper `CornerFaces` path `((D ⋙ downN).map (w.app y) ≫ cr.hom.app (G.obj y)) ≫
r.map (cg.hom.app y)` for descended comparisons `cg = downLegIsoOfEq f_g hg_g cg_lift` and
`cr = downLegIsoOfEq f_r hg_r cr_lift`. -/
private theorem downLegIsoOfEq_upper_side
    {X₀ Y₀ N₀ : SSet.{v}}
    (f_g : X₀ ⟶ Y₀) (f_r : Y₀ ⟶ N₀)
    {g_g : (SSet.uliftFunctor.{w, v}).obj X₀ ⟶ (SSet.uliftFunctor.{w, v}).obj Y₀}
    {g_r : (SSet.uliftFunctor.{w, v}).obj Y₀ ⟶ (SSet.uliftFunctor.{w, v}).obj N₀}
    (hg_g : g_g = (SSet.uliftFunctor.{w, v}).map f_g)
    (hg_r : g_r = (SSet.uliftFunctor.{w, v}).map f_r)
    {I : 𝒰 ⥤ 𝒲} {G : 𝒰 ⥤ 𝒱} {J : 𝒱 ⥤ 𝒵} {L : 𝒲 ⥤ 𝒵}
    (w_cell : I ⋙ L ⟶ G ⋙ J)
    {A : 𝒰 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj X₀)}
    {B : 𝒱 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj Y₀)}
    {D : 𝒵 ⥤ HomotopyCategory ((SSet.uliftFunctor.{w, v}).obj N₀)}
    (cg : G ⋙ B ≅ A ⋙ mapHomotopyCategory g_g)
    (cr : J ⋙ D ≅ B ⋙ mapHomotopyCategory g_r)
    (y : 𝒰) :
    let cg' := downLegIsoOfEq f_g hg_g cg
    let cr' := downLegIsoOfEq f_r hg_r cr
    let hNat_g := mapHomotopyCategory_comp_down_of_eq f_g hg_g
    let hNat_r := mapHomotopyCategory_comp_down_of_eq f_r hg_r
    let hEnd :
        (homotopyCategoryULiftDown.{w} N₀).obj
          ((mapHomotopyCategory g_r).obj ((mapHomotopyCategory g_g).obj (A.obj y))) =
        (mapHomotopyCategory f_r).obj
          ((mapHomotopyCategory f_g).obj ((homotopyCategoryULiftDown.{w} X₀).obj (A.obj y))) :=
      (Functor.congr_obj hNat_r ((mapHomotopyCategory g_g).obj (A.obj y))).trans
        (congrArg (mapHomotopyCategory f_r).obj (Functor.congr_obj hNat_g (A.obj y)))
    (((D ⋙ homotopyCategoryULiftDown.{w} N₀).map (w_cell.app y) ≫ cr'.hom.app (G.obj y)) ≫
        (mapHomotopyCategory f_r).map (cg'.hom.app y)) =
      (homotopyCategoryULiftDown.{w} N₀).map
        ((D.map (w_cell.app y) ≫ cr.hom.app (G.obj y)) ≫
          (mapHomotopyCategory g_r).map (cg.hom.app y)) ≫
      eqToHom hEnd := by
  intro cg' cr' hNat_g hNat_r hEnd
  have hTail := downLegIsoOfEq_lower_side f_g f_r hg_g hg_r cg cr y
  dsimp only at hTail
  rw [Category.assoc, hTail]
  change (homotopyCategoryULiftDown.{w} N₀).map (D.map (w_cell.app y)) ≫
      ((homotopyCategoryULiftDown.{w} N₀).map
        (cr.hom.app (G.obj y) ≫ (mapHomotopyCategory g_r).map (cg.hom.app y)) ≫
        eqToHom hEnd) = _
  rw [← Category.assoc, ← Functor.map_comp, Category.assoc]

end

set_option backward.isDefEq.respectTransparency false in
/-- Convert a lifted morphism identity in `HomotopyCategory (ambientPresheaf.value (op C₂))`
into the exact `side` premise of `JoinedLeg.JoinedTopLegEq.faceCoordinates` using
`JoinedLeg.joinedValueDownFunctor hv`. -/
private theorem downMap_eq_joinedValueDownFunctor_map
    {v : ambientOppositeQuasicategories.{u + 1}} {C₂ : SmallQuasicategory.{u + 1}}
    (hv : v = op C₂)
    {Z₀ Z₁ : HomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).obj C₂.1)}
    (α : Z₀ ⟶ Z₁)
    {A₀ B₀ : HomotopyCategory C₂.1}
    (hA₀ : A₀ = (homotopyCategoryULiftDown.{u + 2} C₂.1).obj Z₀)
    (hEnd : (homotopyCategoryULiftDown.{u + 2} C₂.1).obj Z₁ = B₀)
    {s b : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    (μ : HomotopyCategory.mk s ⟶ HomotopyCategory.mk b)
    (h₀ : Z₀ = (mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).obj
      (HomotopyCategory.mk s))
    (h₁ : (mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).obj
      (HomotopyCategory.mk b) = Z₁)
    (hα : α = eqToHom h₀ ≫
      (mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).map μ ≫
      eqToHom h₁)
    (hsA : A₀ = (joinedValueDownFunctor hv).obj (HomotopyCategory.mk s))
    (hb : (joinedValueDownFunctor hv).obj (HomotopyCategory.mk b) = B₀) :
    eqToHom hA₀ ≫ (homotopyCategoryULiftDown.{u + 2} C₂.1).map α ≫ eqToHom hEnd =
      eqToHom hsA ≫ (joinedValueDownFunctor hv).map μ ≫ eqToHom hb := by
  rw [hα, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change eqToHom hA₀ ≫
      (eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).obj h₀) ≫
        (joinedValueDownFunctor hv).map μ ≫
        eqToHom (congrArg (homotopyCategoryULiftDown.{u + 2} C₂.1).obj h₁)) ≫
      eqToHom hEnd = _
  simp only [Category.assoc, eqToHom_trans]
  rw [← Category.assoc (eqToHom hA₀), eqToHom_trans]

-- Reduce the two universe transports on the joined face in the same comparison.
set_option maxHeartbeats 400000 in
/-- Direct wrapper combining a descended `(homotopyCategoryULiftDown).map α ≫ eqToHom hEnd`
expression with `JoinedLeg.JoinedTopLegEq.faceCoordinates` to produce
`CellDiagonal.FaceCoordinates (joinedValueDownFunctor hv) δ hsA ht' side ((legIso c).inv.app _)`. -/
private theorem faceCoordinates_of_downMap
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    {v z' : ambientOppositeQuasicategories.{u + 1}}
    (hv : v = op (catInfinity.vertexEquiv z.1))
    (hz : z' = op (catInfinity.vertexEquiv x.1))
    (p : (ambientPresheaf.{u + 1}.value z') _⦋0⦌)
    {s r₀ x_s y_s a_r b_r : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    (δ : Edge s r₀) (short : Edge x_s y_s) (right : Edge a_r b_r)
    (path : (Δ[1] : SSet.{u + 2}) ⟶ ambientPresheaf.{u + 1}.value v)
    (hDiag : DiagonalEquation short right (homMk δ) path)
    (hAllTop : ∀ {b : (ambientPresheaf.{u + 1}.value v) _⦋0⦌} (topEdge : Edge r₀ b),
      SSet.yonedaEquiv.symm topEdge.edge = path →
      JoinedTopLegEq c hv hz p topEdge)
    {Z₀ Z₁ : HomotopyCategory
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.vertexEquiv z.1).1)}
    (α : Z₀ ⟶ Z₁)
    (hEnd : (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).obj Z₁ =
      (mapHomotopyCategory (edgeInverseImage r) ⋙
        mapHomotopyCategory (edgeInverseImage e)).obj
          (HomotopyCategory.mk
            (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p))))
    {side : (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).obj Z₀ ⟶
      (mapHomotopyCategory (edgeInverseImage r) ⋙
        mapHomotopyCategory (edgeInverseImage e)).obj
          (HomotopyCategory.mk
            (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)))}
    (hSide : side = (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).map α ≫
      eqToHom hEnd)
    (h₀ : Z₀ = (mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).obj
      (HomotopyCategory.mk s))
    (h₁ : (mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).obj
      (HomotopyCategory.mk b_r) = Z₁)
    (hα : ∀ (hx' : x_s = s) (ha' : a_r = y_s),
      α = eqToHom h₀ ≫
        (mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv))).map
          (homMk (short.ofEq hx' rfl) ≫ homMk (right.ofEq ha' rfl)) ≫
        eqToHom h₁) :
    let F := joinedValueDownFunctor hv
    let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p)
    let hsA : (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).obj Z₀ =
        F.obj (HomotopyCategory.mk s) :=
      congrArg (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).obj h₀
    ∃ ht' : F.obj (HomotopyCategory.mk r₀) =
        (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀),
      FaceCoordinates F δ hsA ht' side ((legIso c).inv.app (HomotopyCategory.mk x₀)) := by
  intro F x₀ hsA
  obtain ⟨hx', ha', ht', hb', hMake⟩ :=
    JoinedTopLegEq.faceCoordinates c hv hz p δ short right path hDiag hAllTop hsA side
  refine ⟨ht', hMake ?_⟩
  have hDown := downMap_eq_joinedValueDownFunctor_map hv α (rfl : _ = _) hEnd
    (homMk (short.ofEq hx' rfl) ≫ homMk (right.ofEq ha' rfl)) h₀ h₁ (hα hx' ha') hsA hb'
  rw [eqToHom_refl, Category.id_comp] at hDown
  exact hSide.trans hDown

/-! ### 4. Specialization to `ClassifierRight.rightFunctor` and `ShiftLegs` -/

/-- `homotopyCategoryULiftDown.{u + 2} C.1` typed directly on the definitionally equal fiber
`rightDiagram.{u + 1}.value (op C)`, avoiding repeated reduction of `rightDiagram.value`. -/
private def rightValueDownFunctor (C : SmallQuasicategory.{u + 1}) :
    HomotopyCategory (rightDiagram.{u + 1}.value (op C)) ⥤ HomotopyCategory C.1 :=
  homotopyCategoryULiftDown.{u + 2} C.1

private theorem rightValueDownFunctor_eq (C : SmallQuasicategory.{u + 1}) :
    rightValueDownFunctor C = homotopyCategoryULiftDown.{u + 2} C.1 :=
  rfl

private theorem isEquivalence_comp_rightValueDownFunctor
    {𝒜 : Type*} [Category* 𝒜] {C : SmallQuasicategory.{u + 1}}
    (F : 𝒜 ⥤ HomotopyCategory (rightDiagram.{u + 1}.value (op C)))
    (hF : F.IsEquivalence) :
    (F ⋙ rightValueDownFunctor C).IsEquivalence :=
  isEquivalence_comp_homotopyCategoryULiftDown F hF

section
attribute [local irreducible] edgeInverseImage legIso catInfinity.vertexEquiv reverseShift

/-- For any `ShiftLegs.ShiftLeg E l` (`l : Edge v w` in `LTop.{u}`), `rightFunctor E hx hy`
descends through `homotopyCategoryULiftDown` (`rightValueDownFunctor`) to
`mapHomotopyCategory (edgeInverseImage l)` by an exact functor equality. -/
private theorem ShiftLeg.rightFunctor_comp_down
    {E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} {l : Edge v w}
    (hLeg : ShiftLeg E l)
    (hx : op (ambientOppositeEdgeSource E) = op (catInfinity.vertexEquiv w.1))
    (hy : op (ambientOppositeEdgeTarget E) = op (catInfinity.vertexEquiv v.1)) :
    mapHomotopyCategory (rightFunctor E hx hy) ⋙
        rightValueDownFunctor (catInfinity.vertexEquiv w.1) =
      rightValueDownFunctor (catInfinity.vertexEquiv v.1) ⋙
        mapHomotopyCategory (edgeInverseImage l) :=
  mapHomotopyCategory_comp_down_of_eq (edgeInverseImage l) (hLeg.2.2.2.2.1 hx hy)

/-- Naturality of `rightFunctor E hx' hy'` against `JoinedLeg.joinedValueDownFunctor` for any
`ShiftLegs.ShiftLeg E l` and arbitrary ambient vertex labels `v₁`, `v₀`. -/
private theorem ShiftLeg.rightFunctor_comp_joinedValueDownFunctor
    {E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} {l : Edge v w}
    (hLeg : ShiftLeg E l)
    {v₁ v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hx' : op (ambientOppositeEdgeSource E) = v₁)
    (hy' : op (ambientOppositeEdgeTarget E) = v₀)
    (hv₁ : v₁ = op (catInfinity.vertexEquiv w.1))
    (hv₀ : v₀ = op (catInfinity.vertexEquiv v.1)) :
    mapHomotopyCategory (rightFunctor E hx' hy') ⋙ joinedValueDownFunctor hv₁ =
      joinedValueDownFunctor hv₀ ⋙ mapHomotopyCategory (edgeInverseImage l) := by
  subst hv₁ hv₀
  refine mapHomotopyCategory_comp_joinedValueDownFunctor rfl rfl (edgeInverseImage l)
    (rightFunctor E hx' hy') ?_
  simp only [eqToHom_refl, Category.comp_id]
  exact hLeg.2.2.2.2.1 hx' hy'

/-- Canonical descent of a single lifted comparison along `ClassifierRight.rightFunctor E hx hy`
for any `ShiftLegs.ShiftLeg E l`. -/
private def ShiftLeg.downIso
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} {l : Edge v w}
    (hLeg : ShiftLeg E l)
    (hx : op (ambientOppositeEdgeSource E) = op (catInfinity.vertexEquiv w.1))
    (hy : op (ambientOppositeEdgeTarget E) = op (catInfinity.vertexEquiv v.1))
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory (rightDiagram.value (op (catInfinity.vertexEquiv v.1)))}
    {C : 𝒲 ⥤ HomotopyCategory (rightDiagram.value (op (catInfinity.vertexEquiv w.1)))}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory (rightFunctor E hx hy)) :
    I ⋙ (C ⋙ rightValueDownFunctor (catInfinity.vertexEquiv w.1)) ≅
      (A ⋙ rightValueDownFunctor (catInfinity.vertexEquiv v.1)) ⋙
        mapHomotopyCategory (edgeInverseImage l) :=
  downLegIsoOfEq (edgeInverseImage l) (hLeg.2.2.2.2.1 hx hy) old

private theorem ShiftLeg.downIso_hom_app
    {𝒰 𝒲 : Type*} [Category* 𝒰] [Category* 𝒲]
    {E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} {l : Edge v w}
    (hLeg : ShiftLeg E l)
    (hx : op (ambientOppositeEdgeSource E) = op (catInfinity.vertexEquiv w.1))
    (hy : op (ambientOppositeEdgeTarget E) = op (catInfinity.vertexEquiv v.1))
    {I : 𝒰 ⥤ 𝒲}
    {A : 𝒰 ⥤ HomotopyCategory (rightDiagram.value (op (catInfinity.vertexEquiv v.1)))}
    {C : 𝒲 ⥤ HomotopyCategory (rightDiagram.value (op (catInfinity.vertexEquiv w.1)))}
    (old : I ⋙ C ≅ A ⋙ mapHomotopyCategory (rightFunctor E hx hy))
    (x : 𝒰) :
    (hLeg.downIso hx hy old).hom.app x =
      (rightValueDownFunctor (catInfinity.vertexEquiv w.1)).map (old.hom.app x) ≫
        eqToHom (Functor.congr_obj (hLeg.rightFunctor_comp_down hx hy) (A.obj x)) :=
  downLegIsoOfEq_hom_app (edgeInverseImage l) (hLeg.2.2.2.2.1 hx hy) old x

attribute [local irreducible] rightValueDownFunctor ShiftLeg.downIso

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
  (e : (Δ[1] : SSet.{u + 2}) ⟶ Base.{u + 2})

/-- The small quasicategories at the four corners `(a, b)` of
`s := reverseShift (shiftOpSquare X e)`. -/
private abbrev shiftCornerQuasicategory (a b : Fin 2) : SmallQuasicategory.{u + 1} :=
  catInfinity.vertexEquiv (lTopSqVertex (reverseShift (shiftOpSquare X e)) a b).1

/-- The underlying small simplicial sets at the four corners `(a, b)` of
`s := reverseShift (shiftOpSquare X e)`. -/
private abbrev shiftCornerModel (a b : Fin 2) : SSet.{u + 1} :=
  (shiftCornerQuasicategory X e a b).1

/-- Simultaneous descent of all four `ShiftLegs.shiftLegs` classifier `rightFunctor` actions at
the shared `op` corner labels `(v₀₀, v₁₀, v₀₁, v₁₁)` through `rightValueDownFunctor`
(definitionally `homotopyCategoryULiftDown`) to the exact four `CornerFaces` inverse-image
functors `(i, g, r, k)`. -/
private theorem shiftLegs_down :
    let s := reverseShift (shiftOpSquare X e)
    let χ := inverseImages X
    let v₀₀ := shiftCornerLabel X e 0 0
    let v₁₀ := shiftCornerLabel X e 1 0
    let v₀₁ := shiftCornerLabel X e 0 1
    let v₁₁ := shiftCornerLabel X e 1 1
    ∃ (hx_ci : op (ambientOppositeEdgeSource (column e 1 ≫ χ)) = v₀₁)
      (hy_ci : op (ambientOppositeEdgeTarget (column e 1 ≫ χ)) = v₀₀)
      (hx_cg : op (ambientOppositeEdgeSource (row e 1 ≫ χ)) = v₁₀)
      (hy_cg : op (ambientOppositeEdgeTarget (row e 1 ≫ χ)) = v₀₀)
      (hx_cr : op (ambientOppositeEdgeSource (column e 0 ≫ χ)) = v₁₁)
      (hy_cr : op (ambientOppositeEdgeTarget (column e 0 ≫ χ)) = v₁₀)
      (hx_ck : op (ambientOppositeEdgeSource (row e 0 ≫ χ)) = v₁₁)
      (hy_ck : op (ambientOppositeEdgeTarget (row e 0 ≫ χ)) = v₀₁),
      mapHomotopyCategory (rightFunctor (column e 1 ≫ χ) hx_ci hy_ci) ⋙
          rightValueDownFunctor (shiftCornerQuasicategory X e 0 1) =
        rightValueDownFunctor (shiftCornerQuasicategory X e 0 0) ⋙
          mapHomotopyCategory (edgeInverseImage (lTopSqVert s 0)) ∧
      mapHomotopyCategory (rightFunctor (row e 1 ≫ χ) hx_cg hy_cg) ⋙
          rightValueDownFunctor (shiftCornerQuasicategory X e 1 0) =
        rightValueDownFunctor (shiftCornerQuasicategory X e 0 0) ⋙
          mapHomotopyCategory (edgeInverseImage (lTopSqHoriz s 0)) ∧
      mapHomotopyCategory (rightFunctor (column e 0 ≫ χ) hx_cr hy_cr) ⋙
          rightValueDownFunctor (shiftCornerQuasicategory X e 1 1) =
        rightValueDownFunctor (shiftCornerQuasicategory X e 1 0) ⋙
          mapHomotopyCategory (edgeInverseImage (lTopSqVert s 1)) ∧
      mapHomotopyCategory (rightFunctor (row e 0 ≫ χ) hx_ck hy_ck) ⋙
          rightValueDownFunctor (shiftCornerQuasicategory X e 1 1) =
        rightValueDownFunctor (shiftCornerQuasicategory X e 0 1) ⋙
          mapHomotopyCategory (edgeInverseImage (lTopSqHoriz s 1)) := by
  intro s χ v₀₀ v₁₀ v₀₁ v₁₁
  obtain ⟨hR₀, hR₁, hC₀, hC₁,
    hx_ci, hy_ci, hx_cg, hy_cg, hx_cr, hy_cr, hx_ck, hy_ck, _⟩ := shiftLegs X e
  exact ⟨hx_ci, hy_ci, hx_cg, hy_cg, hx_cr, hy_cr, hx_ck, hy_ck,
    hC₁.rightFunctor_comp_down hx_ci hy_ci,
    hR₁.rightFunctor_comp_down hx_cg hy_cg,
    hC₀.rightFunctor_comp_down hx_cr hy_cr,
    hR₀.rightFunctor_comp_down hx_ck hy_ck⟩

/-- Package of four lifted corner equivalences `(A, B, C, D)` into
`rightDiagram.value (shiftCornerLabel X e a b)` together with four lifted `rightFunctor`
comparisons at the shared `ShiftLegs` corner labels `(v₀₀, v₁₀, v₀₁, v₁₁)`. -/
private structure LiftedShiftCornerComparisons
    {U V W Z : SSet.{u + 2}}
    (I : HomotopyCategory U ⥤ HomotopyCategory W)
    (G : HomotopyCategory U ⥤ HomotopyCategory V)
    (J : HomotopyCategory V ⥤ HomotopyCategory Z)
    (L : HomotopyCategory W ⥤ HomotopyCategory Z) where
  A : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 0))
  B : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 0))
  C : HomotopyCategory W ⥤ HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 1))
  D : HomotopyCategory Z ⥤ HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 1))
  hA : A.IsEquivalence
  hB : B.IsEquivalence
  hC : C.IsEquivalence
  hD : D.IsEquivalence
  hx_ci : op (ambientOppositeEdgeSource (column e 1 ≫ inverseImages X)) = shiftCornerLabel X e 0 1
  hy_ci : op (ambientOppositeEdgeTarget (column e 1 ≫ inverseImages X)) = shiftCornerLabel X e 0 0
  hx_cg : op (ambientOppositeEdgeSource (row e 1 ≫ inverseImages X)) = shiftCornerLabel X e 1 0
  hy_cg : op (ambientOppositeEdgeTarget (row e 1 ≫ inverseImages X)) = shiftCornerLabel X e 0 0
  hx_cr : op (ambientOppositeEdgeSource (column e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 1
  hy_cr : op (ambientOppositeEdgeTarget (column e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 0
  hx_ck : op (ambientOppositeEdgeSource (row e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 1
  hy_ck : op (ambientOppositeEdgeTarget (row e 0 ≫ inverseImages X)) = shiftCornerLabel X e 0 1
  ci : I ⋙ C ≅ A ⋙ mapHomotopyCategory (rightFunctor (column e 1 ≫ inverseImages X) hx_ci hy_ci)
  cg : G ⋙ B ≅ A ⋙ mapHomotopyCategory (rightFunctor (row e 1 ≫ inverseImages X) hx_cg hy_cg)
  cr : J ⋙ D ≅ B ⋙ mapHomotopyCategory (rightFunctor (column e 0 ≫ inverseImages X) hx_cr hy_cr)
  ck : L ⋙ D ≅ C ⋙ mapHomotopyCategory (rightFunctor (row e 0 ≫ inverseImages X) hx_ck hy_ck)

section
variable {X e}
variable {U V W Z : SSet.{u + 2}}
  {I : HomotopyCategory U ⥤ HomotopyCategory W}
  {G : HomotopyCategory U ⥤ HomotopyCategory V}
  {J : HomotopyCategory V ⥤ HomotopyCategory Z}
  {L : HomotopyCategory W ⥤ HomotopyCategory Z}
  (d : LiftedShiftCornerComparisons X e I G J L)

private def LiftedShiftCornerComparisons.downA :
    HomotopyCategory U ⥤ HomotopyCategory (shiftCornerModel X e 0 0) :=
  d.A ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 0 0)

private def LiftedShiftCornerComparisons.downB :
    HomotopyCategory V ⥤ HomotopyCategory (shiftCornerModel X e 1 0) :=
  d.B ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 1 0)

private def LiftedShiftCornerComparisons.downC :
    HomotopyCategory W ⥤ HomotopyCategory (shiftCornerModel X e 0 1) :=
  d.C ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 0 1)

private def LiftedShiftCornerComparisons.downD :
    HomotopyCategory Z ⥤ HomotopyCategory (shiftCornerModel X e 1 1) :=
  d.D ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)

private theorem LiftedShiftCornerComparisons.isEquivalence_downA : d.downA.IsEquivalence :=
  isEquivalence_comp_rightValueDownFunctor d.A d.hA

private theorem LiftedShiftCornerComparisons.isEquivalence_downB : d.downB.IsEquivalence :=
  isEquivalence_comp_rightValueDownFunctor d.B d.hB

private theorem LiftedShiftCornerComparisons.isEquivalence_downC : d.downC.IsEquivalence :=
  isEquivalence_comp_rightValueDownFunctor d.C d.hC

private theorem LiftedShiftCornerComparisons.isEquivalence_downD : d.downD.IsEquivalence :=
  isEquivalence_comp_rightValueDownFunctor d.D d.hD

private def LiftedShiftCornerComparisons.downCI :
    I ⋙ d.downC ≅
      d.downA ⋙
        mapHomotopyCategory
          (edgeInverseImage (lTopSqVert (reverseShift (shiftOpSquare X e)) 0)) :=
  (shiftColumnOneLeg X e).downIso d.hx_ci d.hy_ci d.ci

private def LiftedShiftCornerComparisons.downCG :
    G ⋙ d.downB ≅
      d.downA ⋙
        mapHomotopyCategory
          (edgeInverseImage (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 0)) :=
  (shiftRowOneLeg X e).downIso d.hx_cg d.hy_cg d.cg

private def LiftedShiftCornerComparisons.downCR :
    J ⋙ d.downD ≅
      d.downB ⋙
        mapHomotopyCategory
          (edgeInverseImage (lTopSqVert (reverseShift (shiftOpSquare X e)) 1)) :=
  (shiftColumnZeroLeg X e).downIso d.hx_cr d.hy_cr d.cr

private def LiftedShiftCornerComparisons.downCK :
    L ⋙ d.downD ≅
      d.downC ⋙
        mapHomotopyCategory
          (edgeInverseImage (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 1)) :=
  (shiftRowZeroLeg X e).downIso d.hx_ck d.hy_ck d.ck

private theorem LiftedShiftCornerComparisons.downCI_hom_app (y : HomotopyCategory U) :
    d.downCI.hom.app y =
      (rightValueDownFunctor (shiftCornerQuasicategory X e 0 1)).map (d.ci.hom.app y) ≫
        eqToHom (Functor.congr_obj
          ((shiftColumnOneLeg X e).rightFunctor_comp_down d.hx_ci d.hy_ci) (d.A.obj y)) :=
  (shiftColumnOneLeg X e).downIso_hom_app d.hx_ci d.hy_ci d.ci y

private theorem LiftedShiftCornerComparisons.downCG_hom_app (y : HomotopyCategory U) :
    d.downCG.hom.app y =
      (rightValueDownFunctor (shiftCornerQuasicategory X e 1 0)).map (d.cg.hom.app y) ≫
        eqToHom (Functor.congr_obj
          ((shiftRowOneLeg X e).rightFunctor_comp_down d.hx_cg d.hy_cg) (d.A.obj y)) :=
  (shiftRowOneLeg X e).downIso_hom_app d.hx_cg d.hy_cg d.cg y

private theorem LiftedShiftCornerComparisons.downCR_hom_app (y : HomotopyCategory V) :
    d.downCR.hom.app y =
      (rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)).map (d.cr.hom.app y) ≫
        eqToHom (Functor.congr_obj
          ((shiftColumnZeroLeg X e).rightFunctor_comp_down d.hx_cr d.hy_cr) (d.B.obj y)) :=
  (shiftColumnZeroLeg X e).downIso_hom_app d.hx_cr d.hy_cr d.cr y

private theorem LiftedShiftCornerComparisons.downCK_hom_app (y : HomotopyCategory W) :
    d.downCK.hom.app y =
      (rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)).map (d.ck.hom.app y) ≫
        eqToHom (Functor.congr_obj
          ((shiftRowZeroLeg X e).rightFunctor_comp_down d.hx_ck d.hy_ck) (d.C.obj y)) :=
  (shiftRowZeroLeg X e).downIso_hom_app d.hx_ck d.hy_ck d.ck y

private theorem LiftedShiftCornerComparisons.lower_side_eq (y : HomotopyCategory U) :
    d.downCK.hom.app (I.obj y) ≫
        (mapHomotopyCategory
          (edgeInverseImage (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 1))).map
          (d.downCI.hom.app y) =
      (rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)).map
        (d.ck.hom.app (I.obj y) ≫
          (mapHomotopyCategory
            (rightFunctor (row e 0 ≫ inverseImages X) d.hx_ck d.hy_ck)).map
            (d.ci.hom.app y)) ≫
      eqToHom (Functor.congr_obj
        (comp_down_two
          ((shiftColumnOneLeg X e).rightFunctor_comp_down d.hx_ci d.hy_ci)
          ((shiftRowZeroLeg X e).rightFunctor_comp_down d.hx_ck d.hy_ck))
        (d.A.obj y)) :=
  paste_down_lower
    ((shiftColumnOneLeg X e).rightFunctor_comp_down d.hx_ci d.hy_ci)
    ((shiftRowZeroLeg X e).rightFunctor_comp_down d.hx_ck d.hy_ck)
    d.ci d.ck d.downCI d.downCK y (d.downCI_hom_app y) (d.downCK_hom_app (I.obj y))

private theorem LiftedShiftCornerComparisons.upper_side_eq
    (w_cell : I ⋙ L ⟶ G ⋙ J) (y : HomotopyCategory U) :
    ((d.downD.map (w_cell.app y) ≫ d.downCR.hom.app (G.obj y)) ≫
        (mapHomotopyCategory
          (edgeInverseImage (lTopSqVert (reverseShift (shiftOpSquare X e)) 1))).map
          (d.downCG.hom.app y)) =
      (rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)).map
        ((d.D.map (w_cell.app y) ≫ d.cr.hom.app (G.obj y)) ≫
          (mapHomotopyCategory
            (rightFunctor (column e 0 ≫ inverseImages X) d.hx_cr d.hy_cr)).map
            (d.cg.hom.app y)) ≫
      eqToHom (Functor.congr_obj
        (comp_down_two
          ((shiftRowOneLeg X e).rightFunctor_comp_down d.hx_cg d.hy_cg)
          ((shiftColumnZeroLeg X e).rightFunctor_comp_down d.hx_cr d.hy_cr))
        (d.A.obj y)) :=
  paste_down_upper w_cell
    ((shiftRowOneLeg X e).rightFunctor_comp_down d.hx_cg d.hy_cg)
    ((shiftColumnZeroLeg X e).rightFunctor_comp_down d.hx_cr d.hy_cr)
    d.cg d.cr d.downCG d.downCR y (d.downCG_hom_app y) (d.downCR_hom_app (G.obj y))

/-- Produce `ShiftReturn.CornerFaces (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s)) w`
directly from `LiftedShiftCornerComparisons` and the pointwise `FaceCoordinates` witness on the
descended corner functors `(d.downA, d.downB, d.downC, d.downD)` and descended comparisons
`(d.downCI, d.downCG, d.downCR, d.downCK)`. -/
private theorem LiftedShiftCornerComparisons.cornerFaces
    (w_cell : I ⋙ L ⟶ G ⋙ J)
    (faces : ∀ x : U _⦋0⦌,
      let y := HomotopyCategory.mk x
      let s := reverseShift (shiftOpSquare X e)
      let lower := legIso (lTopSqDownComp s)
      let upper := legIso (lTopSqAcrossComp s)
      ∃ (K : SSet.{w}) (F : HomotopyCategory K ⥤ HomotopyCategory (shiftCornerModel X e 1 1))
        (s₀ t₀ : K _⦋0⦌) (δ : Edge s₀ t₀)
        (hs : d.downD.obj (L.obj (I.obj y)) = F.obj (.mk s₀))
        (ht : F.obj (.mk t₀) =
          (mapHomotopyCategory (edgeInverseImage (lTopSqDiag s))).obj (d.downA.obj y)),
        FaceCoordinates F δ hs ht
          (d.downCK.hom.app (I.obj y) ≫
            (mapHomotopyCategory (edgeInverseImage (lTopSqHoriz s 1))).map (d.downCI.hom.app y))
          (lower.inv.app (d.downA.obj y)) ∧
        FaceCoordinates F δ hs ht
          ((d.downD.map (w_cell.app y) ≫ d.downCR.hom.app (G.obj y)) ≫
            (mapHomotopyCategory (edgeInverseImage (lTopSqVert s 1))).map (d.downCG.hom.app y))
          (upper.inv.app (d.downA.obj y))) :
    let s := reverseShift (shiftOpSquare X e)
    CornerFaces.{u + 1, u + 2, w}
      (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s)) w_cell :=
  ⟨d.downA, d.downB, d.downC, d.downD, d.downCI, d.downCG, d.downCR, d.downCK,
    d.isEquivalence_downA, d.isEquivalence_downB, d.isEquivalence_downC, d.isEquivalence_downD,
    faces⟩

end

/-- Transport the four `CellCorners.rowCornerFunctor` equivalences across the
`ShiftLegs.shiftCornerNodes` model equalities into `rightDiagram.value (shiftCornerLabel X e a b)`
and record their descended equivalences into `HomotopyCategory (shiftCornerModel X e a b)`
paired with `ShiftLegs.shiftCylinderLegs`. -/
private theorem shiftCylinderCornersDown
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    {f_cl : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom (inverseImages X)}
    (hf_cl : f_cl ≫ pullback.snd _ (inverseImages X) = q)
    (he_cl : SimplicialMap.IsCategoricalEquivalence f_cl)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hv : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    let hf : IsCartesianFibration f :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hf' : IsCartesianFibration (P ≫ f) := by
      unfold P f
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let R := rightTransport f hf
    let R' := rightTransport (P ≫ f) hf'
    let χ := inverseImages X
    let hn := shiftCornerNodes X e
    let A_lift : HomotopyCategory (correspondenceFiber f 1) ⥤
        HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 0)) :=
      rowCornerFunctor q e χ hf_cl 1 f rfl 1 ⋙ mapHomotopyCategory (eqToHom hn.2.2.2.2.1)
    let B_lift : HomotopyCategory (correspondenceFiber f 0) ⥤
        HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 0)) :=
      rowCornerFunctor q e χ hf_cl 1 f rfl 0 ⋙ mapHomotopyCategory (eqToHom hn.2.2.2.2.2.1)
    let C_lift : HomotopyCategory (correspondenceFiber (P ≫ f) 1) ⥤
        HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 1)) :=
      rowCornerFunctor q e χ hf_cl 0 (P ≫ f) (transport_proj q e H h) 1 ⋙
        mapHomotopyCategory (eqToHom hn.2.2.2.2.2.2.1)
    let D_lift : HomotopyCategory (correspondenceFiber (P ≫ f) 0) ⥤
        HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 1)) :=
      rowCornerFunctor q e χ hf_cl 0 (P ≫ f) (transport_proj q e H h) 0 ⋙
        mapHomotopyCategory (eqToHom hn.2.2.2.2.2.2.2)
    RowCylinder q (row e 0) (pullback.fst q (row e 0)) R'.choose_spec ∧
    RowCylinder q (row e 1) (pullback.fst q (row e 1)) R.choose_spec ∧
    A_lift.IsEquivalence ∧ B_lift.IsEquivalence ∧ C_lift.IsEquivalence ∧ D_lift.IsEquivalence ∧
    (A_lift ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 0 0)).IsEquivalence ∧
    (B_lift ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 1 0)).IsEquivalence ∧
    (C_lift ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 0 1)).IsEquivalence ∧
    (D_lift ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)).IsEquivalence := by
  intro P f hf hf' R R' χ hn A_lift B_lift C_lift D_lift
  obtain ⟨hrc₀, hrc₁, _⟩ := shiftCylinderLegs X e q hq H h h₀ hv
  have hA : A_lift.IsEquivalence :=
    isEquivalence_comp_mapHomotopyCategory_eqToHom hn.2.2.2.2.1 _
      (isEquivalence_rowCornerFunctor q e χ hq.1 hf_cl he_cl 1 f rfl 1)
  have hB : B_lift.IsEquivalence :=
    isEquivalence_comp_mapHomotopyCategory_eqToHom hn.2.2.2.2.2.1 _
      (isEquivalence_rowCornerFunctor q e χ hq.1 hf_cl he_cl 1 f rfl 0)
  have hC : C_lift.IsEquivalence :=
    isEquivalence_comp_mapHomotopyCategory_eqToHom hn.2.2.2.2.2.2.1 _
      (isEquivalence_rowCornerFunctor q e χ hq.1 hf_cl he_cl 0 (P ≫ f) (transport_proj q e H h) 1)
  have hD : D_lift.IsEquivalence :=
    isEquivalence_comp_mapHomotopyCategory_eqToHom hn.2.2.2.2.2.2.2 _
      (isEquivalence_rowCornerFunctor q e χ hq.1 hf_cl he_cl 0 (P ≫ f) (transport_proj q e H h) 0)
  exact ⟨hrc₀, hrc₁, hA, hB, hC, hD,
    isEquivalence_comp_rightValueDownFunctor A_lift hA,
    isEquivalence_comp_rightValueDownFunctor B_lift hB,
    isEquivalence_comp_rightValueDownFunctor C_lift hC,
    isEquivalence_comp_rightValueDownFunctor D_lift hD⟩

end
end

/-! ### 5. Moving (nonconstant) witness -/

-- Moving witness: on the walking arrow `Δ[1]`, descending a lifted comparison for the
-- nonconstant identity functor via `downLegIso` preserves the equivalence, separates the two
-- vertices `0 ≠ 1` in the descended homotopy category, identifies the component as
-- `(homotopyCategoryULiftDown).map (old.hom.app _) ≫ eqToHom _`, and matches the action on the
-- nondegenerate moving edge `0 ⟶ 1`.
-- The nonconstant example expands the vertex and edge formulas of the lifted action.
set_option maxHeartbeats 400000 in
example :
    let K : SSet.{1} := Δ[1]
    let F : K ⟶ K := 𝟙 _
    let KLift : SSet.{2} := (SSet.uliftFunctor.{2, 1}).obj K
    let I : HomotopyCategory KLift ⥤ HomotopyCategory KLift :=
      mapHomotopyCategory ((SSet.uliftFunctor.{2, 1}).map F)
    let A : HomotopyCategory KLift ⥤ HomotopyCategory KLift := 𝟭 _
    let C : HomotopyCategory KLift ⥤ HomotopyCategory KLift := 𝟭 _
    let old : I ⋙ C ≅ A ⋙ mapHomotopyCategory ((SSet.uliftFunctor.{2, 1}).map F) := Iso.refl _
    let cDown := downLegIso F old
    let downK := A ⋙ homotopyCategoryULiftDown.{2} K
    let x₀ : KLift _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 0)
    let x₁ : KLift _⦋0⦌ := ULift.up (stdSimplex.obj₀Equiv.symm 1)
    downK.IsEquivalence ∧
    mapHomotopyCategory ((SSet.uliftFunctor.{2, 1}).map F) ⋙ homotopyCategoryULiftDown.{2} K =
      homotopyCategoryULiftDown.{2} K ⋙ mapHomotopyCategory F ∧
    ¬ Nonempty (downK.obj (HomotopyCategory.mk x₀) ≅ downK.obj (HomotopyCategory.mk x₁)) ∧
    cDown.hom.app (HomotopyCategory.mk x₀) =
      (homotopyCategoryULiftDown.{2} K).map (old.hom.app (HomotopyCategory.mk x₀)) ≫
        eqToHom (mapHomotopyCategory_uliftFunctor_comp_down_obj F (A.obj (HomotopyCategory.mk x₀))) ∧
    ∃ e₀₁ : Edge x₀ x₁,
      (homotopyCategoryULiftDown.{2} K).map
        ((mapHomotopyCategory ((SSet.uliftFunctor.{2, 1}).map F)).map (homMk e₀₁)) =
      (mapHomotopyCategory F).map
        ((homotopyCategoryULiftDown.{2} K).map (homMk e₀₁)) := by
  intro K F KLift I A C old cDown downK x₀ x₁
  refine ⟨isEquivalence_comp_homotopyCategoryULiftDown A inferInstance,
    mapHomotopyCategory_uliftFunctor_comp_down.{1, 2} F, ?_, downLegIso_hom_app F old _, ?_⟩
  · rintro ⟨iso⟩
    change (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0) :
        HomotopyCategory (Δ[1] : SSet.{1})) ≅
      HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 1) at iso
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom iso.inv
    let w : (Δ[1] : SSet.{1}) ⟶ Δ[1] := SSet.yonedaEquiv.symm e.edge
    have hw1 : (stdSimplex.δ (1 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 1 := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (1 : Fin 2)
      rw [e.src_eq, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    have hw0 : (stdSimplex.δ (0 : Fin 2) ≫ w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm 0 := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (0 : Fin 2)
      rw [e.tgt_eq, SSet.yonedaEquiv_symm_zero] at h
      exact congrFun (congrArg (fun k ↦ (k.app (op ⦋0⦌) : _ → _)) h) _
    rcases stdSimplex_one_edge_eq_id_or_const w with hw | ⟨k, hw⟩
    · rw [hw, Category.comp_id, stdSimplex.δ_one_eq_const] at hw1
      exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hw1)
    · rw [hw, SSet.comp_const] at hw1 hw0
      exact (by decide : (1 : Fin 2) ≠ 0)
        (stdSimplex.obj₀Equiv.symm.injective (hw1.symm.trans hw0))
  · let eBase : Edge (X := K) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
      Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
              SSet.yonedaEquiv_const])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
              SSet.yonedaEquiv_const])
    exact ⟨edgeULiftUp.{2} eBase,
      mapHomotopyCategory_uliftFunctor_comp_down_map_mk F (homMk (edgeULiftUp.{2} eBase))⟩

end
end HigherToposTheory.ShiftSection
