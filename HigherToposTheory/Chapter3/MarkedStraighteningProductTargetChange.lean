module

public import HigherToposTheory.Chapter3.MarkedStraighteningProductPointCases
public import HigherToposTheory.Chapter3.MarkedHornSliceGenerators
import all HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningProductPointCases
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConeLifting
import all HigherToposTheory.Chapter5.CoherentBoundaryAttachment
import all HigherToposTheory.Chapter5.RealizedCoherentBoundary
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import all LeanFormalizations.Quasicategories.SimplicialWalkingArrow
import all LeanFormalizations.Quasicategories.CoherentInnerHornAttachment
import all HigherToposTheory.Chapter1.CoherentBoundaryImage
import LeanFormalizations.CompleteSegalSpaces.Reedy
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Target-change compatibility and cosieve invariance for marked straightening products

This file proves two structural ingredients used to finish the edge-edge cases of
**HTT Proposition 3.2.1.13** (April 9, 2017, printed pp. 176–177,
[PDF pp. 194–195](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194)):

* The canonical comparison
  `extend (φ × φ') (F ⊠ F') ⟶ (extend φ F) ⊠ (extend φ' F')`,
  which is an isomorphism on free marked diagrams and is preserved by pushouts in each
  variable, together with its compatibility with
  `coherentMarkedStraighteningProductComparison`.
* Cosieve invariance of marked straightening at a target object `u : B`: boundary
  attachments `∂Δ[n]♭ ↪ Δ[n]♭` and edge-marking attachments `Δ[1]♭ ↪ Δ[1]♯` whose
  initial vertex maps to an object `w : B` with `IsInitial (u ⟶[SSet] w)` induce
  isomorphisms on `St⁺_φ(-)(u)`.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp vertex vertex_map)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Restriction and left Kan extension of exterior products -/

namespace MarkedSimplicialPresheafDiagram

variable {C C' B B' : SmallSimplicialCategory.{u}}

private theorem simCatProdMap_hom (φ : C ⟶ B) (φ' : C' ⟶ B')
    (x y : SimplicialCategoryProduct.obj C C') :
    (SimplicialCategoryProduct.map φ φ').map x y =
      (φ.map x.1 y.1) ⊗ₘ (φ'.map x.2 y.2) :=
  SimplicialCategoryProduct.map_hom φ φ' x y

private theorem restrictExteriorProduct_action (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B')
    (x y : SimplicialCategoryProduct.obj C C') :
    ((restrict (SimplicialCategoryProduct.map φ φ')).obj (G.exteriorProduct G')).diagram.presheaf.action x y =
      (((restrict φ).obj G).exteriorProduct ((restrict φ').obj G')).diagram.presheaf.action x y := by
  let i := SimplicialCategoryProduct.map φ φ'
  change ((SimplicialPresheafDiagram.restrict i).obj (G.exteriorProduct G').diagram).presheaf.action x y = _
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
  change i.map x y ▷ _ ≫
      (SimplicialPresheaf.exteriorProduct G.diagram.presheaf G'.diagram.presheaf).action (i.obj x) (i.obj y) =
    (SimplicialPresheaf.exteriorProduct ((restrict φ).obj G).diagram.presheaf
      ((restrict φ').obj G').diagram.presheaf).action x y
  rw [SimplicialPresheaf.exteriorProduct_action, SimplicialPresheaf.exteriorProduct_action]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst]
    refine Eq.trans ?_ (lift_fst _ _).symm
    change i.map x y ▷ _ ≫ (fst _ _ ⊗ₘ fst _ _) ≫ G.diagram.presheaf.action (i.obj x).1 (i.obj y).1 =
      (fst _ _ ⊗ₘ fst _ _) ≫ ((SimplicialPresheafDiagram.restrict φ).obj G.diagram).presheaf.action x.1 y.1
    rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
      ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [Category.assoc, lift_snd]
    refine Eq.trans ?_ (lift_snd _ _).symm
    change i.map x y ▷ _ ≫ (snd _ _ ⊗ₘ snd _ _) ≫ G'.diagram.presheaf.action (i.obj x).2 (i.obj y).2 =
      (snd _ _ ⊗ₘ snd _ _) ≫ ((SimplicialPresheafDiagram.restrict φ').obj G'.diagram).presheaf.action x.2 y.2
    rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction,
      ← Category.assoc, ← Category.assoc]
    congr 1

private def restrictExteriorProductToDiag (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B') :
    ((restrict (SimplicialCategoryProduct.map φ φ')).obj (G.exteriorProduct G')).diagram ⟶
      (((restrict φ).obj G).exteriorProduct ((restrict φ').obj G')).diagram :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact restrictExteriorProduct_action φ φ' G G' x y)

private def restrictExteriorProductInvDiag (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B') :
    (((restrict φ).obj G).exteriorProduct ((restrict φ').obj G')).diagram ⟶
      ((restrict (SimplicialCategoryProduct.map φ φ')).obj (G.exteriorProduct G')).diagram :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact (restrictExteriorProduct_action φ φ' G G' x y).symm)

private theorem restrictExteriorProductToDiag_component (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B')
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (restrictExteriorProductToDiag φ φ' G G') x = 𝟙 _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem restrictExteriorProductInvDiag_component (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B')
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (restrictExteriorProductInvDiag φ φ' G G') x = 𝟙 _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- Restriction along a product functor `φ × φ'` commutes with exterior product on the nose. -/
def restrictExteriorProductIso (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B') :
    (restrict (SimplicialCategoryProduct.map φ φ')).obj (G.exteriorProduct G') ≅
      ((restrict φ).obj G).exteriorProduct ((restrict φ').obj G') where
  hom := ⟨restrictExteriorProductToDiag φ φ' G G', fun x e he ↦ by
    rw [restrictExteriorProductToDiag_component, Category.comp_id]; exact he⟩
  inv := ⟨restrictExteriorProductInvDiag φ φ' G G', fun x e he ↦ by
    rw [restrictExteriorProductInvDiag_component, Category.comp_id]; exact he⟩
  hom_inv_id := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom, SimplicialPresheafDiagram.component_comp, id_hom,
      SimplicialPresheafDiagram.component_id]
    change SimplicialPresheafDiagram.component (restrictExteriorProductToDiag φ φ' G G') x ≫
      SimplicialPresheafDiagram.component (restrictExteriorProductInvDiag φ φ' G G') x = 𝟙 _
    rw [restrictExteriorProductToDiag_component, restrictExteriorProductInvDiag_component,
      Category.comp_id]
  inv_hom_id := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom, SimplicialPresheafDiagram.component_comp, id_hom,
      SimplicialPresheafDiagram.component_id]
    change SimplicialPresheafDiagram.component (restrictExteriorProductInvDiag φ φ' G G') x ≫
      SimplicialPresheafDiagram.component (restrictExteriorProductToDiag φ φ' G G') x = 𝟙 _
    rw [restrictExteriorProductInvDiag_component, restrictExteriorProductToDiag_component,
      Category.comp_id]

private theorem restrictExteriorProductIso_hom_component (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B')
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (restrictExteriorProductIso φ φ' G G').hom.hom x = 𝟙 _ :=
  restrictExteriorProductToDiag_component φ φ' G G' x

private theorem restrictExteriorProductIso_inv_component (φ : C ⟶ B) (φ' : C' ⟶ B')
    (G : MarkedSimplicialPresheafDiagram B) (G' : MarkedSimplicialPresheafDiagram B')
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (restrictExteriorProductIso φ φ' G G').inv.hom x = 𝟙 _ :=
  restrictExteriorProductInvDiag_component φ φ' G G' x

/-- Canonical comparison map `extend (φ × φ') (F ⊠ F') ⟶ (extend φ F) ⊠ (extend φ' F')`. -/
def extendExteriorProductComparison (φ : C ⟶ B) (φ' : C' ⟶ B')
    (F : MarkedSimplicialPresheafDiagram C) (F' : MarkedSimplicialPresheafDiagram C') :
    (extend (SimplicialCategoryProduct.map φ φ')).obj (F.exteriorProduct F') ⟶
      ((extend φ).obj F).exteriorProduct ((extend φ').obj F') :=
  ((extendAdjunction (SimplicialCategoryProduct.map φ φ')).homEquiv _ _).symm
    (exteriorProductMap ((extendAdjunction φ).unit.app F) ((extendAdjunction φ').unit.app F') ≫
      (restrictExteriorProductIso φ φ' ((extend φ).obj F) ((extend φ').obj F')).inv)

theorem extendExteriorProductComparison_adj (φ : C ⟶ B) (φ' : C' ⟶ B')
    (F : MarkedSimplicialPresheafDiagram C) (F' : MarkedSimplicialPresheafDiagram C') :
    (extendAdjunction (SimplicialCategoryProduct.map φ φ')).homEquiv _ _
      (extendExteriorProductComparison φ φ' F F') =
    exteriorProductMap ((extendAdjunction φ).unit.app F) ((extendAdjunction φ').unit.app F') ≫
      (restrictExteriorProductIso φ φ' ((extend φ).obj F) ((extend φ').obj F')).inv :=
  ((extendAdjunction (SimplicialCategoryProduct.map φ φ')).homEquiv _ _).apply_symm_apply _

theorem extendExteriorProductComparison_natural_left (φ : C ⟶ B) (φ' : C' ⟶ B')
    {F₁ F₂ : MarkedSimplicialPresheafDiagram C} (f : F₁ ⟶ F₂)
    (F' : MarkedSimplicialPresheafDiagram C') :
    (extend (SimplicialCategoryProduct.map φ φ')).map (exteriorProductMap f (𝟙 F')) ≫
      extendExteriorProductComparison φ φ' F₂ F' =
    extendExteriorProductComparison φ φ' F₁ F' ≫
      exteriorProductMap ((extend φ).map f) (𝟙 ((extend φ').obj F')) := by
  let i := SimplicialCategoryProduct.map φ φ'
  let adj := extendAdjunction i
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    extendExteriorProductComparison_adj, extendExteriorProductComparison_adj]
  apply Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [comp_hom, SimplicialPresheafDiagram.component_comp,
    restrictExteriorProductIso_inv_component, markedRestrict_component,
    exteriorProductMap_component_hom, id_hom, SimplicialPresheafDiagram.component_id]
  have hn := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom x.1)
    ((extendAdjunction φ).unit.naturality f)
  simp only [Functor.id_map, Functor.comp_map, comp_hom, SimplicialPresheafDiagram.component_comp,
    markedRestrict_component] at hn
  change (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) ≫ 𝟙 _ = ((_ ⊗ₘ _) ≫ 𝟙 _) ≫ (_ ⊗ₘ _)
  rw [Category.comp_id, Category.comp_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp]
  exact congrArg₂ (· ⊗ₘ ·) hn (Category.comp_id _).symm

theorem extendExteriorProductComparison_natural_right (φ : C ⟶ B) (φ' : C' ⟶ B')
    (F : MarkedSimplicialPresheafDiagram C)
    {F₁' F₂' : MarkedSimplicialPresheafDiagram C'} (g : F₁' ⟶ F₂') :
    (extend (SimplicialCategoryProduct.map φ φ')).map (exteriorProductMap (𝟙 F) g) ≫
      extendExteriorProductComparison φ φ' F F₂' =
    extendExteriorProductComparison φ φ' F F₁' ≫
      exteriorProductMap (𝟙 ((extend φ).obj F)) ((extend φ').map g) := by
  let i := SimplicialCategoryProduct.map φ φ'
  let adj := extendAdjunction i
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    extendExteriorProductComparison_adj, extendExteriorProductComparison_adj]
  apply Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [comp_hom, SimplicialPresheafDiagram.component_comp,
    restrictExteriorProductIso_inv_component, markedRestrict_component,
    exteriorProductMap_component_hom, id_hom, SimplicialPresheafDiagram.component_id]
  have hn := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom x.2)
    ((extendAdjunction φ').unit.naturality g)
  simp only [Functor.id_map, Functor.comp_map, comp_hom, SimplicialPresheafDiagram.component_comp,
    markedRestrict_component] at hn
  change (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) ≫ 𝟙 _ = ((_ ⊗ₘ _) ≫ 𝟙 _) ≫ (_ ⊗ₘ _)
  rw [Category.comp_id, Category.comp_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp]
  exact congrArg₂ (· ⊗ₘ ·) (Category.comp_id _).symm hn

private def freeExteriorProductToComp (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    (((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K')).diagram.presheaf.value x ⟶
      ((freeMarkedDiagramFunctor (D := SimplicialCategoryProduct.obj C C') (c, c')).obj (K ⊗ K')).diagram.presheaf.value x :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _))

private def freeExteriorProductInvComp (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    ((freeMarkedDiagramFunctor (D := SimplicialCategoryProduct.obj C C') (c, c')).obj (K ⊗ K')).diagram.presheaf.value x ⟶
      (((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K')).diagram.presheaf.value x :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _))

private theorem freeExteriorProduct_to_inv (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    freeExteriorProductToComp c c' K K' x ≫ freeExteriorProductInvComp c c' K K' x = 𝟙 _ := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl

private theorem freeExteriorProduct_inv_to (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    freeExteriorProductInvComp c c' K K' x ≫ freeExteriorProductToComp c c' K K' x = 𝟙 _ := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl

private theorem freeExteriorProduct_to_action (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x y : SimplicialCategoryProduct.obj C C') :
    (((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K')).diagram.presheaf.action x y ≫
        freeExteriorProductToComp c c' K K' x =
      (x ⟶[SSet.{u}] y) ◁ freeExteriorProductToComp c c' K K' y ≫
        ((freeMarkedDiagramFunctor (D := SimplicialCategoryProduct.obj C C') (c, c')).obj (K ⊗ K')).diagram.presheaf.action x y := by
  change (SimplicialPresheaf.exteriorProduct ((freeMarkedDiagramFunctor c).obj K).diagram.presheaf
      ((freeMarkedDiagramFunctor c').obj K').diagram.presheaf).action x y ≫ freeExteriorProductToComp c c' K K' x =
    (x ⟶[SSet.{u}] y) ◁ freeExteriorProductToComp c c' K K' y ≫ (freeMarkedPresheaf (c, c') (K ⊗ K')).action x y
  rw [SimplicialPresheaf.exteriorProduct_action, freeMarkedPresheaf_action]
  apply CartesianMonoidalCategory.hom_ext <;> apply CartesianMonoidalCategory.hom_ext
  · simp only [freeExteriorProductToComp, Category.assoc, lift_fst]
    rw [← Category.assoc (lift _ _), lift_fst, Category.assoc]
    change ((fst _ _ ⊗ₘ fst _ _) ≫ (freeMarkedPresheaf c K).action x.1 y.1) ≫ fst _ _ = _
    rw [freeMarkedPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    rintro ⟨⟨f₁, f₂⟩, ⟨⟨g₁, k⟩, ⟨g₂, k'⟩⟩⟩
    rfl
  · simp only [freeExteriorProductToComp, Category.assoc, lift_fst, lift_snd]
    rw [← Category.assoc (lift _ _), lift_snd, Category.assoc]
    change ((snd _ _ ⊗ₘ snd _ _) ≫ (freeMarkedPresheaf c' K').action x.2 y.2) ≫ fst _ _ = _
    rw [freeMarkedPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    rintro ⟨⟨f₁, f₂⟩, ⟨⟨g₁, k⟩, ⟨g₂, k'⟩⟩⟩
    rfl
  · simp only [freeExteriorProductToComp, Category.assoc, lift_snd, lift_fst]
    rw [← Category.assoc (lift _ _), lift_fst, Category.assoc]
    change ((fst _ _ ⊗ₘ fst _ _) ≫ (freeMarkedPresheaf c K).action x.1 y.1) ≫ snd _ _ = _
    rw [freeMarkedPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    rintro ⟨⟨f₁, f₂⟩, ⟨⟨g₁, k⟩, ⟨g₂, k'⟩⟩⟩
    rfl
  · simp only [freeExteriorProductToComp, Category.assoc, lift_snd]
    rw [← Category.assoc (lift _ _), lift_snd, Category.assoc]
    change ((snd _ _ ⊗ₘ snd _ _) ≫ (freeMarkedPresheaf c' K').action x.2 y.2) ≫ snd _ _ = _
    rw [freeMarkedPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
    rintro ⟨⟨f₁, f₂⟩, ⟨⟨g₁, k⟩, ⟨g₂, k'⟩⟩⟩
    rfl

private theorem freeExteriorProduct_inv_action (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x y : SimplicialCategoryProduct.obj C C') :
    ((freeMarkedDiagramFunctor (D := SimplicialCategoryProduct.obj C C') (c, c')).obj (K ⊗ K')).diagram.presheaf.action x y ≫
        freeExteriorProductInvComp c c' K K' x =
      (x ⟶[SSet.{u}] y) ◁ freeExteriorProductInvComp c c' K K' y ≫
        (((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K')).diagram.presheaf.action x y := by
  have h1 := congrArg (fun k ↦ (x ⟶[SSet.{u}] y) ◁ freeExteriorProductInvComp c c' K K' y ≫
      k ≫ freeExteriorProductInvComp c c' K K' x)
    (freeExteriorProduct_to_action c c' K K' x y)
  simp only [Category.assoc, freeExteriorProduct_to_inv, Category.comp_id,
    ← whiskerLeft_comp_assoc, freeExteriorProduct_inv_to, whiskerLeft_id, Category.id_comp] at h1
  exact h1.symm

private def freeExteriorProductToDiag (c : C) (c' : C') (K K' : MarkedSSet.{u}) :
    (((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K')).diagram ⟶
      ((freeMarkedDiagramFunctor (D := SimplicialCategoryProduct.obj C C') (c, c')).obj (K ⊗ K')).diagram :=
  SimplicialPresheaf.Transformation.ofAction
    (freeExteriorProductToComp c c' K K') (freeExteriorProduct_to_action c c' K K')

private def freeExteriorProductInvDiag (c : C) (c' : C') (K K' : MarkedSSet.{u}) :
    ((freeMarkedDiagramFunctor (D := SimplicialCategoryProduct.obj C C') (c, c')).obj (K ⊗ K')).diagram ⟶
      (((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K')).diagram :=
  SimplicialPresheaf.Transformation.ofAction
    (freeExteriorProductInvComp c c' K K') (freeExteriorProduct_inv_action c c' K K')

private theorem freeExteriorProductToDiag_component (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (freeExteriorProductToDiag c c' K K') x =
      freeExteriorProductToComp c c' K K' x :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

private theorem freeExteriorProductInvDiag_component (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (freeExteriorProductInvDiag c c' K K') x =
      freeExteriorProductInvComp c c' K K' x :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- Exterior product of two free marked diagrams is canonically isomorphic to the free marked
diagram on the product object and tensor product of values. -/
def freeExteriorProductIso (c : C) (c' : C') (K K' : MarkedSSet.{u}) :
    ((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K') ≅
      (freeMarkedDiagramFunctor (D := SimplicialCategoryProduct.obj C C') (c, c')).obj (K ⊗ K') where
  hom := ⟨freeExteriorProductToDiag c c' K K', fun x e he ↦ by
    rw [freeExteriorProductToDiag_component]
    refine ⟨trivial, ?_, ?_⟩
    · change (e ≫ freeExteriorProductToComp c c' K K' x) ≫ snd _ _ ≫ fst _ _ ∈ K.marked
      have h : freeExteriorProductToComp c c' K K' x ≫ snd _ _ ≫ fst _ _ = fst _ _ ≫ snd _ _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
      rw [Category.assoc, h, ← Category.assoc]
      exact he.1.2
    · change (e ≫ freeExteriorProductToComp c c' K K' x) ≫ snd _ _ ≫ snd _ _ ∈ K'.marked
      have h : freeExteriorProductToComp c c' K K' x ≫ snd _ _ ≫ snd _ _ = snd _ _ ≫ snd _ _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
      rw [Category.assoc, h, ← Category.assoc]
      exact he.2.2⟩
  inv := ⟨freeExteriorProductInvDiag c c' K K', fun x e he ↦ by
    rw [freeExteriorProductInvDiag_component]
    refine ⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩⟩
    · change (e ≫ freeExteriorProductInvComp c c' K K' x) ≫ fst _ _ ≫ snd _ _ ∈ K.marked
      have h : freeExteriorProductInvComp c c' K K' x ≫ fst _ _ ≫ snd _ _ = snd _ _ ≫ fst _ _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
      rw [Category.assoc, h, ← Category.assoc]
      exact he.2.1
    · change (e ≫ freeExteriorProductInvComp c c' K K' x) ≫ snd _ _ ≫ snd _ _ ∈ K'.marked
      have h : freeExteriorProductInvComp c c' K K' x ≫ snd _ _ ≫ snd _ _ = snd _ _ ≫ snd _ _ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
      rw [Category.assoc, h, ← Category.assoc]
      exact he.2.2⟩
  hom_inv_id := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom, SimplicialPresheafDiagram.component_comp, id_hom,
      SimplicialPresheafDiagram.component_id]
    change SimplicialPresheafDiagram.component (freeExteriorProductToDiag c c' K K') x ≫
      SimplicialPresheafDiagram.component (freeExteriorProductInvDiag c c' K K') x = 𝟙 _
    rw [freeExteriorProductToDiag_component, freeExteriorProductInvDiag_component]
    exact freeExteriorProduct_to_inv c c' K K' x
  inv_hom_id := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom, SimplicialPresheafDiagram.component_comp, id_hom,
      SimplicialPresheafDiagram.component_id]
    change SimplicialPresheafDiagram.component (freeExteriorProductInvDiag c c' K K') x ≫
      SimplicialPresheafDiagram.component (freeExteriorProductToDiag c c' K K') x = 𝟙 _
    rw [freeExteriorProductInvDiag_component, freeExteriorProductToDiag_component]
    exact freeExteriorProduct_inv_to c c' K K' x

private theorem freeExteriorProductIso_hom_component (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (freeExteriorProductIso c c' K K').hom.hom x =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
        (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)) :=
  freeExteriorProductToDiag_component c c' K K' x

private theorem freeExteriorProductIso_inv_component (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (x : SimplicialCategoryProduct.obj C C') :
    SimplicialPresheafDiagram.component (freeExteriorProductIso c c' K K').inv.hom x =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _))
        (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)) :=
  freeExteriorProductInvDiag_component c c' K K' x

private theorem adjComp_homEquiv_apply {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} {F' : C₂ ⥤ C₃} {G' : C₃ ⥤ C₂}
    (a₁ : F ⊣ G) (a₂ : F' ⊣ G') {X : C₁} {Y : C₃} (f : (F ⋙ F').obj X ⟶ Y) :
    (a₁.comp a₂).homEquiv X Y f = a₁.homEquiv X (G'.obj Y) (a₂.homEquiv (F.obj X) Y f) := by
  rw [Adjunction.comp_homEquiv]; rfl

private theorem extendFreeIso_unit_component (φ : C ⟶ B) (c : C) (K : MarkedSSet.{u}) :
    ((λ_ K.obj).inv ≫ (eId SSet.{u} c ▷ K.obj)) ≫
      SimplicialPresheafDiagram.component
        ((extendAdjunction φ).unit.app ((freeMarkedDiagramFunctor c).obj K) ≫
          (restrict φ).map ((extendFreeIso φ c).hom.app K)).hom c =
    (λ_ K.obj).inv ≫ (eId SSet.{u} (φ.obj c) ▷ K.obj) := by
  let adjF := freeMarkedDiagramAdjunction c
  let adjE := extendAdjunction φ
  let adjB := freeMarkedDiagramAdjunction (φ.obj c)
  have hU : (adjF.comp adjE).homEquiv K ((freeMarkedDiagramFunctor (φ.obj c)).obj K)
      ((extendFreeIso φ c).hom.app K) = adjB.unit.app K :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app (adjF.comp adjE) adjB K
  have h1 : ((adjF.comp adjE).homEquiv K ((freeMarkedDiagramFunctor (φ.obj c)).obj K)
      ((extendFreeIso φ c).hom.app K)).hom =
      ((λ_ K.obj).inv ≫ (eId SSet.{u} c ▷ K.obj)) ≫
        SimplicialPresheafDiagram.component
          ((adjE.unit.app ((freeMarkedDiagramFunctor c).obj K) ≫
            (restrict φ).map ((extendFreeIso φ c).hom.app K))).hom c := by
    rw [adjComp_homEquiv_apply adjF adjE, freeMarkedDiagramAdjunction_homEquiv_hom, adjE.homEquiv_unit,
      Category.assoc]
  have h2 : (adjB.unit.app K).hom = (λ_ K.obj).inv ≫ (eId SSet.{u} (φ.obj c) ▷ K.obj) := by
    rw [show adjB.unit.app K = adjB.homEquiv K ((freeMarkedDiagramFunctor (φ.obj c)).obj K) (𝟙 _) from rfl,
      freeMarkedDiagramAdjunction_homEquiv_hom, id_hom, SimplicialPresheafDiagram.component_id]
    exact congrArg ((λ_ K.obj).inv ≫ ·) (Category.comp_id _)
  exact h1.symm.trans ((congrArg MarkedSSet.Hom.hom hU).trans h2)

private theorem freeExteriorProduct_unit_eq (φ : C ⟶ B) (φ' : C' ⟶ B')
    (c : C) (c' : C') (K K' : MarkedSSet.{u})
    (f₁ : ((c ⟶[SSet.{u}] c) ⊗ K.obj) ⟶ ((φ.obj c ⟶[SSet.{u}] φ.obj c) ⊗ K.obj))
    (f₂ : ((c' ⟶[SSet.{u}] c') ⊗ K'.obj) ⟶ ((φ'.obj c' ⟶[SSet.{u}] φ'.obj c') ⊗ K'.obj))
    (hu1 : ((λ_ K.obj).inv ≫ (eId SSet.{u} c ▷ K.obj)) ≫ f₁ =
      (λ_ K.obj).inv ≫ (eId SSet.{u} (φ.obj c) ▷ K.obj))
    (hu2 : ((λ_ K'.obj).inv ≫ (eId SSet.{u} c' ▷ K'.obj)) ≫ f₂ =
      (λ_ K'.obj).inv ≫ (eId SSet.{u} (φ'.obj c') ▷ K'.obj)) :
    let q : SimplicialCategoryProduct.obj C C' := (c, c')
    let p : SimplicialCategoryProduct.obj B B' := (φ.obj c, φ'.obj c')
    (λ_ (K ⊗ K').obj).inv ≫ eId SSet.{u} q ▷ (K ⊗ K').obj ≫
      lift (lift (fst ((c ⟶[SSet.{u}] c) ⊗ (c' ⟶[SSet.{u}] c')) (K.obj ⊗ K'.obj) ≫ fst _ _)
                 (snd ((c ⟶[SSet.{u}] c) ⊗ (c' ⟶[SSet.{u}] c')) (K.obj ⊗ K'.obj) ≫ fst _ _))
           (lift (fst ((c ⟶[SSet.{u}] c) ⊗ (c' ⟶[SSet.{u}] c')) (K.obj ⊗ K'.obj) ≫ snd _ _)
                 (snd ((c ⟶[SSet.{u}] c) ⊗ (c' ⟶[SSet.{u}] c')) (K.obj ⊗ K'.obj) ≫ snd _ _)) ≫
      (f₁ ⊗ₘ f₂) ≫
      lift (lift (fst ((φ.obj c ⟶[SSet.{u}] φ.obj c) ⊗ K.obj) ((φ'.obj c' ⟶[SSet.{u}] φ'.obj c') ⊗ K'.obj) ≫ fst _ _)
                 (snd ((φ.obj c ⟶[SSet.{u}] φ.obj c) ⊗ K.obj) ((φ'.obj c' ⟶[SSet.{u}] φ'.obj c') ⊗ K'.obj) ≫ fst _ _))
           (lift (fst ((φ.obj c ⟶[SSet.{u}] φ.obj c) ⊗ K.obj) ((φ'.obj c' ⟶[SSet.{u}] φ'.obj c') ⊗ K'.obj) ≫ snd _ _)
                 (snd ((φ.obj c ⟶[SSet.{u}] φ.obj c) ⊗ K.obj) ((φ'.obj c' ⟶[SSet.{u}] φ'.obj c') ⊗ K'.obj) ≫ snd _ _)) =
    (λ_ (K ⊗ K').obj).inv ≫ eId SSet.{u} p ▷ (K ⊗ K').obj := by
  intro q p
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, a'⟩
  have hu1a := ConcreteCategory.congr_hom (NatTrans.congr_app hu1 d) a
  have hu2a := ConcreteCategory.congr_hom (NatTrans.congr_app hu2 d) a'
  have h11 := congrArg Prod.fst hu1a
  have h21 := congrArg Prod.fst hu2a
  have h12 := congrArg Prod.snd hu1a
  have h22 := congrArg Prod.snd hu2a
  exact Prod.ext (Prod.ext h11 h21) (Prod.ext h12 h22)

/-- `extendExteriorProductComparison` is an isomorphism on pairs of free marked diagrams. -/
theorem isIso_extendExteriorProductComparison_free (φ : C ⟶ B) (φ' : C' ⟶ B')
    (c : C) (c' : C') (K K' : MarkedSSet.{u}) :
    IsIso (extendExteriorProductComparison φ φ' ((freeMarkedDiagramFunctor c).obj K) ((freeMarkedDiagramFunctor c').obj K')) := by
  let i := SimplicialCategoryProduct.map φ φ'
  let p : SimplicialCategoryProduct.obj B B' := (φ.obj c, φ'.obj c')
  let e1 : (extend i).obj (((freeMarkedDiagramFunctor c).obj K).exteriorProduct ((freeMarkedDiagramFunctor c').obj K')) ≅
      (freeMarkedDiagramFunctor p).obj (K ⊗ K') :=
    (extend i).mapIso (freeExteriorProductIso c c' K K') ≪≫
      (extendFreeIso i (c, c')).app (K ⊗ K')
  let e2' : ((extend φ).obj ((freeMarkedDiagramFunctor c).obj K)).exteriorProduct
      ((extend φ').obj ((freeMarkedDiagramFunctor c').obj K')) ≅
      (freeMarkedDiagramFunctor p).obj (K ⊗ K') :=
    (((extend φ').obj ((freeMarkedDiagramFunctor c').obj K')).exteriorProductLeft.mapIso ((extendFreeIso φ c).app K)) ≪≫
      (((freeMarkedDiagramFunctor (φ.obj c)).obj K).exteriorProductRight.mapIso ((extendFreeIso φ' c').app K')) ≪≫
      freeExteriorProductIso (φ.obj c) (φ'.obj c') K K'
  suffices h : extendExteriorProductComparison φ φ' ((freeMarkedDiagramFunctor c).obj K) ((freeMarkedDiagramFunctor c').obj K') ≫
      e2'.hom = e1.hom by
    have : IsIso (extendExteriorProductComparison φ φ' ((freeMarkedDiagramFunctor c).obj K) ((freeMarkedDiagramFunctor c').obj K') ≫
        e2'.hom) := h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ e2'.hom
  let adj := (freeMarkedDiagramAdjunction (D := SimplicialCategoryProduct.obj C C') (c, c')).comp
    (extendAdjunction i)
  apply (cancel_epi ((extend i).map (freeExteriorProductIso c c' K K').inv)).1
  apply (adj.homEquiv (K ⊗ K') ((freeMarkedDiagramFunctor p).obj (K ⊗ K'))).injective
  have hRHS :
      ((adj.homEquiv (K ⊗ K') ((freeMarkedDiagramFunctor p).obj (K ⊗ K')))
        ((extend i).map (freeExteriorProductIso c c' K K').inv ≫ e1.hom)).hom =
      (λ_ (K ⊗ K').obj).inv ≫ (eId SSet.{u} p ▷ (K ⊗ K').obj) := by
    have he1 : (extend i).map (freeExteriorProductIso c c' K K').inv ≫ e1.hom =
        (extendFreeIso i (c, c')).hom.app (K ⊗ K') := by
      dsimp only [e1, Iso.trans_hom, Functor.mapIso_hom]
      rw [← (extend i).map_comp_assoc, Iso.inv_hom_id, (extend i).map_id, Category.id_comp]
      rfl
    rw [he1]
    have hU := Adjunction.homEquiv_leftAdjointUniq_hom_app adj (freeMarkedDiagramAdjunction p) (K ⊗ K')
    have h2 : ((freeMarkedDiagramAdjunction p).unit.app (K ⊗ K')).hom =
        (λ_ (K ⊗ K').obj).inv ≫ (eId SSet.{u} p ▷ (K ⊗ K').obj) := by
      rw [show (freeMarkedDiagramAdjunction p).unit.app (K ⊗ K') =
        (freeMarkedDiagramAdjunction p).homEquiv _ _ (𝟙 _) from rfl,
        freeMarkedDiagramAdjunction_homEquiv_hom, id_hom, SimplicialPresheafDiagram.component_id]
      exact congrArg ((λ_ (K ⊗ K').obj).inv ≫ ·) (Category.comp_id _)
    exact (congrArg MarkedSSet.Hom.hom hU).trans h2
  apply MarkedSSet.hom_ext
  rw [hRHS, adjComp_homEquiv_apply (freeMarkedDiagramAdjunction (D := SimplicialCategoryProduct.obj C C') (c, c'))
      (extendAdjunction i),
    freeMarkedDiagramAdjunction_homEquiv_hom,
    (extendAdjunction i).homEquiv_naturality_left,
    (extendAdjunction i).homEquiv_naturality_right,
    extendExteriorProductComparison_adj]
  simp only [comp_hom, SimplicialPresheafDiagram.component_comp,
    freeExteriorProductIso_inv_component, restrictExteriorProductIso_inv_component,
    markedRestrict_component]
  have he2_comp :
      SimplicialPresheafDiagram.component e2'.hom.hom (i.obj (c, c')) =
        (SimplicialPresheafDiagram.component ((extendFreeIso φ c).hom.app K).hom (φ.obj c) ⊗ₘ
          SimplicialPresheafDiagram.component ((extendFreeIso φ' c').hom.app K').hom (φ'.obj c')) ≫
        SimplicialPresheafDiagram.component
          (freeExteriorProductIso (φ.obj c) (φ'.obj c') K K').hom.hom (φ.obj c, φ'.obj c') := by
    dsimp only [e2', Iso.trans_hom, Functor.mapIso_hom, exteriorProductLeft, exteriorProductRight]
    simp only [comp_hom, SimplicialPresheafDiagram.component_comp,
      exteriorProductMap_component_hom, id_hom, SimplicialPresheafDiagram.component_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    rfl
  rw [he2_comp, exteriorProductMap_component_hom]
  have hcid :
      (SimplicialPresheafDiagram.component
          ((extendAdjunction φ).unit.app ((freeMarkedDiagramFunctor c).obj K)).hom (c, c').1 ⊗ₘ
        SimplicialPresheafDiagram.component
          ((extendAdjunction φ').unit.app ((freeMarkedDiagramFunctor c').obj K')).hom (c, c').2) ≫
        𝟙 ((((restrict φ).obj ((extend φ).obj ((freeMarkedDiagramFunctor c).obj K))).exteriorProduct
            ((restrict φ').obj ((extend φ').obj ((freeMarkedDiagramFunctor c').obj K')))).diagram.presheaf.value
            (c, c')) =
      (SimplicialPresheafDiagram.component
          ((extendAdjunction φ).unit.app ((freeMarkedDiagramFunctor c).obj K)).hom (c, c').1 ⊗ₘ
        SimplicialPresheafDiagram.component
          ((extendAdjunction φ').unit.app ((freeMarkedDiagramFunctor c').obj K')).hom (c, c').2) :=
    Category.comp_id _
  rw [hcid, tensorHom_comp_tensorHom_assoc,
    freeExteriorProductIso_hom_component]
  have hu1 := extendFreeIso_unit_component φ c K
  have hu2 := extendFreeIso_unit_component φ' c' K'
  simp only [comp_hom, SimplicialPresheafDiagram.component_comp, markedRestrict_component] at hu1 hu2
  exact freeExteriorProduct_unit_eq φ φ' c c' K K' _ _ hu1 hu2

private theorem isColimitOfEvalDesc_action {J : Type*} [Category J]
    {D : J ⥤ MarkedSimplicialPresheafDiagram B} {c : Cocone D}
    (hc : ∀ x : B, IsColimit ((evaluateAt x).mapCocone c)) (s : Cocone D) (x y : B) :
    c.pt.diagram.presheaf.action x y ≫ ((hc x).desc ((evaluateAt x).mapCocone s)).hom =
      (x ⟶[SSet.{u}] y) ◁ ((hc y).desc ((evaluateAt y).mapCocone s)).hom ≫
        s.pt.diagram.presheaf.action x y := by
  let hy : IsColimit ((evaluateAt y ⋙ MarkedSSet.forget).mapCocone c) :=
    isColimitOfPreserves MarkedSSet.forget (hc y)
  let hL : IsColimit (((evaluateAt y ⋙ MarkedSSet.forget) ⋙
      MonoidalCategory.tensorLeft (x ⟶[SSet.{u}] y)).mapCocone c) :=
    isColimitOfPreserves (MonoidalCategory.tensorLeft (x ⟶[SSet.{u}] y)) hy
  apply hL.hom_ext
  intro j
  change (x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component (c.ι.app j).hom y ≫
      c.pt.diagram.presheaf.action x y ≫ ((hc x).desc ((evaluateAt x).mapCocone s)).hom =
    (x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component (c.ι.app j).hom y ≫
      (x ⟶[SSet.{u}] y) ◁ ((hc y).desc ((evaluateAt y).mapCocone s)).hom ≫
        s.pt.diagram.presheaf.action x y
  have hnat_c : (D.obj j).diagram.presheaf.action x y ≫
      SimplicialPresheafDiagram.component (c.ι.app j).hom x =
      (x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component (c.ι.app j).hom y ≫
        c.pt.diagram.presheaf.action x y :=
    (c.ι.app j).hom.action_naturality x y
  rw [← Category.assoc, ← hnat_c, Category.assoc, ← whiskerLeft_comp_assoc]
  have hfac (z : B) :
      SimplicialPresheafDiagram.component (c.ι.app j).hom z ≫
          ((hc z).desc ((evaluateAt z).mapCocone s)).hom =
        SimplicialPresheafDiagram.component (s.ι.app j).hom z :=
    congrArg MarkedSSet.Hom.hom ((hc z).fac ((evaluateAt z).mapCocone s) j)
  rw [hfac x, hfac y]
  exact (s.ι.app j).hom.action_naturality x y

private def isColimitOfEvalDescDiag {J : Type*} [Category J]
    {D : J ⥤ MarkedSimplicialPresheafDiagram B} {c : Cocone D}
    (hc : ∀ x : B, IsColimit ((evaluateAt x).mapCocone c)) (s : Cocone D) :
    c.pt.diagram ⟶ s.pt.diagram :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ ((hc x).desc ((evaluateAt x).mapCocone s)).hom)
    (isColimitOfEvalDesc_action hc s)

private theorem isColimitOfEvalDescDiag_component {J : Type*} [Category J]
    {D : J ⥤ MarkedSimplicialPresheafDiagram B} {c : Cocone D}
    (hc : ∀ x : B, IsColimit ((evaluateAt x).mapCocone c)) (s : Cocone D) (x : B) :
    SimplicialPresheafDiagram.component (isColimitOfEvalDescDiag hc s) x =
      ((hc x).desc ((evaluateAt x).mapCocone s)).hom :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- A cocone in `MarkedSimplicialPresheafDiagram B` whose evaluation at every object is a colimit
in `MarkedSSet` is a colimit cocone. -/
def isColimitOfEval {J : Type*} [Category J]
    {D : J ⥤ MarkedSimplicialPresheafDiagram B} {c : Cocone D}
    (hc : ∀ x : B, IsColimit ((evaluateAt x).mapCocone c)) : IsColimit c where
  desc s := ⟨isColimitOfEvalDescDiag hc s, fun x e he ↦ by
    rw [isColimitOfEvalDescDiag_component]
    exact ((hc x).desc ((evaluateAt x).mapCocone s)).map_mem he⟩
  fac s j := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom, SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheafDiagram.component (c.ι.app j).hom x ≫
      SimplicialPresheafDiagram.component (isColimitOfEvalDescDiag hc s) x = _
    rw [isColimitOfEvalDescDiag_component]
    exact congrArg MarkedSSet.Hom.hom ((hc x).fac ((evaluateAt x).mapCocone s) j)
  uniq s m hm := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    change SimplicialPresheafDiagram.component m.hom x =
      SimplicialPresheafDiagram.component (isColimitOfEvalDescDiag hc s) x
    rw [isColimitOfEvalDescDiag_component]
    exact congrArg MarkedSSet.Hom.hom ((hc x).uniq ((evaluateAt x).mapCocone s) ((evaluateAt x).map m)
      (fun j ↦ congrArg (fun k ↦ (evaluateAt x).map k) (hm j)))

/-- `exteriorProductLeft F'` preserves all small colimits. -/
instance preservesColimitsOfSize_exteriorProductLeft (F' : MarkedSimplicialPresheafDiagram B') :
    PreservesColimitsOfSize.{0, 0} (exteriorProductLeft (B := B) F') where
  preservesColimitsOfShape {J} _ :=
    { preservesColimit := fun {D} ↦
        { preserves := fun {c} hc ↦ ⟨isColimitOfEval (fun x ↦ by
            have h1 : IsColimit ((evaluateAt x.1).mapCocone c) := isColimitOfPreserves (evaluateAt x.1) hc
            have h2 : IsColimit ((MonoidalCategory.tensorRight (F'.value x.2)).mapCocone
                ((evaluateAt x.1).mapCocone c)) :=
              isColimitOfPreserves (MonoidalCategory.tensorRight (F'.value x.2)) h1
            exact h2)⟩ } }

/-- `exteriorProductRight F` preserves all small colimits. -/
instance preservesColimitsOfSize_exteriorProductRight (F : MarkedSimplicialPresheafDiagram B) :
    PreservesColimitsOfSize.{0, 0} (exteriorProductRight (B' := B') F) where
  preservesColimitsOfShape {J} _ :=
    { preservesColimit := fun {D} ↦
        { preserves := fun {c} hc ↦ ⟨isColimitOfEval (fun x ↦ by
            have h1 : IsColimit ((evaluateAt x.2).mapCocone c) := isColimitOfPreserves (evaluateAt x.2) hc
            have h2 : IsColimit ((MonoidalCategory.tensorLeft (F.value x.1)).mapCocone
                ((evaluateAt x.2).mapCocone c)) :=
              isColimitOfPreserves (MonoidalCategory.tensorLeft (F.value x.1)) h1
            exact h2)⟩ } }

/-- `extendExteriorProductComparison` preserves isomorphisms under pushouts in the left variable. -/
theorem isIso_extendExteriorProductComparison_of_isPushout_left (φ : C ⟶ B) (φ' : C' ⟶ B')
    {F₀ F₁ F₂ F : MarkedSimplicialPresheafDiagram C}
    {f : F₀ ⟶ F₁} {g : F₀ ⟶ F₂} {inl : F₁ ⟶ F} {inr : F₂ ⟶ F}
    (hpo : IsPushout f g inl inr) (F' : MarkedSimplicialPresheafDiagram C')
    [IsIso (extendExteriorProductComparison φ φ' F₀ F')]
    [IsIso (extendExteriorProductComparison φ φ' F₁ F')]
    [IsIso (extendExteriorProductComparison φ φ' F₂ F')] :
    IsIso (extendExteriorProductComparison φ φ' F F') := by
  let i := SimplicialCategoryProduct.map φ φ'
  let L : MarkedSimplicialPresheafDiagram C ⥤
      MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B') :=
    F'.exteriorProductLeft ⋙ extend i
  let R : MarkedSimplicialPresheafDiagram C ⥤
      MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B') :=
    extend φ ⋙ ((extend φ').obj F').exteriorProductLeft
  let τ : L ⟶ R :=
    { app := fun X ↦ extendExteriorProductComparison φ φ' X F'
      naturality := fun _ _ m ↦ extendExteriorProductComparison_natural_left φ φ' m F' }
  let : PreservesColimitsOfSize.{0, 0} (extend i) :=
    (extendAdjunction i).leftAdjoint_preservesColimits
  let : PreservesColimitsOfSize.{0, 0} (extend φ) :=
    (extendAdjunction φ).leftAdjoint_preservesColimits
  let : PreservesColimitsOfSize.{0, 0} L :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0} (F'.exteriorProductLeft ⋙ extend i))
  let : PreservesColimitsOfSize.{0, 0} R :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0} (extend φ ⋙ ((extend φ').obj F').exteriorProductLeft))
  have hL : IsPushout (L.map f) (L.map g) (L.map inl) (L.map inr) := hpo.map L
  have hR : IsPushout (R.map f) (R.map g) (R.map inl) (R.map inr) := hpo.map R
  let e : L.obj F ≅ R.obj F :=
    { hom := τ.app F
      inv := hR.desc (inv (τ.app F₁) ≫ L.map inl) (inv (τ.app F₂) ≫ L.map inr) (by
        rw [← Category.assoc, ← Category.assoc]
        have h1 : R.map f ≫ inv (τ.app F₁) = inv (τ.app F₀) ≫ L.map f := by
          rw [IsIso.comp_inv_eq, Category.assoc, τ.naturality f, IsIso.inv_hom_id_assoc]
        have h2 : R.map g ≫ inv (τ.app F₂) = inv (τ.app F₀) ≫ L.map g := by
          rw [IsIso.comp_inv_eq, Category.assoc, τ.naturality g, IsIso.inv_hom_id_assoc]
        rw [h1, h2, Category.assoc, Category.assoc, hL.w])
      hom_inv_id := by
        apply hL.hom_ext
        · rw [Category.comp_id, ← Category.assoc, τ.naturality inl, Category.assoc,
            hR.inl_desc, IsIso.hom_inv_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, τ.naturality inr, Category.assoc,
            hR.inr_desc, IsIso.hom_inv_id_assoc]
      inv_hom_id := by
        apply hR.hom_ext
        · rw [Category.comp_id, ← Category.assoc, hR.inl_desc, Category.assoc,
            τ.naturality inl, IsIso.inv_hom_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, hR.inr_desc, Category.assoc,
            τ.naturality inr, IsIso.inv_hom_id_assoc] }
  exact ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

/-- `extendExteriorProductComparison` preserves isomorphisms under pushouts in the right variable. -/
theorem isIso_extendExteriorProductComparison_of_isPushout_right (φ : C ⟶ B) (φ' : C' ⟶ B')
    (F : MarkedSimplicialPresheafDiagram C)
    {F₀' F₁' F₂' F' : MarkedSimplicialPresheafDiagram C'}
    {f : F₀' ⟶ F₁'} {g : F₀' ⟶ F₂'} {inl : F₁' ⟶ F'} {inr : F₂' ⟶ F'}
    (hpo : IsPushout f g inl inr)
    [IsIso (extendExteriorProductComparison φ φ' F F₀')]
    [IsIso (extendExteriorProductComparison φ φ' F F₁')]
    [IsIso (extendExteriorProductComparison φ φ' F F₂')] :
    IsIso (extendExteriorProductComparison φ φ' F F') := by
  let i := SimplicialCategoryProduct.map φ φ'
  let L : MarkedSimplicialPresheafDiagram C' ⥤
      MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B') :=
    F.exteriorProductRight ⋙ extend i
  let R : MarkedSimplicialPresheafDiagram C' ⥤
      MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B') :=
    extend φ' ⋙ ((extend φ).obj F).exteriorProductRight
  let τ : L ⟶ R :=
    { app := fun X' ↦ extendExteriorProductComparison φ φ' F X'
      naturality := fun _ _ m ↦ extendExteriorProductComparison_natural_right φ φ' F m }
  let : PreservesColimitsOfSize.{0, 0} (extend i) :=
    (extendAdjunction i).leftAdjoint_preservesColimits
  let : PreservesColimitsOfSize.{0, 0} (extend φ') :=
    (extendAdjunction φ').leftAdjoint_preservesColimits
  let : PreservesColimitsOfSize.{0, 0} L :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0} (F.exteriorProductRight ⋙ extend i))
  let : PreservesColimitsOfSize.{0, 0} R :=
    inferInstanceAs (PreservesColimitsOfSize.{0, 0} (extend φ' ⋙ ((extend φ).obj F).exteriorProductRight))
  have hL : IsPushout (L.map f) (L.map g) (L.map inl) (L.map inr) := hpo.map L
  have hR : IsPushout (R.map f) (R.map g) (R.map inl) (R.map inr) := hpo.map R
  let e : L.obj F' ≅ R.obj F' :=
    { hom := τ.app F'
      inv := hR.desc (inv (τ.app F₁') ≫ L.map inl) (inv (τ.app F₂') ≫ L.map inr) (by
        rw [← Category.assoc, ← Category.assoc]
        have h1 : R.map f ≫ inv (τ.app F₁') = inv (τ.app F₀') ≫ L.map f := by
          rw [IsIso.comp_inv_eq, Category.assoc, τ.naturality f, IsIso.inv_hom_id_assoc]
        have h2 : R.map g ≫ inv (τ.app F₂') = inv (τ.app F₀') ≫ L.map g := by
          rw [IsIso.comp_inv_eq, Category.assoc, τ.naturality g, IsIso.inv_hom_id_assoc]
        rw [h1, h2, Category.assoc, Category.assoc, hL.w])
      hom_inv_id := by
        apply hL.hom_ext
        · rw [Category.comp_id, ← Category.assoc, τ.naturality inl, Category.assoc,
            hR.inl_desc, IsIso.hom_inv_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, τ.naturality inr, Category.assoc,
            hR.inr_desc, IsIso.hom_inv_id_assoc]
      inv_hom_id := by
        apply hR.hom_ext
        · rw [Category.comp_id, ← Category.assoc, hR.inl_desc, Category.assoc,
            τ.naturality inl, IsIso.inv_hom_id_assoc]
        · rw [Category.comp_id, ← Category.assoc, hR.inr_desc, Category.assoc,
            τ.naturality inr, IsIso.inv_hom_id_assoc] }
  exact ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

end MarkedSimplicialPresheafDiagram

/-! ### Target-change compatibility of `coherentMarkedStraighteningProductComparison` -/

section TargetChange

variable {S S' : SSet.{u}} {C C' B B' : SmallSimplicialCategory.{u}}

private theorem targetChange_inv_adj_component {T : SSet.{u}} {D₁ D₂ : SmallSimplicialCategory.{u}}
    (ψ : coherentRealization.obj T ⟶ D₁) (i : D₁ ⟶ D₂) (P : MarkedSSetOver T) (x : D₁) :
    SimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _
        ((coherentMarkedStraighteningTargetChange ψ i).inv.app P)).hom x =
      homMap (coneTargetMap ψ i P.hom.hom) (coneTargetMap_old ψ i P.hom.hom x)
        (coneTargetMap_vertex ψ i P.hom.hom) := by
  have h1 : ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _
      ((coherentMarkedStraighteningTargetChange ψ i).inv.app P)).hom =
      targetUnit ψ i (Over.mk P.hom.hom) := by
    change (SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _
      ((coherentStraighteningTargetChange ψ i).symm.app (Over.mk P.hom.hom)).hom = _
    exact ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _).apply_symm_apply _
  rw [h1]
  exact targetUnit_component ψ i (Over.mk P.hom.hom) x

private theorem enrichedFunctor_map_congr {E D : SmallSimplicialCategory.{u}} {F G : E ⟶ D}
    (h : F = G) (x y : E) :
    F.map x y = G.map x y ≫ eqToHom (by cases h; rfl) := by
  cases h; simp

private theorem eqToHom_fst {A₁ A₂ B₁ B₂ : SSet.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂) :
    eqToHom (congrArg₂ (· ⊗ ·) hA hB) ≫ fst A₂ B₂ = fst A₁ B₁ ≫ eqToHom hA := by
  cases hA; cases hB; simp

private theorem eqToHom_snd {A₁ A₂ B₁ B₂ : SSet.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂) :
    eqToHom (congrArg₂ (· ⊗ ·) hA hB) ≫ snd A₂ B₂ = snd A₁ B₁ ≫ eqToHom hB := by
  cases hA; cases hB; simp

private theorem simCatProd_hom_ext {E D₁ D₂ : SmallSimplicialCategory.{u}}
    {f g : E ⟶ SimplicialCategoryProduct.obj D₁ D₂}
    (h1 : f ≫ SimplicialCategoryProduct.π₁ D₁ D₂ = g ≫ SimplicialCategoryProduct.π₁ D₁ D₂)
    (h2 : f ≫ SimplicialCategoryProduct.π₂ D₁ D₂ = g ≫ SimplicialCategoryProduct.π₂ D₁ D₂) :
    f = g := by
  have hobj (x : E) : f.obj x = g.obj x :=
    Prod.ext (congrArg (fun F : E ⟶ D₁ ↦ F.obj x) h1) (congrArg (fun F : E ⟶ D₂ ↦ F.obj x) h2)
  refine EnrichedFunctor.ext SSet.{u} hobj (fun x y ↦ ?_)
  apply CartesianMonoidalCategory.hom_ext
  · have h1m := enrichedFunctor_map_congr h1 x y
    have hl : (f ≫ SimplicialCategoryProduct.π₁ D₁ D₂).map x y = f.map x y ≫ fst _ _ := rfl
    have hr : (g ≫ SimplicialCategoryProduct.π₁ D₁ D₂).map x y = g.map x y ≫ fst _ _ := rfl
    have hA : ((f.obj x).1 ⟶[SSet.{u}] (f.obj y).1) = ((g.obj x).1 ⟶[SSet.{u}] (g.obj y).1) := by
      rw [congrArg Prod.fst (hobj x), congrArg Prod.fst (hobj y)]
    have hB : ((f.obj x).2 ⟶[SSet.{u}] (f.obj y).2) = ((g.obj x).2 ⟶[SSet.{u}] (g.obj y).2) := by
      rw [congrArg Prod.snd (hobj x), congrArg Prod.snd (hobj y)]
    rw [Category.assoc, eqToHom_fst hA hB, ← Category.assoc, ← hl, h1m, hr, Category.assoc]
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
  · have h2m := enrichedFunctor_map_congr h2 x y
    have hl : (f ≫ SimplicialCategoryProduct.π₂ D₁ D₂).map x y = f.map x y ≫ snd _ _ := rfl
    have hr : (g ≫ SimplicialCategoryProduct.π₂ D₁ D₂).map x y = g.map x y ≫ snd _ _ := rfl
    have hA : ((f.obj x).1 ⟶[SSet.{u}] (f.obj y).1) = ((g.obj x).1 ⟶[SSet.{u}] (g.obj y).1) := by
      rw [congrArg Prod.fst (hobj x), congrArg Prod.fst (hobj y)]
    have hB : ((f.obj x).2 ⟶[SSet.{u}] (f.obj y).2) = ((g.obj x).2 ⟶[SSet.{u}] (g.obj y).2) := by
      rw [congrArg Prod.snd (hobj x), congrArg Prod.snd (hobj y)]
    rw [Category.assoc, eqToHom_snd hA hB, ← Category.assoc, ← hl, h2m, hr, Category.assoc]
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Natural isomorphism between marked straightening functors along equal labels. -/
def straighteningLabelEqIso {T : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    {φ₁ φ₂ : coherentRealization.obj T ⟶ D} (h : φ₁ = φ₂) :
    coherentMarkedStraighteningFunctor φ₁ ≅ coherentMarkedStraighteningFunctor φ₂ :=
  eqToIso (congrArg coherentMarkedStraighteningFunctor h)

private def coherentRelativeConeLabelEqIso {T : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    {X : SSet.{u}} (p : X ⟶ T) {φ₁ φ₂ : coherentRealization.obj T ⟶ D} (h : φ₁ = φ₂) :
    coherentRelativeCone p φ₁ ≅ coherentRelativeCone p φ₂ :=
  eqToIso (congrArg (coherentRelativeCone p) h)

private theorem coherentRelativeConeLabelEqIso_inv_inl_assoc {T : SSet.{u}}
    {D E : SmallSimplicialCategory.{u}} {X : SSet.{u}} (p : X ⟶ T)
    {φ₁ φ₂ : coherentRealization.obj T ⟶ D} (h : φ₁ = φ₂)
    (g : coherentRelativeCone p φ₁ ⟶ E) :
    coneFree p φ₂ ≫ (coherentRelativeConeLabelEqIso p h).inv ≫ g =
      coneFree p φ₁ ≫ g := by
  subst h; exact congrArg (coneFree p φ₁ ≫ ·) (Category.id_comp g)

private theorem coherentRelativeConeLabelEqIso_inv_base {T : SSet.{u}}
    {D : SmallSimplicialCategory.{u}} {X : SSet.{u}} (p : X ⟶ T)
    {φ₁ φ₂ : coherentRealization.obj T ⟶ D} (h : φ₁ = φ₂) :
    coherentRelativeConeBase p φ₂ ≫ (coherentRelativeConeLabelEqIso p h).inv =
      coherentRelativeConeBase p φ₁ := by
  subst h; simp [coherentRelativeConeLabelEqIso]

private theorem coherentRelativeConeLabelEqIso_inv_base_assoc {T : SSet.{u}}
    {D E : SmallSimplicialCategory.{u}} {X : SSet.{u}} (p : X ⟶ T)
    {φ₁ φ₂ : coherentRealization.obj T ⟶ D} (h : φ₁ = φ₂)
    (g : coherentRelativeCone p φ₁ ⟶ E) :
    coherentRelativeConeBase p φ₂ ≫ (coherentRelativeConeLabelEqIso p h).inv ≫ g =
      coherentRelativeConeBase p φ₁ ≫ g := by
  subst h; dsimp [coherentRelativeConeLabelEqIso]; rw [Category.id_comp]

private theorem coherentRelativeConeLabelEqIso_inv_apex {T : SSet.{u}}
    {D : SmallSimplicialCategory.{u}} {X : SSet.{u}} (p : X ⟶ T)
    {φ₁ φ₂ : coherentRealization.obj T ⟶ D} (h : φ₁ = φ₂) :
    (coherentRelativeConeLabelEqIso p h).inv.obj (coherentRelativeConeApex p φ₂) =
      coherentRelativeConeApex p φ₁ := by
  subst h; rfl

private theorem straighteningLabelEqIso_inv_component {T : SSet.{u}}
    {D : SmallSimplicialCategory.{u}} {φ₁ φ₂ : coherentRealization.obj T ⟶ D}
    (h : φ₁ = φ₂) (P : MarkedSSetOver T) (y : D) :
    SimplicialPresheafDiagram.component ((straighteningLabelEqIso h).inv.app P).hom y =
      homMap (coherentRelativeConeLabelEqIso P.hom.hom h).inv
        (congrArg (fun k ↦ k.obj y) (coherentRelativeConeLabelEqIso_inv_base P.hom.hom h))
        (coherentRelativeConeLabelEqIso_inv_apex P.hom.hom h) := by
  subst h
  change 𝟙 _ = homMap (𝟙 (coherentRelativeCone P.hom.hom φ₁))
    (a := (coherentRelativeConeBase P.hom.hom φ₁).obj y)
    (b := coherentRelativeConeApex P.hom.hom φ₁) rfl rfl
  simp [homMap]; rfl

set_option maxHeartbeats 400000 in
/-- Target-change compatibility of `coherentMarkedStraighteningProductComparison` along
`φ : C ⟶ B` and `φ' : C' ⟶ B'`. -/
theorem coherentMarkedStraighteningProductComparison_targetChange
    (ψ : coherentRealization.obj S ⟶ C) (ψ' : coherentRealization.obj S' ⟶ C')
    (φ : C ⟶ B) (φ' : C' ⟶ B') (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    let P := (MarkedSSet.exteriorProduct M').obj M
    let i := SimplicialCategoryProduct.map φ φ'
    let hlabel : exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ') = exteriorProductLabel ψ ψ' ≫ i := by
      apply simCatProd_hom_ext
      · simp [exteriorProductLabel, i, SimplicialCategoryProduct.map, Category.assoc]
      · simp [exteriorProductLabel, i, SimplicialCategoryProduct.map, Category.assoc]
    (MarkedSimplicialPresheafDiagram.extend i).map
        (coherentMarkedStraighteningProductComparison ψ ψ' M M') ≫
      MarkedSimplicialPresheafDiagram.extendExteriorProductComparison φ φ'
        ((coherentMarkedStraighteningFunctor ψ).obj M)
        ((coherentMarkedStraighteningFunctor ψ').obj M') ≫
      MarkedSimplicialPresheafDiagram.exteriorProductMap
        ((coherentMarkedStraighteningTargetChange ψ φ).inv.app M)
        ((coherentMarkedStraighteningTargetChange ψ' φ').inv.app M') =
    (coherentMarkedStraighteningTargetChange (exteriorProductLabel ψ ψ') i).inv.app P ≫
      (straighteningLabelEqIso hlabel).inv.app P ≫
      coherentMarkedStraighteningProductComparison (ψ ≫ φ) (ψ' ≫ φ') M M' := by
  intro P i hlabel
  let adj := MarkedSimplicialPresheafDiagram.extendAdjunction i
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    adj.homEquiv_naturality_right, (MarkedSimplicialPresheafDiagram.restrict i).map_comp,
    MarkedSimplicialPresheafDiagram.extendExteriorProductComparison_adj]
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  simp only [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.markedRestrict_component,
    MarkedSimplicialPresheafDiagram.restrictExteriorProductIso_inv_component]
  change SimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison ψ ψ' M M').hom x ≫
    (SimplicialPresheafDiagram.component
      (MarkedSimplicialPresheafDiagram.exteriorProductMap
        ((MarkedSimplicialPresheafDiagram.extendAdjunction φ).unit.app
          ((coherentMarkedStraighteningFunctor ψ).obj M))
        ((MarkedSimplicialPresheafDiagram.extendAdjunction φ').unit.app
          ((coherentMarkedStraighteningFunctor ψ').obj M'))).hom x ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · -- First coordinate
    have hL_fst :
        SimplicialPresheafDiagram.component
          (MarkedSimplicialPresheafDiagram.exteriorProductMap
            ((MarkedSimplicialPresheafDiagram.extendAdjunction φ).unit.app _)
            ((MarkedSimplicialPresheafDiagram.extendAdjunction φ').unit.app _)).hom x ≫
        SimplicialPresheafDiagram.component
          (MarkedSimplicialPresheafDiagram.exteriorProductMap
            ((coherentMarkedStraighteningTargetChange ψ φ).inv.app M)
            ((coherentMarkedStraighteningTargetChange ψ' φ').inv.app M')).hom (i.obj x) ≫
        fst _ _ =
        fst _ _ ≫ SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.extendAdjunction φ).homEquiv _ _
            ((coherentMarkedStraighteningTargetChange ψ φ).inv.app M)).hom x.1 := by
      rw [MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
        MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
        tensorHom_fst, ← Category.assoc]
      refine (congrArg (· ≫ _) (tensorHom_fst _ _)).trans ?_
      rw [Category.assoc]
      congr 1
    rw [Category.assoc, Category.assoc, hL_fst, ← Category.assoc]
    dsimp only [Functor.id_obj, unop_op]
    unfold coherentMarkedStraighteningProductComparison
    rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst_hom,
      Category.assoc, Category.assoc,
      MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst_hom,
      straighteningProdFirstCoord_component_eq_homMap,
      straighteningProdFirstCoord_component_eq_homMap,
      targetChange_inv_adj_component ψ φ M x.1,
      targetChange_inv_adj_component (exteriorProductLabel ψ ψ') i P x,
      straighteningLabelEqIso_inv_component hlabel P (i.obj x)]
    have w1 : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel ψ ψ' ≫ SimplicialCategoryProduct.π₁ C C' =
        coherentRealization.map (fst M.left.obj M'.left.obj) ≫
          coherentRealization.map M.hom.hom ≫ ψ := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (fst M.left.obj M'.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ ψ) (tensorHom_fst _ _)
    have w2 : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ') ≫ SimplicialCategoryProduct.π₁ B B' =
        coherentRealization.map (fst M.left.obj M'.left.obj) ≫
          coherentRealization.map M.hom.hom ≫ (ψ ≫ φ) := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (fst M.left.obj M'.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ (ψ ≫ φ)) (tensorHom_fst _ _)
    have hcone :
        generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel ψ ψ') ψ
          (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ C C') w1 ≫
        coneTargetMap ψ φ M.hom.hom =
        coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom ≫
        (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ ≫ φ)
          (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w2 := by
      apply pushout.hom_ext
      · change (pushout.inl _ _ ≫ generalConeMor _ _ _ _ _ _ w1) ≫ coneTargetMap ψ φ M.hom.hom =
          (pushout.inl _ _ ≫ coneTargetMap _ i P.hom.hom) ≫
            (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫ generalConeMor _ _ _ _ _ _ w2
        rw [generalConeMor_inl, Category.assoc, coneTargetMap_free, coneTargetMap_free,
          coherentRelativeConeLabelEqIso_inv_inl_assoc, generalConeMor_inl]
      · change (coherentRelativeConeBase _ _ ≫ generalConeMor _ _ _ _ _ _ w1) ≫
            coneTargetMap ψ φ M.hom.hom =
          (coherentRelativeConeBase _ _ ≫ coneTargetMap _ i P.hom.hom) ≫
            (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫ generalConeMor _ _ _ _ _ _ w2
        rw [generalConeMor_base, Category.assoc, coneTargetMap_base, coneTargetMap_base,
          Category.assoc, coherentRelativeConeLabelEqIso_inv_base_assoc, generalConeMor_base,
          ← Category.assoc, ← Category.assoc]
        rfl
    have h1 := congrArg (fun k ↦ k.obj x) (coneTargetMap_base (exteriorProductLabel ψ ψ') i P.hom.hom)
    have h2 := congrArg (fun k ↦ k.obj (i.obj x)) (coherentRelativeConeLabelEqIso_inv_base P.hom.hom hlabel)
    have h3 := congrArg (fun k ↦ k.obj (i.obj x)) (generalConeMor_base _ _ _ _ _ _ w2)
    have hbase2 : ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ ≫ φ)
          (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w2).obj
        ((coherentRelativeConeBase P.hom.hom (exteriorProductLabel ψ ψ' ≫ i)).obj (i.obj x)) =
        (coherentRelativeConeBase M.hom.hom (ψ ≫ φ)).obj (φ.obj x.1) :=
      (congrArg (generalConeMor _ _ _ _ _ _ w2).obj h2).trans h3
    have hapex2 : ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ ≫ φ)
          (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w2).obj
        (coherentRelativeConeApex P.hom.hom (exteriorProductLabel ψ ψ' ≫ i)) =
        coherentRelativeConeApex M.hom.hom (ψ ≫ φ) :=
      (congrArg (generalConeMor _ _ _ _ _ _ w2).obj
        (coherentRelativeConeLabelEqIso_inv_apex P.hom.hom hlabel)).trans
        (generalConeMor_apex _ _ _ _ _ _ w2)
    have hbaseR : (coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom ≫
        (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ ≫ φ)
          (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w2).obj
        ((coherentRelativeConeBase P.hom.hom (exteriorProductLabel ψ ψ')).obj x) =
        (coherentRelativeConeBase M.hom.hom (ψ ≫ φ)).obj (φ.obj x.1) :=
      (congrArg ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor _ _ _ _ _ _ w2).obj h1).trans hbase2
    have hapexR : (coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom ≫
        (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ ≫ φ)
          (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w2).obj
        (coherentRelativeConeApex P.hom.hom (exteriorProductLabel ψ ψ')) =
        coherentRelativeConeApex M.hom.hom (ψ ≫ φ) :=
      (congrArg ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor _ _ _ _ _ _ w2).obj
        (coneTargetMap_vertex (exteriorProductLabel ψ ψ') i P.hom.hom)).trans hapex2
    have hl := homMap_comp hcone
      (congrArg (fun k ↦ k.obj x) (generalConeMor_base _ _ _ _ _ _ w1))
      (generalConeMor_apex _ _ _ _ _ _ w1)
      (coneTargetMap_old ψ φ M.hom.hom x.1)
      (coneTargetMap_vertex ψ φ M.hom.hom)
      hbaseR hapexR
    have hr1 := homMap_comp (F := (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv)
      (G := generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ ≫ φ)
        (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w2) rfl
      h2 (coherentRelativeConeLabelEqIso_inv_apex P.hom.hom hlabel)
      h3 (generalConeMor_apex _ _ _ _ _ _ w2)
      hbase2 hapex2
    have hr2 := homMap_comp (F := coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom) rfl
      (coneTargetMap_old (exteriorProductLabel ψ ψ') i P.hom.hom x)
      (coneTargetMap_vertex (exteriorProductLabel ψ ψ') i P.hom.hom)
      hbase2 hapex2 hbaseR hapexR
    exact hl.trans (hr2.symm.trans (congrArg (_ ≫ ·) hr1.symm))
  · -- Second coordinate
    have hL_snd :
        SimplicialPresheafDiagram.component
          (MarkedSimplicialPresheafDiagram.exteriorProductMap
            ((MarkedSimplicialPresheafDiagram.extendAdjunction φ).unit.app _)
            ((MarkedSimplicialPresheafDiagram.extendAdjunction φ').unit.app _)).hom x ≫
        SimplicialPresheafDiagram.component
          (MarkedSimplicialPresheafDiagram.exteriorProductMap
            ((coherentMarkedStraighteningTargetChange ψ φ).inv.app M)
            ((coherentMarkedStraighteningTargetChange ψ' φ').inv.app M')).hom (i.obj x) ≫
        snd _ _ =
        snd _ _ ≫ SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.extendAdjunction φ').homEquiv _ _
            ((coherentMarkedStraighteningTargetChange ψ' φ').inv.app M')).hom x.2 := by
      rw [MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
        MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
        tensorHom_snd, ← Category.assoc]
      refine (congrArg (· ≫ _) (tensorHom_snd _ _)).trans ?_
      rw [Category.assoc]
      congr 1
    rw [Category.assoc, Category.assoc, hL_snd, ← Category.assoc]
    dsimp only [Functor.id_obj, unop_op]
    unfold coherentMarkedStraighteningProductComparison
    rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd_hom,
      Category.assoc, Category.assoc,
      MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd_hom,
      straighteningProdSecondCoord_component_eq_homMap,
      straighteningProdSecondCoord_component_eq_homMap,
      targetChange_inv_adj_component ψ' φ' M' x.2,
      targetChange_inv_adj_component (exteriorProductLabel ψ ψ') i P x,
      straighteningLabelEqIso_inv_component hlabel P (i.obj x)]
    have w1 : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel ψ ψ' ≫ SimplicialCategoryProduct.π₂ C C' =
        coherentRealization.map (snd M.left.obj M'.left.obj) ≫
          coherentRealization.map M'.hom.hom ≫ ψ' := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (snd M.left.obj M'.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ ψ') (tensorHom_snd _ _)
    have w2 : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ') ≫ SimplicialCategoryProduct.π₂ B B' =
        coherentRealization.map (snd M.left.obj M'.left.obj) ≫
          coherentRealization.map M'.hom.hom ≫ (ψ' ≫ φ') := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (snd M.left.obj M'.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ (ψ' ≫ φ')) (tensorHom_snd _ _)
    have hcone :
        generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel ψ ψ') ψ'
          (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ C C') w1 ≫
        coneTargetMap ψ' φ' M'.hom.hom =
        coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom ≫
        (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ' ≫ φ')
          (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w2 := by
      apply pushout.hom_ext
      · change (pushout.inl _ _ ≫ generalConeMor _ _ _ _ _ _ w1) ≫ coneTargetMap ψ' φ' M'.hom.hom =
          (pushout.inl _ _ ≫ coneTargetMap _ i P.hom.hom) ≫
            (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫ generalConeMor _ _ _ _ _ _ w2
        rw [generalConeMor_inl, Category.assoc, coneTargetMap_free, coneTargetMap_free,
          coherentRelativeConeLabelEqIso_inv_inl_assoc, generalConeMor_inl]
      · change (coherentRelativeConeBase _ _ ≫ generalConeMor _ _ _ _ _ _ w1) ≫
            coneTargetMap ψ' φ' M'.hom.hom =
          (coherentRelativeConeBase _ _ ≫ coneTargetMap _ i P.hom.hom) ≫
            (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫ generalConeMor _ _ _ _ _ _ w2
        rw [generalConeMor_base, Category.assoc, coneTargetMap_base, coneTargetMap_base,
          Category.assoc, coherentRelativeConeLabelEqIso_inv_base_assoc, generalConeMor_base,
          ← Category.assoc, ← Category.assoc]
        rfl
    have h1 := congrArg (fun k ↦ k.obj x) (coneTargetMap_base (exteriorProductLabel ψ ψ') i P.hom.hom)
    have h2 := congrArg (fun k ↦ k.obj (i.obj x)) (coherentRelativeConeLabelEqIso_inv_base P.hom.hom hlabel)
    have h3 := congrArg (fun k ↦ k.obj (i.obj x)) (generalConeMor_base _ _ _ _ _ _ w2)
    have hbase2 : ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ' ≫ φ')
          (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w2).obj
        ((coherentRelativeConeBase P.hom.hom (exteriorProductLabel ψ ψ' ≫ i)).obj (i.obj x)) =
        (coherentRelativeConeBase M'.hom.hom (ψ' ≫ φ')).obj (φ'.obj x.2) :=
      (congrArg (generalConeMor _ _ _ _ _ _ w2).obj h2).trans h3
    have hapex2 : ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ' ≫ φ')
          (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w2).obj
        (coherentRelativeConeApex P.hom.hom (exteriorProductLabel ψ ψ' ≫ i)) =
        coherentRelativeConeApex M'.hom.hom (ψ' ≫ φ') :=
      (congrArg (generalConeMor _ _ _ _ _ _ w2).obj
        (coherentRelativeConeLabelEqIso_inv_apex P.hom.hom hlabel)).trans
        (generalConeMor_apex _ _ _ _ _ _ w2)
    have hbaseR : (coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom ≫
        (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ' ≫ φ')
          (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w2).obj
        ((coherentRelativeConeBase P.hom.hom (exteriorProductLabel ψ ψ')).obj x) =
        (coherentRelativeConeBase M'.hom.hom (ψ' ≫ φ')).obj (φ'.obj x.2) :=
      (congrArg ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor _ _ _ _ _ _ w2).obj h1).trans hbase2
    have hapexR : (coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom ≫
        (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ' ≫ φ')
          (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w2).obj
        (coherentRelativeConeApex P.hom.hom (exteriorProductLabel ψ ψ')) =
        coherentRelativeConeApex M'.hom.hom (ψ' ≫ φ') :=
      (congrArg ((coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv ≫
        generalConeMor _ _ _ _ _ _ w2).obj
        (coneTargetMap_vertex (exteriorProductLabel ψ ψ') i P.hom.hom)).trans hapex2
    have hl := homMap_comp hcone
      (congrArg (fun k ↦ k.obj x) (generalConeMor_base _ _ _ _ _ _ w1))
      (generalConeMor_apex _ _ _ _ _ _ w1)
      (coneTargetMap_old ψ' φ' M'.hom.hom x.2)
      (coneTargetMap_vertex ψ' φ' M'.hom.hom)
      hbaseR hapexR
    have hr1 := homMap_comp (F := (coherentRelativeConeLabelEqIso P.hom.hom hlabel).inv)
      (G := generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel (ψ ≫ φ) (ψ' ≫ φ')) (ψ' ≫ φ')
        (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w2) rfl
      h2 (coherentRelativeConeLabelEqIso_inv_apex P.hom.hom hlabel)
      h3 (generalConeMor_apex _ _ _ _ _ _ w2)
      hbase2 hapex2
    have hr2 := homMap_comp (F := coneTargetMap (exteriorProductLabel ψ ψ') i P.hom.hom) rfl
      (coneTargetMap_old (exteriorProductLabel ψ ψ') i P.hom.hom x)
      (coneTargetMap_vertex (exteriorProductLabel ψ ψ') i P.hom.hom)
      hbase2 hapex2 hbaseR hapexR
    exact hl.trans (hr2.symm.trans (congrArg (_ ≫ ·) hr1.symm))

end TargetChange

/-! ### Cosieve vanishing for marked straightening -/

section CosieveInvariance

open SimplicialPresheaf.Correspondence

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

private def mapIsInitial {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [PreservesColimitsOfShape (Discrete PEmpty.{1}) F] {X : C} (h : IsInitial X) :
    IsInitial (F.obj X) :=
  IsInitial.ofUniqueHom
    (fun Y ↦ (isColimitOfPreserves F h).desc { pt := Y, ι := { app := fun j ↦ j.as.elim } })
    (fun Y m ↦ (isColimitOfPreserves F h).uniq { pt := Y, ι := { app := fun j ↦ j.as.elim } } m
      (fun j ↦ j.as.elim))

private theorem isEmpty_of_isInitial_sset {X : SSet.{u}} (hinit : IsInitial X) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj n) :=
  ⟨fun x ↦ ((hinit.to (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).app n x).property⟩

/-- When `M.value w` is terminal in `MarkedSSet`, its underlying simplicial set is terminal. -/
private def isTerminal_obj_of_isTerminal_marked {X : MarkedSSet.{u}} (hX : IsTerminal X) :
    IsTerminal X.obj :=
  IsTerminal.ofUniqueHom
    (fun A ↦ (hX.from (MarkedSSet.flat.obj A)).hom)
    (fun A f ↦ by
      have := hX.hom_ext ((MarkedSSet.flatHomEquiv A X).symm f) (hX.from (MarkedSSet.flat.obj A))
      exact congrArg MarkedSSet.Hom.hom this)

/-- For a flat marked simplicial set over `S`, morphisms out of its marked straightening
coincide with morphisms out of its underlying simplicial straightening. -/
private def flatStraighteningHomEquiv (φ : coherentRealization.obj S ⟶ B)
    {X : SSet.{u}} (p : X ⟶ S) (R : MarkedSimplicialPresheafDiagram B) :
    ((coherentMarkedStraighteningFunctor φ).obj (MarkedSSetOver.mk (MarkedSSet.flat.obj X) p) ⟶ R) ≃
      ((coherentStraighteningFunctor φ).obj (Over.mk p) ⟶ R.diagram) where
  toFun f := f.hom
  invFun a := markedStraighteningLift φ (MarkedSSetOver.mk (MarkedSSet.flat.obj X) p) R a (by
    intro f hf
    obtain ⟨v, rfl⟩ := hf
    exact degenerateJoinedEdge_map_mem φ (MarkedSSetOver.mk (MarkedSSet.flat.obj X) p) R a v)
  left_inv f := MarkedSimplicialPresheafDiagram.Hom.ext rfl
  right_inv _ := rfl

private theorem isIso_coherentMarkedStraightening_boundary_zero_component
    (φ : coherentRealization.obj S ⟶ B) (u : B) (α : (Δ[0] : SSet.{u}) ⟶ S)
    (hinit : IsInitial (u ⟶[SSet.{u}] straighteningLabel α φ (stdSimplex.obj₀Equiv.symm 0))) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map
        (MarkedSSet.sliceCell (MarkedSSet.flat.map (SSet.boundary 0).ι) α)) u) := by
  let w := straighteningLabel α φ (stdSimplex.obj₀Equiv.symm 0)
  have hDom : IsInitial ((MarkedSimplicialPresheafDiagram.evaluateAt u).obj
      ((coherentMarkedStraighteningFunctor φ).obj
        (MarkedSSetOver.mk (MarkedSSet.flat.obj (∂Δ[0] : SSet.{u})) ((SSet.boundary 0).ι ≫ α)))) := by
    let h0 : IsInitial (∂Δ[0] : SSet.{u}) := LeanFormalizations.CompleteSegalSpaces.initialBoundaryZero
    have hFlat : IsInitial (MarkedSSet.flat.obj (∂Δ[0] : SSet.{u})) :=
      IsInitial.ofUniqueHom
        (fun Y ↦ (MarkedSSet.flatHomEquiv _ Y).symm (h0.to Y.obj))
        (fun Y m ↦ MarkedSSet.hom_ext (h0.hom_ext _ _))
    have hOver : IsInitial (MarkedSSetOver.mk (MarkedSSet.flat.obj (∂Δ[0] : SSet.{u}))
        ((SSet.boundary 0).ι ≫ α)) :=
      IsInitial.ofUniqueHom
        (fun Y ↦ Over.homMk (hFlat.to Y.left) (hFlat.hom_ext _ _))
        (fun Y m ↦ Over.OverMorphism.ext (hFlat.hom_ext _ _))
    let : PreservesColimitsOfSize.{0, 0}
        (coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt u) :=
      inferInstanceAs (PreservesColimitsOfSize.{0, 0}
        (coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt u))
    exact mapIsInitial
      (coherentMarkedStraighteningFunctor φ ⋙ MarkedSimplicialPresheafDiagram.evaluateAt u) hOver
  have hCod : IsInitial ((MarkedSimplicialPresheafDiagram.evaluateAt u).obj
      ((coherentMarkedStraighteningFunctor φ).obj
        (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) α))) := by
    let e := coherentMarkedStraighteningPointIso φ α
    have hFree : IsInitial (((freeMarkedDiagramFunctor w).obj
        MarkedSimplicialPresheafDiagram.flatPoint).value u) := by
      have hT : IsInitial ((u ⟶[SSet.{u}] w) ⊗ (Δ[0] : SSet.{u})) :=
        mapIsInitial (MonoidalCategory.tensorRight (Δ[0] : SSet.{u})) hinit
      refine IsInitial.ofUniqueHom
        (fun Y ↦ ⟨hT.to Y.obj, fun {e'} _ ↦
          ((isEmpty_of_isInitial_sset hinit (op ⦋1⦌)).false (SSet.yonedaEquiv (e' ≫ fst _ _))).elim⟩)
        (fun Y m ↦ MarkedSSet.hom_ext (hT.hom_ext _ _))
    have hw : w = (coherentRealization.map α ≫ φ).obj straighteningPointObject := by
      dsimp only [w, straighteningLabel, straighteningPointObject]
      have h0 : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
      change φ.obj (vertex coherentRealization coherentRealizationObjectsIso
        (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
        φ.obj ((coherentRealization.map α).obj
          (vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv (𝟙 _))))
      rw [h0]
      exact congrArg φ.obj (vertex_map coherentRealization coherentRealizationObjectsIso α _).symm
    exact (IsInitial.ofIso hFree ((MarkedSimplicialPresheafDiagram.evaluateAt u).mapIso
      (eqToIso (congrArg (fun t ↦ (freeMarkedDiagramFunctor t).obj
        MarkedSimplicialPresheafDiagram.flatPoint) hw) ≪≫ e.symm)))
  have hIso : IsIso (hDom.to _) :=
    ⟨⟨hCod.to _, hDom.hom_ext _ _, hCod.hom_ext _ _⟩⟩
  have hEq : MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map
        (MarkedSSet.sliceCell (MarkedSSet.flat.map (SSet.boundary 0).ι) α)) u = hDom.to _ :=
    hDom.hom_ext _ _
  rw [hEq]
  exact hIso

set_option maxHeartbeats 400000 in
private theorem isIso_coherentMarkedStraightening_boundary_succ_component
    (φ : coherentRealization.obj S ⟶ B) (u : B) (n : ℕ) (α : (Δ[n + 1] : SSet.{u}) ⟶ S)
    (hinit : IsInitial (u ⟶[SSet.{u}] straighteningLabel α φ (stdSimplex.obj₀Equiv.symm 0))) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map
        (MarkedSSet.sliceCell (MarkedSSet.flat.map (SSet.boundary (n + 1)).ι) α)) u) := by
  let w := straighteningLabel α φ (stdSimplex.obj₀Equiv.symm 0)
  let j := MarkedSSet.sliceCell (MarkedSSet.flat.map (SSet.boundary (n + 1)).ι) α
  let b := (SSet.boundary (n + 1)).ι
  apply MarkedSimplicialPresheafDiagram.isIso_component_of_bijective_of_isTerminal_value hinit
  intro R hTermM
  have hTermS : IsTerminal (R.diagram.presheaf.value w) :=
    isTerminal_obj_of_isTerminal_marked hTermM
  -- Reduce to bijection on underlying simplicial straightening maps into `R.diagram`,
  -- then to `coherentStraighteningMarkedMaps` (simplicial functors out of the relative cone)!
  let eDom := (flatStraighteningHomEquiv φ (b ≫ α) R).trans
    (coherentStraighteningMarkedEquiv (b ≫ α) φ R.diagram.presheaf).symm
  let eCod := (flatStraighteningHomEquiv φ α R).trans
    (coherentStraighteningMarkedEquiv α φ R.diagram.presheaf).symm
  let coneMap : coherentRelativeCone (b ≫ α) φ ⟶ coherentRelativeCone α φ :=
    coherentRelativeConeMap b rfl φ
  let preCone : coherentStraighteningMarkedMaps α φ R.diagram.presheaf →
      coherentStraighteningMarkedMaps (b ≫ α) φ R.diagram.presheaf :=
    fun F ↦ ⟨coneMap ≫ F.val,
      by rw [← Category.assoc, coherentRelativeConeMap_base, F.property.1],
      by change F.val.obj (coneMap.obj _) = _; rw [coherentRelativeConeMap_apex, F.property.2]⟩
  have hcomm : ∀ g : (coherentMarkedStraighteningFunctor φ).obj
        (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[n + 1] : SSet.{u})) α) ⟶ R,
      eDom ((coherentMarkedStraighteningFunctor φ).map j ≫ g) = preCone (eCod g) := by
    intro g
    apply (coherentStraighteningMarkedEquiv (b ≫ α) φ R.diagram.presheaf).injective
    dsimp only [eDom]
    rw [Equiv.trans_apply]
    change (coherentStraighteningMarkedEquiv (b ≫ α) φ R.diagram.presheaf)
      ((coherentStraighteningMarkedEquiv (b ≫ α) φ R.diagram.presheaf).symm
        (((coherentMarkedStraighteningFunctor φ).map j ≫ g).hom)) = _
    rw [Equiv.apply_symm_apply]
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component
      (((coherentStraighteningFunctor φ).map (Over.homMk b rfl : Over.mk (b ≫ α) ⟶ Over.mk α)) ≫ g.hom) x = _
    rw [SimplicialPresheafDiagram.component_comp, coherentStraighteningFunctor_map_component]
    have hg : SimplicialPresheafDiagram.component g.hom x =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningMarkedEquiv α φ R.diagram.presheaf) (eCod g)) x := by
      dsimp only [eCod]
      rw [Equiv.trans_apply]
      change SimplicialPresheafDiagram.component g.hom x =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningMarkedEquiv α φ R.diagram.presheaf)
            ((coherentStraighteningMarkedEquiv α φ R.diagram.presheaf).symm g.hom)) x
      rw [Equiv.apply_symm_apply]
    rw [hg]
    exact homMap_comp (F := coneMap) (G := (eCod g).val) rfl
      (congrArg (fun k : B ⟶ coherentRelativeCone α φ ↦ k.obj x) (coherentRelativeConeMap_base b rfl φ))
      (coherentRelativeConeMap_apex φ b rfl)
      (congrArg (fun k : B ⟶ asSCat R.diagram.presheaf ↦ k.obj x) (eCod g).property.1)
      (eCod g).property.2
      (congrArg (fun k : B ⟶ asSCat R.diagram.presheaf ↦ k.obj x)
        (by rw [← Category.assoc, coherentRelativeConeMap_base, (eCod g).property.1] :
          coherentRelativeConeBase (b ≫ α) φ ≫ (coneMap ≫ (eCod g).val) = inclusion R.diagram.presheaf))
      (by change (eCod g).val.obj (coneMap.obj _) = _; rw [coherentRelativeConeMap_apex, (eCod g).property.2])
  suffices hpre : Function.Bijective preCone by
    have hEq : (fun g ↦ (coherentMarkedStraighteningFunctor φ).map j ≫ g) =
        eDom.symm ∘ preCone ∘ eCod := by
      funext g
      exact eDom.injective ((hcomm g).trans (eDom.apply_symm_apply _).symm)
    rw [hEq]
    exact eDom.symm.bijective.comp (hpre.comp eCod.bijective)
  -- Pushout presentation of `coneMap` via `suffixPointJoinBoundary_isPushout n` and
  -- `CoherentBoundaryAttachment.isPushout_realizedBoundaryHomAttachment (n + 1)`!
  let : PreservesColimitsOfSize.{0, 0} coherentRealization.{u} :=
    coherentRealizationAdjunction.leftAdjoint_preservesColimits
  let poJoin : IsPushout
      (coherentRealization.map (simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) (Δ[0] : SSet.{u})))
      (coherentRealization.map b)
      (coherentRealization.map (suffixPointJoinBoundaryToBoundary n))
      (coherentRealization.map (suffixPointJoinBaseToBoundary n)) :=
    (suffixPointJoinBoundary_isPushout.{u} n).map coherentRealization
  let poBase : IsPushout
      (coherentRealization.map (simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) (Δ[0] : SSet.{u})))
      (coherentRealization.map (b ≫ α) ≫ φ)
      (pushout.inl _ _) (pushout.inr _ _) :=
    IsPushout.of_hasPushout _ _
  -- Realize `Δ[n+1] ⋆ Δ[0] ≅ Δ[n+2]` and glue along `∂Δ[n+2]`!
  let eJoin : coherentRealization.obj (simplicialJoin (Δ[n + 1] : SSet.{u}) (Δ[0] : SSet.{u})) ≅
      coherentRealization.obj (Δ[n + 2] : SSet.{u}) :=
    coherentRealization.mapIso (simplicialJoinStdIso (n + 1) 0)
  let bdyToCone : coherentRealization.obj (∂Δ[n + 2] : SSet.{u}) ⟶
      coherentRelativeCone (b ≫ α) φ :=
    poJoin.desc (pushout.inl _ _)
      (coherentRealization.map α ≫ φ ≫ coherentRelativeConeBase (b ≫ α) φ)
      (by
        rw [← Category.assoc, ← Category.assoc, ← coherentRealization.map_comp]
        exact poBase.w)
  have hbdyToCone_comp : bdyToCone ≫ coneMap =
      RealizedCoherentBoundary.inclusion.{u} (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _ := by
    apply poJoin.hom_ext
    · rw [← Category.assoc, poJoin.inl_desc, coherentRelativeConeMap_coneLeg,
        ← Category.assoc, ← Category.assoc, ← coherentRealization.map_comp]
      change coherentRealization.map (simplicialJoinBifunctor.map (b ×ₘ 𝟙 Δ[0])) ≫ pushout.inl _ _ =
        (coherentRealization.map (suffixPointJoinBoundaryToBoundary n ≫ (SSet.boundary (n + 2)).ι) ≫
          eJoin.inv) ≫ pushout.inl _ _
      rw [suffixPointJoinBoundaryToBoundary_ι, coherentRealization.map_comp, Category.assoc]
      change _ = (coherentRealization.map _ ≫ eJoin.hom ≫ eJoin.inv) ≫ pushout.inl _ _
      rw [eJoin.hom_inv_id, Category.comp_id]
      rfl
    · rw [← Category.assoc, poJoin.inr_desc, Category.assoc, Category.assoc,
        coherentRelativeConeMap_base, ← Category.assoc, ← Category.assoc,
        ← coherentRealization.map_comp]
      change coherentRealization.map α ≫ φ ≫ coherentRelativeConeBase α φ =
        (coherentRealization.map (suffixPointJoinBaseToBoundary n ≫ (SSet.boundary (n + 2)).ι) ≫
          eJoin.inv) ≫ pushout.inl _ _
      rw [suffixPointJoinBaseToBoundary_ι, ← suffixPointJoinStdIso_base,
        coherentRealization.map_comp, Category.assoc]
      change _ = (coherentRealization.map (simplicialJoinInl (Δ[n + 1] : SSet.{u}) Δ[0]) ≫
        eJoin.hom ≫ eJoin.inv) ≫ pushout.inl _ _
      rw [eJoin.hom_inv_id, Category.comp_id]
      exact (pushout.condition (f := coherentRealization.map (simplicialJoinInl (Δ[n + 1] : SSet.{u}) Δ[0]))
        (g := coherentRealization.map α ≫ φ)).symm
  -- The square `(RealizedCoherentBoundary.inclusion (n+1), bdyToCone, eJoin.inv ≫ pushout.inl, coneMap)`
  -- is a pushout!
  have hpoCone : IsPushout (RealizedCoherentBoundary.inclusion.{u} (n + 1)) bdyToCone
      (eJoin.inv ≫ pushout.inl _ _) coneMap := by
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hbdyToCone_comp.symm
      (fun s ↦ pushout.desc (eJoin.hom ≫ s.inl)
        (coherentRelativeConeBase (b ≫ α) φ ≫ s.inr) (by
          have h1 : coherentRealization.map (simplicialJoinInl (Δ[n + 1] : SSet.{u}) Δ[0]) ≫
              eJoin.hom =
              coherentRealization.map (suffixPointJoinBaseToBoundary n) ≫
                RealizedCoherentBoundary.inclusion (n + 1) := by
            change coherentRealization.map (simplicialJoinInl (Δ[n + 1] : SSet.{u}) Δ[0]) ≫
              coherentRealization.map (simplicialJoinStdIso (n + 1) 0).hom =
              coherentRealization.map (suffixPointJoinBaseToBoundary n) ≫
                coherentRealization.map (SSet.boundary (n + 2)).ι
            rw [← coherentRealization.map_comp, ← coherentRealization.map_comp]
            apply congrArg coherentRealization.map
            rw [suffixPointJoinBaseToBoundary_ι]
            exact suffixPointJoinStdIso_base (n + 1)
          rw [← Category.assoc, h1, Category.assoc, s.condition, ← Category.assoc,
            poJoin.inr_desc, Category.assoc, Category.assoc, Category.assoc]))
      (fun s ↦ by
        rw [Category.assoc, pushout.inl_desc, Iso.inv_hom_id_assoc])
      (fun s ↦ by
        apply pushout.hom_ext
        · rw [← Category.assoc, coherentRelativeConeMap_coneLeg, Category.assoc, pushout.inl_desc,
            ← Category.assoc]
          have h1 : coherentRealization.map (simplicialJoinBifunctor.map (b ×ₘ 𝟙 Δ[0])) ≫
              eJoin.hom =
              coherentRealization.map (suffixPointJoinBoundaryToBoundary n) ≫
                RealizedCoherentBoundary.inclusion (n + 1) := by
            change coherentRealization.map
                (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (b ×ₘ 𝟙 Δ[0])) ≫
              coherentRealization.map (simplicialJoinStdIso (n + 1) 0).hom =
              coherentRealization.map (suffixPointJoinBoundaryToBoundary n) ≫
                coherentRealization.map (SSet.boundary (n + 2)).ι
            rw [← coherentRealization.map_comp, ← coherentRealization.map_comp]
            exact congrArg coherentRealization.map (suffixPointJoinBoundaryToBoundary_ι n).symm
          rw [h1, Category.assoc, s.condition, ← Category.assoc, poJoin.inl_desc]
        · rw [← Category.assoc, coherentRelativeConeMap_base, pushout.inr_desc])
      (fun s m hm1 hm2 ↦ by
        apply pushout.hom_ext
        · rw [pushout.inl_desc, ← hm1, ← Category.assoc, Iso.hom_inv_id_assoc]
        · rw [pushout.inr_desc, ← hm2, ← Category.assoc, coherentRelativeConeMap_base]))
  -- Paste with `CoherentBoundaryAttachment.isPushout_realizedBoundaryHomAttachment (n + 1)`!
  let poAtt := CoherentBoundaryAttachment.isPushout_realizedBoundaryHomAttachment.{u} (n + 1)
  let poTotal : IsPushout
      (SimplicialWalkingArrow.walkingSimplicialArrow.map
        (CoherentBoundaryAttachment.endpointInclusion.{u} (n + 1)))
      (CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone)
      (CoherentBoundaryAttachment.simplexAttachment (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _)
      coneMap :=
    poAtt.paste_vert hpoCone
  -- Identify the endpoints of `boundaryAttachment (n + 1) ≫ bdyToCone` in `asSCat R`:
  -- source maps to `old w`, target maps to `apex`!
  have hInjObj : Function.Injective
      (RealizedCoherentBoundary.inclusion.{u} (n + 1) ≫
        coherentRealizationStdSimplexIso.{u}.hom.app ⦋n + 2⦌).obj := by
    intro x y hxy
    have h1 : (RealizedCoherentBoundary.inclusion.{u} (n + 1)).obj x =
        (RealizedCoherentBoundary.inclusion.{u} (n + 1)).obj y := by
      have h2 := congrArg (coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 2⦌).obj hxy
      have h3 (z : coherentRealization.obj (∂Δ[n + 2] : SSet.{u})) :
          (coherentRealizationStdSimplexIso.{u}.inv.app ⦋n + 2⦌).obj
            ((RealizedCoherentBoundary.inclusion.{u} (n + 1) ≫
              coherentRealizationStdSimplexIso.{u}.hom.app ⦋n + 2⦌).obj z) =
          (RealizedCoherentBoundary.inclusion.{u} (n + 1)).obj z := by
        change ((RealizedCoherentBoundary.inclusion.{u} (n + 1) ≫
            (coherentRealizationStdSimplexIso.{u}.app ⦋n + 2⦌).hom ≫
            (coherentRealizationStdSimplexIso.{u}.app ⦋n + 2⦌).inv).obj z) = _
        rw [Iso.hom_inv_id, Category.comp_id]
      exact (h3 x).symm.trans (h2.trans (h3 y))
    have hNat := congrArg (coherentRealizationObjectsIso.{u}.hom.app (Δ[n + 2] : SSet.{u})) h1
    have hL := ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.hom.naturality (SSet.boundary (n + 2)).ι) x
    have hR := ConcreteCategory.congr_hom (coherentRealizationObjectsIso.{u}.hom.naturality (SSet.boundary (n + 2)).ι) y
    have hSub : coherentRealizationObjectsIso.{u}.hom.app (∂Δ[n + 2] : SSet.{u}) x =
        coherentRealizationObjectsIso.{u}.hom.app (∂Δ[n + 2] : SSet.{u}) y :=
      Subtype.ext (hL.symm.trans (hNat.trans hR))
    have hInv := congrArg (coherentRealizationObjectsIso.{u}.inv.app (∂Δ[n + 2] : SSet.{u})) hSub
    exact (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app _) x).symm.trans
      (hInv.trans (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app _) y))
  have hSrc : (CoherentBoundaryAttachment.boundaryAttachment.{u} (n + 1) ≫ bdyToCone).obj
      (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source) =
      (coherentRelativeConeBase (b ≫ α) φ).obj w := by
    have h1 : (CoherentBoundaryAttachment.boundaryAttachment.{u} (n + 1)).obj
        LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source =
        CoherentBoundaryAttachment.boundaryFirst.{u} (n + 1) :=
      (CoherentWeight.simplicialHomAttachment
        (CoherentBoundaryAttachment.boundaryFirst.{u} (n + 1))
        (CoherentBoundaryAttachment.boundaryLast.{u} (n + 1))).property.1
    change bdyToCone.obj ((CoherentBoundaryAttachment.boundaryAttachment.{u} (n + 1)).obj
      LeanFormalizations.Quasicategories.SimplicialWalkingArrow.source) = _
    rw [h1]
    have h2 : CoherentBoundaryAttachment.boundaryFirst.{u} (n + 1) =
        (coherentRealization.map (suffixPointJoinBaseToBoundary n)).obj
          (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm 0)) := by
      apply hInjObj
      change (coherentBoundaryToThickening (n + 1)).obj
        (RealizedCoherentBoundary.boundaryVertex (n + 1) 0) = _
      rw [RealizedCoherentBoundary.boundaryVertex_label]
      change _ = (coherentRealizationStdSimplexIso.hom.app ⦋n + 2⦌).obj
        ((coherentRealization.map (suffixPointJoinBaseToBoundary n) ≫
          coherentRealization.map (SSet.boundary (n + 2)).ι).obj
          (vertex coherentRealization coherentRealizationObjectsIso (stdSimplex.obj₀Equiv.symm 0)))
      rw [← coherentRealization.map_comp, suffixPointJoinBaseToBoundary_ι, vertex_map]
      have hEq : (stdSimplex.δ (Fin.last (n + 2))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0) := by
        apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
      rw [hEq]
      have hObj : (coherentRealizationStdSimplexIso.hom.app ⦋n + 2⦌).obj
          (vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0))) = ⟨⟨0⟩⟩ := by
        have hI := coherentRealizationObjectsIso_stdSimplex.{u} ⦋n + 2⦌
          (vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0)))
        have hInv : coherentRealizationObjectsIso.hom.app (Δ[n + 2] : SSet.{u})
            (vertex coherentRealization coherentRealizationObjectsIso
              (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0))) =
            stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0) :=
          ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app _) _
        rw [hInv] at hI
        have h0 := congrArg (fun t ↦ (stdSimplex.objEquiv t).toOrderHom 0) hI
        simp only [Equiv.apply_symm_apply] at h0
        generalize (coherentRealizationStdSimplexIso.hom.app ⦋n + 2⦌).obj
          (vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0))) = z at h0 ⊢
        cases z
        congr 1
        exact ULift.ext h0.symm
      exact hObj.symm
    rw [h2]
    change (coherentRealization.map (suffixPointJoinBaseToBoundary n) ≫ bdyToCone).obj _ = _
    rw [poJoin.inr_desc]
    change (coherentRelativeConeBase (b ≫ α) φ).obj
      (φ.obj ((coherentRealization.map α).obj _)) = _
    congr 2
    rw [vertex_map]
  have hTgt : (CoherentBoundaryAttachment.boundaryAttachment.{u} (n + 1) ≫ bdyToCone).obj
      LeanFormalizations.Quasicategories.SimplicialWalkingArrow.target =
      coherentRelativeConeApex (b ≫ α) φ := by
    have h1 : (CoherentBoundaryAttachment.boundaryAttachment.{u} (n + 1)).obj
        LeanFormalizations.Quasicategories.SimplicialWalkingArrow.target =
        CoherentBoundaryAttachment.boundaryLast.{u} (n + 1) :=
      (CoherentWeight.simplicialHomAttachment
        (CoherentBoundaryAttachment.boundaryFirst.{u} (n + 1))
        (CoherentBoundaryAttachment.boundaryLast.{u} (n + 1))).property.2
    change bdyToCone.obj ((CoherentBoundaryAttachment.boundaryAttachment.{u} (n + 1)).obj
      LeanFormalizations.Quasicategories.SimplicialWalkingArrow.target) = _
    rw [h1]
    have h2 : CoherentBoundaryAttachment.boundaryLast.{u} (n + 1) =
        (coherentRealization.map (suffixPointJoinBoundaryToBoundary n)).obj
          (coherentConeVertex (∂Δ[n + 1] : SSet.{u})) := by
      apply hInjObj
      change (coherentBoundaryToThickening (n + 1)).obj
        (RealizedCoherentBoundary.boundaryVertex (n + 1) (Fin.last (n + 2))) = _
      rw [RealizedCoherentBoundary.boundaryVertex_label]
      change _ = (coherentRealizationStdSimplexIso.hom.app ⦋n + 2⦌).obj
        ((coherentRealization.map (suffixPointJoinBoundaryToBoundary n) ≫
          coherentRealization.map (SSet.boundary (n + 2)).ι).obj
          (coherentConeVertex (∂Δ[n + 1] : SSet.{u})))
      rw [← coherentRealization.map_comp, suffixPointJoinBoundaryToBoundary_ι]
      unfold coherentConeVertex
      rw [vertex_map]
      have hEq : ((LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0).hom).app (op ⦋0⦌))
          (SSet.yonedaEquiv (simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) Δ[0])) =
          stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last (n + 2))) := by
        have hnat : simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              ((SSet.boundary (n + 1)).ι ×ₘ 𝟙 Δ[0]) =
            𝟙 Δ[0] ≫ simplicialJoinInr (Δ[n + 1] : SSet.{u}) Δ[0] :=
          simplicialJoinInr_naturality (SSet.boundary (n + 1)).ι (𝟙 Δ[0])
        rw [← SSet.yonedaEquiv_comp, ← Category.assoc, hnat, Category.id_comp]
        have hinr : simplicialJoinInr (Δ[n + 1] : SSet.{u}) Δ[0] ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso (n + 1) 0).hom =
            stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last (n + 2))) :=
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr (n + 1) 0).trans
            (by congr 1; ext i; fin_cases i; rfl)
        rw [hinr]
        apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
      have hObj : (coherentRealizationStdSimplexIso.hom.app ⦋n + 2⦌).obj
          (vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last (n + 2))))) =
          ⟨⟨Fin.last (n + 2)⟩⟩ := by
        have hI := coherentRealizationObjectsIso_stdSimplex.{u} ⦋n + 2⦌
          (vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last (n + 2)))))
        have hInv : coherentRealizationObjectsIso.hom.app (Δ[n + 2] : SSet.{u})
            (vertex coherentRealization coherentRealizationObjectsIso
              (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last (n + 2))))) =
            stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last (n + 2))) :=
          ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app _) _
        rw [hInv] at hI
        have h0 := congrArg (fun t ↦ (stdSimplex.objEquiv t).toOrderHom 0) hI
        simp only [Equiv.apply_symm_apply] at h0
        generalize (coherentRealizationStdSimplexIso.hom.app ⦋n + 2⦌).obj
          (vertex coherentRealization coherentRealizationObjectsIso
            (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last (n + 2))))) = z at h0 ⊢
        cases z
        congr 1
        exact ULift.ext h0.symm
      exact hObj.symm.trans (congrArg (fun v ↦
        (coherentRealizationStdSimplexIso.hom.app ⦋n + 2⦌).obj
          (vertex coherentRealization coherentRealizationObjectsIso v)) hEq.symm)
    rw [h2]
    change (coherentRealization.map (suffixPointJoinBoundaryToBoundary n) ≫ bdyToCone).obj _ = _
    rw [poJoin.inl_desc]
  -- Now prove `preCone` is bijective using `poTotal` and `hTermS`!
  let sBdy : LeanFormalizations.Quasicategories.SimplicialWalkingArrow
      (CoherentBoundaryAttachment.boundaryHom.{u} (n + 1)) := .source
  let tBdy : LeanFormalizations.Quasicategories.SimplicialWalkingArrow
      (CoherentBoundaryAttachment.boundaryHom.{u} (n + 1)) := .target
  let sSplx : LeanFormalizations.Quasicategories.SimplicialWalkingArrow
      (CoherentBoundaryAttachment.simplexHom.{u} (n + 1)) := .source
  let tSplx : LeanFormalizations.Quasicategories.SimplicialWalkingArrow
      (CoherentBoundaryAttachment.simplexHom.{u} (n + 1)) := .target
  constructor
  · -- Injective
    intro F₁ F₂ hF
    apply Subtype.ext
    have hEq : coneMap ≫ F₁.val = coneMap ≫ F₂.val := congrArg Subtype.val hF
    apply poTotal.hom_ext _ hEq
    let A₁ : LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
        (A := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.asSCat
          (CoherentBoundaryAttachment.simplexHom (n + 1)))
        (C := asSCat R.diagram.presheaf)
        sSplx tSplx (old R.diagram.presheaf w) (apex R.diagram.presheaf) :=
      ⟨(CoherentBoundaryAttachment.simplexAttachment (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _) ≫ F₁.val,
        by
          have hpt := congrArg (fun k ↦ k.obj sBdy) poTotal.w
          change (CoherentBoundaryAttachment.simplexAttachment (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _).obj
              sSplx =
            coneMap.obj ((CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone).obj
              sBdy) at hpt
          change F₁.val.obj _ = _
          rw [hpt, hSrc]
          have hbase := congrArg (fun k ↦ k.obj w) (by rw [← Category.assoc, coherentRelativeConeMap_base, F₁.property.1] :
            coherentRelativeConeBase (b ≫ α) φ ≫ (coneMap ≫ F₁.val) = inclusion R.diagram.presheaf)
          exact hbase,
        by
          have hpt := congrArg (fun k ↦ k.obj tBdy) poTotal.w
          change (CoherentBoundaryAttachment.simplexAttachment (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _).obj
              tSplx =
            coneMap.obj ((CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone).obj
              tBdy) at hpt
          change F₁.val.obj _ = _
          rw [hpt, hTgt, coherentRelativeConeMap_apex, F₁.property.2]⟩
    let A₂ : LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
        (A := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.asSCat
          (CoherentBoundaryAttachment.simplexHom (n + 1)))
        (C := asSCat R.diagram.presheaf)
        sSplx tSplx (old R.diagram.presheaf w) (apex R.diagram.presheaf) :=
      ⟨(CoherentBoundaryAttachment.simplexAttachment (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _) ≫ F₂.val,
        by
          have hpt := congrArg (fun k ↦ k.obj sBdy) poTotal.w
          change (CoherentBoundaryAttachment.simplexAttachment (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _).obj
              sSplx =
            coneMap.obj ((CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone).obj
              sBdy) at hpt
          change F₂.val.obj _ = _
          rw [hpt, hSrc]
          have hbase := congrArg (fun k ↦ k.obj w) (by rw [← Category.assoc, coherentRelativeConeMap_base, F₂.property.1] :
            coherentRelativeConeBase (b ≫ α) φ ≫ (coneMap ≫ F₂.val) = inclusion R.diagram.presheaf)
          exact hbase,
        by
          have hpt := congrArg (fun k ↦ k.obj tBdy) poTotal.w
          change (CoherentBoundaryAttachment.simplexAttachment (n + 1) ≫ eJoin.inv ≫ pushout.inl _ _).obj
              tSplx =
            coneMap.obj ((CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone).obj
              tBdy) at hpt
          change F₂.val.obj _ = _
          rw [hpt, hTgt, coherentRelativeConeMap_apex, F₂.property.2]⟩
    have hA : A₁ = A₂ :=
      (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv
        (C := asSCat R.diagram.presheaf) (CoherentBoundaryAttachment.simplexHom (n + 1))
        (old R.diagram.presheaf w) (apex R.diagram.presheaf)).injective
        (hTermS.hom_ext _ _)
    exact congrArg Subtype.val hA
  · -- Surjective
    intro G
    let P : LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow.obj
          (CoherentBoundaryAttachment.simplexHom.{u} (n + 1)) ⟶
        asSCat R.diagram.presheaf :=
      ((LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv
        (C := asSCat R.diagram.presheaf) (CoherentBoundaryAttachment.simplexHom (n + 1))
        (old R.diagram.presheaf w) (apex R.diagram.presheaf)).symm
        (hTermS.from (CoherentBoundaryAttachment.simplexHom (n + 1)))).val
    have hPw : LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow.map
        (CoherentBoundaryAttachment.endpointInclusion.{u} (n + 1)) ≫ P =
        (CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone) ≫ G.val := by
      let lhs : LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
          (A := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.asSCat
            (CoherentBoundaryAttachment.boundaryHom (n + 1)))
          (C := asSCat R.diagram.presheaf)
          sBdy tBdy (old R.diagram.presheaf w) (apex R.diagram.presheaf) :=
        ⟨LeanFormalizations.Quasicategories.SimplicialWalkingArrow.walkingSimplicialArrow.map
            (CoherentBoundaryAttachment.endpointInclusion.{u} (n + 1)) ≫ P,
          ((LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv
            (C := asSCat R.diagram.presheaf) (CoherentBoundaryAttachment.simplexHom (n + 1))
            (old R.diagram.presheaf w) (apex R.diagram.presheaf)).symm
            (hTermS.from (CoherentBoundaryAttachment.simplexHom (n + 1)))).property.1,
          ((LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv
            (C := asSCat R.diagram.presheaf) (CoherentBoundaryAttachment.simplexHom (n + 1))
            (old R.diagram.presheaf w) (apex R.diagram.presheaf)).symm
            (hTermS.from (CoherentBoundaryAttachment.simplexHom (n + 1)))).property.2⟩
      let rhs : LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
          (A := LeanFormalizations.Quasicategories.SimplicialWalkingArrow.asSCat
            (CoherentBoundaryAttachment.boundaryHom (n + 1)))
          (C := asSCat R.diagram.presheaf)
          sBdy tBdy (old R.diagram.presheaf w) (apex R.diagram.presheaf) :=
        ⟨(CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone) ≫ G.val,
          by
            change G.val.obj ((CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone).obj
              sBdy) = _
            rw [hSrc]
            exact congrArg (fun k ↦ k.obj w) G.property.1,
          by
            change G.val.obj ((CoherentBoundaryAttachment.boundaryAttachment (n + 1) ≫ bdyToCone).obj
              tBdy) = _
            rw [hTgt]
            exact G.property.2⟩
      have hlhs_rhs : lhs = rhs :=
        (LeanFormalizations.Quasicategories.SimplicialWalkingArrow.markedFunctorEquiv
          (C := asSCat R.diagram.presheaf) (CoherentBoundaryAttachment.boundaryHom (n + 1))
          (old R.diagram.presheaf w) (apex R.diagram.presheaf)).injective
          (hTermS.hom_ext _ _)
      exact congrArg Subtype.val hlhs_rhs
    let F := poTotal.desc P G.val hPw
    refine ⟨⟨F, ?_, ?_⟩, Subtype.ext (poTotal.inr_desc P G.val hPw)⟩
    · rw [← coherentRelativeConeMap_base b rfl φ, Category.assoc, poTotal.inr_desc, G.property.1]
    · rw [← coherentRelativeConeMap_apex φ b rfl]
      exact (congrArg (fun k ↦ k.obj (coherentRelativeConeApex (b ≫ α) φ))
        (poTotal.inr_desc P G.val hPw)).trans G.property.2

/-- Boundary attachments whose 0-th vertex maps to `w` with `IsInitial (u ⟶[SSet] w)` induce
isomorphisms on marked straightening at `u`. -/
theorem isIso_coherentMarkedStraightening_boundary_component
    (φ : coherentRealization.obj S ⟶ B) (u : B) (n : ℕ) (α : (Δ[n] : SSet.{u}) ⟶ S)
    (hinit : IsInitial (u ⟶[SSet.{u}] straighteningLabel α φ (stdSimplex.obj₀Equiv.symm 0))) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map
        (MarkedSSet.sliceCell (MarkedSSet.flat.map (SSet.boundary n).ι) α)) u) := by
  cases n with
  | zero => exact isIso_coherentMarkedStraightening_boundary_zero_component φ u α hinit
  | succ m => exact isIso_coherentMarkedStraightening_boundary_succ_component φ u m α hinit

private theorem allMarked_of_isTerminal_value {R : MarkedSimplicialPresheafDiagram B} {w : B}
    (hTermM : IsTerminal (R.value w)) {x : B} (hx : x = w)
    (e : (Δ[1] : SSet.{u}) ⟶ R.diagram.presheaf.value x) : e ∈ R.marked x := by
  subst hx
  have hEq : (hTermM.from (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}))).hom = e :=
    (isTerminal_obj_of_isTerminal_marked hTermM).hom_ext _ _
  rw [← hEq]
  have hm := (hTermM.from (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}))).map_mem
    (e := 𝟙 (Δ[1] : SSet.{u})) trivial
  rwa [Category.id_comp] at hm

private theorem straightening_over_eqToHom_id (φ : coherentRealization.obj S ⟶ B)
    {X : SSet.{u}} {p₁ p₂ : X ⟶ S} (h : p₁ = p₂) :
    (coherentStraighteningFunctor φ).map (Over.homMk (𝟙 X)
        (by change 𝟙 X ≫ p₂ = p₁; rw [Category.id_comp, h]) :
        Over.mk p₁ ⟶ Over.mk p₂) =
      eqToHom (congrArg (fun p ↦ (coherentStraighteningFunctor φ).obj (Over.mk p)) h) := by
  subst h
  change (coherentStraighteningFunctor φ).map (𝟙 (Over.mk p₁)) = 𝟙 _
  exact (coherentStraighteningFunctor φ).map_id (Over.mk p₁)

/-- Edge-marking attachments whose 0-th vertex maps to `w` with `IsInitial (u ⟶[SSet] w)` induce
isomorphisms on marked straightening at `u`. -/
theorem isIso_coherentMarkedStraightening_markEdge_component
    (φ : coherentRealization.obj S ⟶ B) (u : B) (α : (Δ[1] : SSet.{u}) ⟶ S)
    (hinit : IsInitial (u ⟶[SSet.{u}] straighteningLabel α φ (stdSimplex.obj₀Equiv.symm 0))) :
    IsIso (MarkedSimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map
        (MarkedSSet.sliceCell (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})) α)) u) := by
  let w := straighteningLabel α φ (stdSimplex.obj₀Equiv.symm 0)
  let j := MarkedSSet.sliceCell (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})) α
  apply MarkedSimplicialPresheafDiagram.isIso_component_of_bijective_of_isTerminal_value hinit
  intro R hTermM
  have hα : (MarkedSSet.flatToSharp.app (Δ[1] : SSet.{u})).hom ≫ α = α := Category.id_comp α
  have hComp : ((coherentMarkedStraighteningFunctor φ).map j).hom =
      eqToHom (congrArg (fun p ↦ (coherentStraighteningFunctor φ).obj (Over.mk p)) hα) :=
    straightening_over_eqToHom_id φ hα
  constructor
  · intro g₁ g₂ h
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    have h' := congrArg MarkedSimplicialPresheafDiagram.Hom.hom h
    change ((coherentMarkedStraighteningFunctor φ).map j).hom ≫ g₁.hom =
      ((coherentMarkedStraighteningFunctor φ).map j).hom ≫ g₂.hom at h'
    rw [hComp] at h'
    exact (cancel_epi (eqToHom _)).1 h'
  · intro g
    let diagHom : ((coherentMarkedStraighteningFunctor φ).obj
        (MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u})) α)).diagram ⟶ R.diagram :=
      eqToHom (congrArg (fun p ↦ (coherentStraighteningFunctor φ).obj (Over.mk p)) hα.symm) ≫ g.hom
    let g' : (coherentMarkedStraighteningFunctor φ).obj
        (MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u})) α) ⟶ R :=
      markedStraighteningLift φ _ R diagHom (by
        intro f _
        by_cases hdeg : ∃ v : (Δ[1] : SSet.{u}) _⦋0⦌, SSet.const v = f
        · obtain ⟨v, rfl⟩ := hdeg
          exact degenerateJoinedEdge_map_mem φ _ R diagHom v
        · -- The only nondegenerate 1-simplex of `Δ[1]` is `𝟙 Δ[1]`.
          have hf_id : f = 𝟙 (Δ[1] : SSet.{u}) := by
            let a := (stdSimplex.objEquiv (SSet.yonedaEquiv f)).toOrderHom
            match h0 : a 0, h1 : a 1 with
            | ⟨0, _⟩, ⟨0, _⟩ =>
              exfalso; apply hdeg
              refine ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
              apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              ext i; fin_cases i
              · exact congrArg Fin.val h0.symm
              · exact congrArg Fin.val h1.symm
            | ⟨0, _⟩, ⟨1, _⟩ =>
              apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              ext i; fin_cases i
              · exact congrArg Fin.val h0
              · exact congrArg Fin.val h1
            | ⟨1, _⟩, ⟨0, _⟩ =>
              exfalso
              have hle : (a 0).val ≤ (a 1).val := a.monotone (by decide : (0 : Fin 2) ≤ 1)
              rw [h0, h1] at hle
              exact Nat.not_succ_le_zero 0 hle
            | ⟨1, _⟩, ⟨1, _⟩ =>
              exfalso; apply hdeg
              refine ⟨stdSimplex.obj₀Equiv.symm 1, ?_⟩
              apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
              ext i; fin_cases i
              · exact congrArg Fin.val h0.symm
              · exact congrArg Fin.val h1.symm
          have hlab : straighteningEdgeLabel (MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u})) α).hom.hom φ f = w := by
            subst hf_id
            change straighteningLabel α φ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _)) = w
            rw [Category.comp_id]
            congr 1
            apply stdSimplex.objEquiv.injective; ext i; fin_cases i; rfl
          exact allMarked_of_isTerminal_value hTermM hlab _)
    refine ⟨g', MarkedSimplicialPresheafDiagram.Hom.ext ?_⟩
    change ((coherentMarkedStraighteningFunctor φ).map j).hom ≫ diagHom = g.hom
    rw [hComp]
    dsimp only [diagHom]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end CosieveInvariance

end

end HigherToposTheory
