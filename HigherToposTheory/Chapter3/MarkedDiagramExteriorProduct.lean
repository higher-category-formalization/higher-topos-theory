module

public import HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.CartesianEquivalenceExteriorProduct
public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
public import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
public import HigherToposTheory.Chapter3.MarkedStraighteningExtension
public import HigherToposTheory.Chapter3.MarkedDiagramEvaluationColimits
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedStraighteningExtension
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter3.CartesianEquivalenceBaseIso
import HigherToposTheory.Chapter3.CartesianEquivalenceSaturation
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Exterior products of marked simplicial presheaves and straightening comparisons

This file formalizes:
* **HTT Notation 3.2.1.12** (April 9, 2017, printed p. 176,
  [PDF p. 194](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194)):
  the exterior product `F ⊠ F'` of two marked simplicial presheaf diagrams,
  with `(F ⊠ F')(x, x') = F(x) × F'(x')`.
* Reuse of `main`'s evaluation API: `evaluateAt x` preserves colimits of every size via
  `main`'s `cofreeMarkedEvaluationAdjunction` (`MarkedEvaluationCotensor`); projective trivial
  cofibrations are objectwise Cartesian equivalences by `main`'s
  `projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences`; the free functor
  `freeMarkedDiagramFunctor x ⊣ evaluateAt x`, `projectiveCofibrations_component_cofibration`
  and `restrictCompIso` come from `MarkedStraighteningExtension`. This file only adds
  computation rules for them and `extendFreeIso` (uniqueness of left adjoints applied to these
  adjunctions; it agrees with `main`'s `extendFreeMarkedEvaluationIso` by
  `extendFreeIso_hom_eq`).
* Filtered-colimit, pushout-gluing, and coproduct closure of
  `MarkedSSet.absoluteCartesianEquivalences`.
* The natural comparison morphism `s_{M, M'}` of **HTT Proposition 3.2.1.13**,
  together with its naturality in both variables.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Helper lemmas for `MarkedSimplicialPresheafDiagram.component` -/

namespace MarkedSimplicialPresheafDiagram

variable {B B' D D' : SmallSimplicialCategory.{u}}

theorem component_id (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    component (𝟙 F) x = 𝟙 (F.value x) := by
  apply MarkedSSet.hom_ext
  rw [component_hom]
  exact SimplicialPresheafDiagram.component_id F.diagram x

theorem component_comp {F G H : MarkedSimplicialPresheafDiagram B}
    (a : F ⟶ G) (b : G ⟶ H) (x : B) :
    component (a ≫ b) x = component a x ≫ component b x := by
  apply MarkedSSet.hom_ext
  rw [component_hom, MarkedSSet.comp_hom, component_hom, component_hom]
  exact SimplicialPresheafDiagram.component_comp a.hom b.hom x

/-! ### HTT Notation 3.2.1.12: Exterior product of marked simplicial presheaves -/

/-- **HTT Notation 3.2.1.12.** The exterior product `F ⊠ F'` of two marked simplicial
presheaves on `B` and `B'`, defined on pairs `(x, x')` by `(F ⊠ F')(x, x') = F(x) × F'(x')`. -/
@[expose] def exteriorProduct (F : MarkedSimplicialPresheafDiagram B)
    (F' : MarkedSimplicialPresheafDiagram B') :
    MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B') where
  diagram := ⟨SimplicialPresheaf.exteriorProduct F.diagram.presheaf F'.diagram.presheaf⟩
  marked x := (F.value x.1 ⊗ F'.value x.2).marked
  const_mem x v := (F.value x.1 ⊗ F'.value x.2).const_mem v
  action_mem {x y} g {e} he := by
    change lift g e ≫ (SimplicialPresheaf.exteriorProduct F.diagram.presheaf
      F'.diagram.presheaf).action x y ∈ (F.value x.1 ⊗ F'.value x.2).marked
    rw [SimplicialPresheaf.exteriorProduct_action]
    refine ⟨?_, ?_⟩
    · change (lift g e ≫ lift ((fst _ _ ⊗ₘ fst _ _) ≫ F.diagram.presheaf.action x.1 y.1)
        ((snd _ _ ⊗ₘ snd _ _) ≫ F'.diagram.presheaf.action x.2 y.2)) ≫ fst _ _ ∈ F.marked x.1
      rw [Category.assoc, lift_fst, ← Category.assoc]
      have h1 : lift g e ≫ (fst _ _ ⊗ₘ fst _ _) = lift (g ≫ fst _ _) (e ≫ fst _ _) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h1]
      exact F.action_mem (g ≫ fst _ _) he.1
    · change (lift g e ≫ lift ((fst _ _ ⊗ₘ fst _ _) ≫ F.diagram.presheaf.action x.1 y.1)
        ((snd _ _ ⊗ₘ snd _ _) ≫ F'.diagram.presheaf.action x.2 y.2)) ≫ snd _ _ ∈ F'.marked x.2
      rw [Category.assoc, lift_snd, ← Category.assoc]
      have h2 : lift g e ≫ (snd _ _ ⊗ₘ snd _ _) = lift (g ≫ snd _ _) (e ≫ snd _ _) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h2]
      exact F'.action_mem (g ≫ snd _ _) he.2

/-- The value of the exterior product at a pair `(x, x')` is `F(x) × F'(x')`. -/
@[simp] theorem exteriorProduct_value (F : MarkedSimplicialPresheafDiagram B)
    (F' : MarkedSimplicialPresheafDiagram B')
    (x : SimplicialCategoryProduct.obj B B') :
    (exteriorProduct F F').value x = F.value x.1 ⊗ F'.value x.2 :=
  rfl

/-- Functoriality of the exterior product on morphisms of marked simplicial presheaves. -/
def exteriorProductMap {F G : MarkedSimplicialPresheafDiagram B}
    {F' G' : MarkedSimplicialPresheafDiagram B'}
    (a : F ⟶ G) (b : F' ⟶ G') :
    exteriorProduct F F' ⟶ exteriorProduct G G' where
  hom := SimplicialPresheaf.exteriorProductMap (F := F.diagram.presheaf) (G := F'.diagram.presheaf)
    a.hom b.hom
  map_mem x e he := by
    rw [SimplicialPresheaf.exteriorProductMap_component]
    refine ⟨?_, ?_⟩
    · change (e ≫ (SimplicialPresheafDiagram.component a.hom x.1 ⊗ₘ
        SimplicialPresheafDiagram.component b.hom x.2)) ≫ fst _ _ ∈ G.marked x.1
      rw [Category.assoc, tensorHom_fst, ← Category.assoc]
      exact a.map_mem x.1 he.1
    · change (e ≫ (SimplicialPresheafDiagram.component a.hom x.1 ⊗ₘ
        SimplicialPresheafDiagram.component b.hom x.2)) ≫ snd _ _ ∈ G'.marked x.2
      rw [Category.assoc, tensorHom_snd, ← Category.assoc]
      exact b.map_mem x.2 he.2

/-- Each component of `exteriorProductMap` is the product of the two marked components. -/
@[simp] theorem exteriorProductMap_component {F G : MarkedSimplicialPresheafDiagram B}
    {F' G' : MarkedSimplicialPresheafDiagram B'}
    (a : F ⟶ G) (b : F' ⟶ G') (x : SimplicialCategoryProduct.obj B B') :
    component (exteriorProductMap a b) x = component a x.1 ⊗ₘ component b x.2 := by
  apply MarkedSSet.hom_ext
  rw [component_hom, MarkedSSet.tensorHom_hom, component_hom, component_hom]
  exact SimplicialPresheaf.exteriorProductMap_component (F := F.diagram.presheaf)
    (G := F'.diagram.presheaf) a.hom b.hom x

private def exteriorProductTransformData
    {H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B')}
    {F : MarkedSimplicialPresheafDiagram B} {F' : MarkedSimplicialPresheafDiagram B'}
    (aComp : ∀ x : SimplicialCategoryProduct.obj B B',
      H.diagram.presheaf.value x ⟶ F.diagram.presheaf.value x.1)
    (bComp : ∀ x : SimplicialCategoryProduct.obj B B',
      H.diagram.presheaf.value x ⟶ F'.diagram.presheaf.value x.2)
    (actProof : ∀ x y : SimplicialCategoryProduct.obj B B',
      H.diagram.presheaf.action x y ≫ lift (aComp x) (bComp x) =
        (x ⟶[SSet.{u}] y) ◁ lift (aComp y) (bComp y) ≫
          (SimplicialPresheaf.exteriorProduct F.diagram.presheaf F'.diagram.presheaf).action x y)
    (markProof : ∀ (x : SimplicialCategoryProduct.obj B B')
      {e : (Δ[1] : SSet.{u}) ⟶ H.diagram.presheaf.value x},
      e ∈ H.marked x → e ≫ aComp x ∈ F.marked x.1 ∧ e ≫ bComp x ∈ F'.marked x.2) :
    { m : H ⟶ exteriorProduct F F' //
      ∀ x : SimplicialCategoryProduct.obj B B',
        SimplicialPresheafDiagram.component m.hom x = lift (aComp x) (bComp x) } := by
  let comp (x : SimplicialCategoryProduct.obj B B') :
      H.diagram.presheaf.value x ⟶ (exteriorProduct F F').diagram.presheaf.value x :=
    lift (aComp x) (bComp x)
  refine ⟨⟨SimplicialPresheaf.Transformation.ofAction comp actProof, fun x e he ↦ ?_⟩,
    SimplicialPresheaf.Transformation.mapValue_ofAction comp actProof⟩
  have h := SimplicialPresheaf.Transformation.mapValue_ofAction comp actProof x
  refine (congrArg (fun k ↦ e ≫ k ∈ (exteriorProduct F F').marked x) h).mpr ⟨?_, ?_⟩
  · change (e ≫ lift (aComp x) (bComp x)) ≫ fst _ _ ∈ F.marked x.1
    rw [Category.assoc, lift_fst]
    exact (markProof x he).1
  · change (e ≫ lift (aComp x) (bComp x)) ≫ snd _ _ ∈ F'.marked x.2
    rw [Category.assoc, lift_snd]
    exact (markProof x he).2

private def exteriorProductLiftData
    {H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B')}
    {F : MarkedSimplicialPresheafDiagram B} {F' : MarkedSimplicialPresheafDiagram B'}
    (a : H ⟶ (restrict (SimplicialCategoryProduct.π₁ B B')).obj F)
    (b : H ⟶ (restrict (SimplicialCategoryProduct.π₂ B B')).obj F') :=
  exteriorProductTransformData
    (fun x ↦ (SimplicialPresheafDiagram.component a.hom x :
      H.diagram.presheaf.value x ⟶ F.diagram.presheaf.value x.1))
    (fun x ↦ (SimplicialPresheafDiagram.component b.hom x :
      H.diagram.presheaf.value x ⟶ F'.diagram.presheaf.value x.2))
    (fun x y ↦ by
      rw [SimplicialPresheaf.exteriorProduct_action]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
        have ha := a.hom.action_naturality x y
        change H.diagram.presheaf.action x y ≫ SimplicialPresheafDiagram.component a.hom x =
          (x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component a.hom y ≫
            ((SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₁ B B')).obj
              F.diagram).presheaf.action x y at ha
        rw [ha, SimplicialPresheafDiagram.restrict_action,
          SimplicialPresheafDiagram.restrictionAction, ← Category.assoc, ← Category.assoc]
        congr 1
      · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
        have hb := b.hom.action_naturality x y
        change H.diagram.presheaf.action x y ≫ SimplicialPresheafDiagram.component b.hom x =
          (x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component b.hom y ≫
            ((SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₂ B B')).obj
              F'.diagram).presheaf.action x y at hb
        rw [hb, SimplicialPresheafDiagram.restrict_action,
          SimplicialPresheafDiagram.restrictionAction, ← Category.assoc, ← Category.assoc]
        congr 1)
    (fun x _ he ↦ ⟨a.map_mem x he, b.map_mem x he⟩)

/-- Pairing two marked transformations into the restrictions along `π₁` and `π₂` gives
a transformation into the exterior product. -/
def exteriorProductLift {H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B')}
    {F : MarkedSimplicialPresheafDiagram B} {F' : MarkedSimplicialPresheafDiagram B'}
    (a : H ⟶ (restrict (SimplicialCategoryProduct.π₁ B B')).obj F)
    (b : H ⟶ (restrict (SimplicialCategoryProduct.π₂ B B')).obj F') :
    H ⟶ exteriorProduct F F' :=
  (exteriorProductLiftData a b).val

private theorem eqToHom_hom_eq_id {X Y : MarkedSSet.{u}} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg MarkedSSet.obj h) := by
  subst h; rfl

theorem exteriorProductLift_component_fst
    {H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B')}
    {F : MarkedSimplicialPresheafDiagram B} {F' : MarkedSimplicialPresheafDiagram B'}
    (a : H ⟶ (restrict (SimplicialCategoryProduct.π₁ B B')).obj F)
    (b : H ⟶ (restrict (SimplicialCategoryProduct.π₂ B B')).obj F')
    (x : SimplicialCategoryProduct.obj B B') :
    component (exteriorProductLift a b) x ≫ fst (F.value x.1) (F'.value x.2) =
      component a x ≫ eqToHom (restrict_value (SimplicialCategoryProduct.π₁ B B') F x) := by
  apply MarkedSSet.hom_ext
  have h1 := (exteriorProductLiftData a b).property x
  have heq : (eqToHom (restrict_value (SimplicialCategoryProduct.π₁ B B') F x)).hom = 𝟙 _ :=
    (eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, heq, Category.comp_id, component_hom, component_hom]
  exact (congrArg (· ≫ fst _ _) h1).trans (lift_fst _ _)

theorem exteriorProductLift_component_snd
    {H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B')}
    {F : MarkedSimplicialPresheafDiagram B} {F' : MarkedSimplicialPresheafDiagram B'}
    (a : H ⟶ (restrict (SimplicialCategoryProduct.π₁ B B')).obj F)
    (b : H ⟶ (restrict (SimplicialCategoryProduct.π₂ B B')).obj F')
    (x : SimplicialCategoryProduct.obj B B') :
    component (exteriorProductLift a b) x ≫ snd (F.value x.1) (F'.value x.2) =
      component b x ≫ eqToHom (restrict_value (SimplicialCategoryProduct.π₂ B B') F' x) := by
  apply MarkedSSet.hom_ext
  have h1 := (exteriorProductLiftData a b).property x
  have heq : (eqToHom (restrict_value (SimplicialCategoryProduct.π₂ B B') F' x)).hom = 𝟙 _ :=
    (eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, heq, Category.comp_id, component_hom, component_hom]
  exact (congrArg (· ≫ snd _ _) h1).trans (lift_snd _ _)

/-- The exterior product with a fixed second diagram as a functor in the first variable. -/
def exteriorProductLeft (F' : MarkedSimplicialPresheafDiagram B') :
    MarkedSimplicialPresheafDiagram B ⥤
      MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B') where
  obj F := exteriorProduct F F'
  map a := exteriorProductMap a (𝟙 F')
  map_id F := by
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [← component_hom, exteriorProductMap_component, component_id, component_id, tensorHom_id]
    exact (SimplicialPresheafDiagram.component_id (exteriorProduct F F').diagram x).symm
  map_comp a b := by
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change (component (exteriorProductMap (a ≫ b) (𝟙 F')) x).hom =
      (component (exteriorProductMap a (𝟙 F') ≫ exteriorProductMap b (𝟙 F')) x).hom
    apply congrArg MarkedSSet.Hom.hom
    rw [component_comp, exteriorProductMap_component, exteriorProductMap_component,
      exteriorProductMap_component, component_id, component_comp,
      tensorHom_comp_tensorHom, Category.comp_id]

/-- The exterior product with a fixed first diagram as a functor in the second variable. -/
def exteriorProductRight (F : MarkedSimplicialPresheafDiagram B) :
    MarkedSimplicialPresheafDiagram B' ⥤
      MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B') where
  obj F' := exteriorProduct F F'
  map b := exteriorProductMap (𝟙 F) b
  map_id F' := by
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [← component_hom, exteriorProductMap_component, component_id, component_id, tensorHom_id]
    exact (SimplicialPresheafDiagram.component_id (exteriorProduct F F').diagram x).symm
  map_comp a b := by
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change (component (exteriorProductMap (𝟙 F) (a ≫ b)) x).hom =
      (component (exteriorProductMap (𝟙 F) a ≫ exteriorProductMap (𝟙 F) b) x).hom
    apply congrArg MarkedSSet.Hom.hom
    rw [component_comp, exteriorProductMap_component, exteriorProductMap_component,
      exteriorProductMap_component, component_id, component_comp,
      tensorHom_comp_tensorHom, Category.comp_id]

end MarkedSimplicialPresheafDiagram

/-! ### Stability of `MarkedSSet.absoluteCartesianEquivalences` -/

namespace MarkedSSet

instance absoluteCartesianEquivalences_isMultiplicative :
    absoluteCartesianEquivalences.{u}.IsMultiplicative :=
  inferInstanceAs ((cartesianEquivalences (Δ[0] : SSet.{u})).inverseImage
    overPointFunctor).IsMultiplicative

instance absoluteCartesianEquivalences_respectsIso :
    absoluteCartesianEquivalences.{u}.RespectsIso where
  precomp e _ _ hf := absoluteCartesianEquivalences.comp_mem _ _
    (isCartesianEquivalence_of_isIso (overPointFunctor.map e)) hf
  postcomp e _ _ hf := absoluteCartesianEquivalences.comp_mem _ _ hf
    (isCartesianEquivalence_of_isIso (overPointFunctor.map e))

/-- Exterior product on the right with a fixed marked simplicial set preserves
absolute Cartesian equivalences (special case of HTT Proposition 3.1.4.2). -/
theorem absoluteCartesianEquivalences_whiskerRight {A B : MarkedSSet.{u}}
    {f : A ⟶ B} (hf : absoluteCartesianEquivalences f) (K : MarkedSSet.{u}) :
    absoluteCartesianEquivalences (f ▷ K) := by
  let Z := overPointFunctor.obj K
  have hExt := isCartesianEquivalence_exteriorProduct Z hf
  let e : (Δ[0] : SSet.{u}) ⊗ Δ[0] ≅ Δ[0] :=
    { hom := fst _ _
      inv := lift (𝟙 _) (𝟙 _)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp }
  have hbase := (isCartesianEquivalence_map_baseIso_iff e
    ((exteriorProduct Z).map (overPointFunctor.map f))).2 hExt
  let isoA : (Over.map (sharp.map e.hom)).obj
      ((exteriorProduct Z).obj (overPointFunctor.obj A)) ≅ overPointFunctor.obj (A ⊗ K) :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  let isoB : (Over.map (sharp.map e.hom)).obj
      ((exteriorProduct Z).obj (overPointFunctor.obj B)) ≅ overPointFunctor.obj (B ⊗ K) :=
    Over.isoMk (Iso.refl _) (isTerminalSharpPoint.hom_ext _ _)
  have hcomm : isoA.inv ≫ (Over.map (sharp.map e.hom)).map
      ((exteriorProduct Z).map (overPointFunctor.map f)) ≫ isoB.hom =
      overPointFunctor.map (f ▷ K) := by
    apply Over.OverMorphism.ext
    change 𝟙 _ ≫ (f ▷ K) ≫ 𝟙 _ = f ▷ K
    rw [Category.comp_id, Category.id_comp]
  change IsCartesianEquivalence (overPointFunctor.map (f ▷ K))
  rw [← hcomm]
  exact (cartesianEquivalences (Δ[0] : SSet.{u})).comp_mem _ _
    (isCartesianEquivalence_of_isIso isoA.inv)
    ((cartesianEquivalences (Δ[0] : SSet.{u})).comp_mem _ _ hbase
      (isCartesianEquivalence_of_isIso isoB.hom))

/-- Exterior product on the left with a fixed marked simplicial set preserves
absolute Cartesian equivalences. -/
theorem absoluteCartesianEquivalences_whiskerLeft (K : MarkedSSet.{u})
    {A B : MarkedSSet.{u}} {f : A ⟶ B} (hf : absoluteCartesianEquivalences f) :
    absoluteCartesianEquivalences (K ◁ f) := by
  have hbraid : K ◁ f = (β_ K A).hom ≫ (f ▷ K) ≫ (β_ B K).hom := by
    rw [BraidedCategory.braiding_naturality_left, SymmetricCategory.symmetry_assoc]
  rw [hbraid]
  exact absoluteCartesianEquivalences.comp_mem _ _
    (absoluteCartesianEquivalences.of_isIso _)
    (absoluteCartesianEquivalences.comp_mem _ _ (absoluteCartesianEquivalences_whiskerRight hf K)
      (absoluteCartesianEquivalences.of_isIso _))

private def isColimit_mapArrow_of_preserves {C D J : Type*} [Category C] [Category D]
    [Category J] [HasColimitsOfShape J C] (G : C ⥤ D) {F : J ⥤ Arrow C} {c : Cocone F}
    (hc : IsColimit c) [PreservesColimitsOfShape J G] : IsColimit (G.mapArrow.mapCocone c) := by
  have hcL : IsColimit (G.mapCocone (Arrow.leftFunc.mapCocone c)) :=
    isColimitOfPreserves G (isColimitOfPreserves Arrow.leftFunc hc)
  have hcR : IsColimit (G.mapCocone (Arrow.rightFunc.mapCocone c)) :=
    isColimitOfPreserves G (isColimitOfPreserves Arrow.rightFunc hc)
  let mkL (s : Cocone (F ⋙ G.mapArrow)) : Cocone (F ⋙ Arrow.leftFunc ⋙ G) :=
    { pt := s.pt.left
      ι :=
        { app := fun j ↦ (s.ι.app j).left
          naturality := fun {j k} f ↦ by
            have h := congrArg CommaMorphism.left (s.ι.naturality f)
            simpa using h } }
  let mkR (s : Cocone (F ⋙ G.mapArrow)) : Cocone (F ⋙ Arrow.rightFunc ⋙ G) :=
    { pt := s.pt.right
      ι :=
        { app := fun j ↦ (s.ι.app j).right
          naturality := fun {j k} f ↦ by
            have h := congrArg CommaMorphism.right (s.ι.naturality f)
            simpa using h } }
  refine
    { desc := fun s ↦ Arrow.homMk (hcL.desc (mkL s)) (hcR.desc (mkR s)) (by
        apply hcL.hom_ext
        intro j
        have hL : G.map (c.ι.app j).left ≫ hcL.desc (mkL s) = (s.ι.app j).left :=
          hcL.fac (mkL s) j
        have hR : G.map (c.ι.app j).right ≫ hcR.desc (mkR s) = (s.ι.app j).right :=
          hcR.fac (mkR s) j
        have hw : (s.ι.app j).left ≫ s.pt.hom = G.map (F.obj j).hom ≫ (s.ι.app j).right :=
          Arrow.w (s.ι.app j)
        have hcw : G.map (c.ι.app j).left ≫ G.map c.pt.hom =
            G.map (F.obj j).hom ≫ G.map (c.ι.app j).right := by
          have h := congrArg G.map (Arrow.w (c.ι.app j))
          simpa only [Functor.map_comp, Functor.const_obj_obj] using h
        change G.map (c.ι.app j).left ≫ hcL.desc (mkL s) ≫ s.pt.hom =
          G.map (c.ι.app j).left ≫ G.map c.pt.hom ≫ hcR.desc (mkR s)
        rw [← Category.assoc, hL, ← Category.assoc, hcw, Category.assoc, hR]
        exact hw)
      fac := fun s j ↦ Arrow.hom_ext _ _ (hcL.fac (mkL s) j) (hcR.fac (mkR s) j)
      uniq := fun s m hm ↦ Arrow.hom_ext _ _
        (hcL.uniq (mkL s) m.left fun j ↦ congrArg CommaMorphism.left (hm j))
        (hcR.uniq (mkR s) m.right fun j ↦ congrArg CommaMorphism.right (hm j)) }

private theorem categoricalEquivalences_map_of_isColimit_filtered
    {C : Type*} [Category C] {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    [HasColimitsOfShape J C] (G : C ⥤ SSet.{u}) [PreservesColimitsOfShape J G]
    {F : J ⥤ Arrow C} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, categoricalEquivalences (G.map (F.obj j).hom)) :
    categoricalEquivalences (G.map c.pt.hom) := by
  let hc' : IsColimit (G.mapArrow.mapCocone c) := isColimit_mapArrow_of_preserves G hc
  exact categoricalEquivalences_of_isColimit_filtered (F := F ⋙ G.mapArrow)
    (c := G.mapArrow.mapCocone c) hc' (fun j ↦ hF j)

/-- Absolute Cartesian equivalences are closed under small filtered colimits of arrows. -/
theorem absoluteCartesianEquivalences_of_isColimit_filtered
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {F : J ⥤ Arrow MarkedSSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, absoluteCartesianEquivalences (F.obj j).hom) :
    absoluteCartesianEquivalences c.pt.hom := by
  change IsCartesianEquivalence (overPointFunctor.map c.pt.hom)
  rw [cartesianEquivalence_iff_finiteReplacementVertexFiber]
  intro s
  let e : overPointFunctor.{u}.IsEquivalence := overPointFunctor_isEquivalence
  let hP : PreservesColimitsOfShape J (finiteReplacementVertexFiber s) :=
    preservesColimitsOfShape_finiteReplacementVertexFiber s
  have : PreservesColimitsOfShape J (overPointFunctor ⋙ finiteReplacementVertexFiber s) :=
    comp_preservesColimitsOfShape overPointFunctor (finiteReplacementVertexFiber s)
  exact categoricalEquivalences_map_of_isColimit_filtered
    (overPointFunctor ⋙ finiteReplacementVertexFiber s) hc
    (fun j ↦ (cartesianEquivalence_iff_finiteReplacementVertexFiber
      (overPointFunctor.map (F.obj j).hom)).1 (hF j) s)

/-- Cobase change of an absolute Cartesian equivalence along a marked cofibration
is an absolute Cartesian equivalence (left properness of `MarkedSSet`). -/
theorem absoluteCartesianEquivalences_of_isPushout_of_cofibration
    {A B C D : MarkedSSet.{u}} {i : A ⟶ B} {j : A ⟶ C} {k : B ⟶ D} {l : C ⟶ D}
    (sq : IsPushout i j k l) (hi : cofibrations i) (hj : absoluteCartesianEquivalences j) :
    absoluteCartesianEquivalences k := by
  have : overPointFunctor.{u}.IsEquivalence := overPointFunctor_isEquivalence
  exact isCartesianEquivalence_of_isPushout_of_cofibration (sq.map overPointFunctor) hi hj

private theorem isPushout_changeLeft_marked {A B B' C : MarkedSSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (b : B ⟶ B') :
    IsPushout b (pushout.inl f g) (pushout.inl (f ≫ b) g)
      (pushout.map f g (f ≫ b) g b (𝟙 C) (𝟙 A) (by simp) (by simp)) := by
  let k := pushout.map f g (f ≫ b) g b (𝟙 C) (𝟙 A) (by simp) (by simp)
  have hs : IsPushout (f ≫ b) g (pushout.inl (f ≫ b) g) (pushout.inr f g ≫ k) := by
    simpa only [k, pushout.inr_desc, Category.id_comp] using IsPushout.of_hasPushout (f ≫ b) g
  apply hs.of_left _ (IsPushout.of_hasPushout f g)
  exact (pushout.inl_desc _ _ _).symm

private theorem isPushout_changeRight_marked {A B C C' : MarkedSSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (c : C ⟶ C') :
    IsPushout c (pushout.inr f g) (pushout.inr f (g ≫ c))
      (pushout.map f g f (g ≫ c) (𝟙 B) c (𝟙 A) (by simp) (by simp)) := by
  let k := pushout.map f g f (g ≫ c) (𝟙 B) c (𝟙 A) (by simp) (by simp)
  have hs : IsPushout (g ≫ c) f (pushout.inr f (g ≫ c)) (pushout.inl f g ≫ k) := by
    simpa only [k, pushout.inl_desc, Category.id_comp] using (IsPushout.of_hasPushout f (g ≫ c)).flip
  apply hs.of_left _ (IsPushout.of_hasPushout f g).flip
  exact (pushout.inr_desc _ _ _).symm

private theorem cofibrations_of_isPushout {A B C D : MarkedSSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPushout f g i j) (hf : cofibrations f) : cofibrations j := by
  have : Mono f.hom := (cofibrations_iff f).1 hf
  exact (cofibrations_iff j).2
    ((monomorphisms SSet.{u}).of_isPushout (sq.map forget).flip (inferInstance : Mono f.hom))

private theorem absoluteCartesianEquivalences_pushout_changeLeft {A B B' C : MarkedSSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (hg : cofibrations g) (b : B ⟶ B')
    (hb : absoluteCartesianEquivalences b) :
    absoluteCartesianEquivalences
      (pushout.map f g (f ≫ b) g b (𝟙 C) (𝟙 A) (by simp) (by simp)) :=
  absoluteCartesianEquivalences_of_isPushout_of_cofibration
    (isPushout_changeLeft_marked f g b).flip
    (cofibrations_of_isPushout (IsPushout.of_hasPushout f g).flip hg) hb

private theorem absoluteCartesianEquivalences_pushout_changeRight {A B C C' : MarkedSSet.{u}}
    (f : A ⟶ B) (hf : cofibrations f) (g : A ⟶ C) (c : C ⟶ C')
    (hc : absoluteCartesianEquivalences c) :
    absoluteCartesianEquivalences
      (pushout.map f g f (g ≫ c) (𝟙 B) c (𝟙 A) (by simp) (by simp)) :=
  absoluteCartesianEquivalences_of_isPushout_of_cofibration
    (isPushout_changeRight_marked f g c).flip
    (cofibrations_of_isPushout (IsPushout.of_hasPushout f g) hf) hc

private theorem isPushout_spanApex_marked {A A' B C : MarkedSSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (a : A ⟶ A') :
    let f₀ := pushout.inr f a
    let g₀ := pushout.inr g a
    IsPushout a (f ≫ pushout.inl f g) (f₀ ≫ pushout.inl f₀ g₀)
      (pushout.map f g f₀ g₀ (pushout.inl f a) (pushout.inl g a) a
        pushout.condition pushout.condition) := by
  intro f₀ g₀
  let j := pushout.map f g f₀ g₀ (pushout.inl f a) (pushout.inl g a) a
    pushout.condition pushout.condition
  have h : a ≫ f₀ ≫ pushout.inl f₀ g₀ = (f ≫ pushout.inl f g) ≫ j := by
    rw [Category.assoc, show (pushout.inl f g) ≫ j =
      (pushout.inl f a) ≫ pushout.inl f₀ g₀ from pushout.inl_desc _ _ _]
    rw [← Category.assoc a, ← pushout.condition, Category.assoc]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk h
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · let left := pushout.desc (pushout.inl f g ≫ s.inr) s.inl
        (by rw [← Category.assoc, ← s.condition])
    let right := pushout.desc (pushout.inr f g ≫ s.inr) s.inl
        (by rw [← Category.assoc, ← pushout.condition, ← s.condition])
    exact pushout.desc left right (by simp [left, right, f₀, g₀])
  · simp [f₀, g₀]
  · apply pushout.hom_ext <;> simp [j, f₀, g₀]
  · apply pushout.hom_ext
    · apply pushout.hom_ext
      · simpa [j, f₀, g₀, Category.assoc] using
          congrArg ((pushout.inl f g) ≫ ·) hm₂
      · simpa [f₀, g₀, Category.assoc] using hm₁
    · apply pushout.hom_ext
      · simpa [j, f₀, g₀, Category.assoc] using
          congrArg ((pushout.inr f g) ≫ ·) hm₂
      · have eq : g₀ ≫ pushout.inr f₀ g₀ = f₀ ≫ pushout.inl f₀ g₀ := pushout.condition.symm
        calc
          _ = (f₀ ≫ pushout.inl f₀ g₀) ≫ m := by
            change g₀ ≫ pushout.inr f₀ g₀ ≫ m = _
            rw [← Category.assoc, eq]
          _ = s.inl := hm₁
          _ = _ := by simp [f₀, g₀]

private theorem absoluteCartesianEquivalences_pushout_map_of_cofibration
    {A B C A' B' C' : MarkedSSet.{u}}
    (f : A ⟶ B) (hf : cofibrations f) (g : A ⟶ C) (hg : cofibrations g)
    (f' : A' ⟶ B') (hf' : cofibrations f') (g' : A' ⟶ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (eb : f ≫ b = a ≫ f') (ec : g ≫ c = a ≫ g')
    (ha : absoluteCartesianEquivalences a) (hb : absoluteCartesianEquivalences b)
    (hc : absoluteCartesianEquivalences c) :
    absoluteCartesianEquivalences (pushout.map f g f' g' b c a eb ec) := by
  let f₀ := pushout.inr f a
  let g₀ := pushout.inr g a
  let b₀ := pushout.desc b f' eb
  let c₀ := pushout.desc c g' ec
  have hinl : cofibrations (pushout.inl f g) :=
    cofibrations_of_isPushout (IsPushout.of_hasPushout f g).flip hg
  have hcomp_cof : cofibrations (f ≫ pushout.inl f g) :=
    cofibrations.comp_mem _ _ hf hinl
  have hg₀ : cofibrations g₀ :=
    cofibrations_of_isPushout (IsPushout.of_hasPushout g a) hg
  have ha₀ := absoluteCartesianEquivalences_of_isPushout_of_cofibration
    (isPushout_spanApex_marked f g a).flip hcomp_cof ha
  have hB := absoluteCartesianEquivalences_of_isPushout_of_cofibration
    (IsPushout.of_hasPushout f a) hf ha
  have hC := absoluteCartesianEquivalences_of_isPushout_of_cofibration
    (IsPushout.of_hasPushout g a) hg ha
  have hb₀ : absoluteCartesianEquivalences b₀ := by
    apply absoluteCartesianEquivalences.of_precomp (pushout.inl f a) _ hB
    simpa [b₀] using hb
  have hc₀ : absoluteCartesianEquivalences c₀ := by
    apply absoluteCartesianEquivalences.of_precomp (pushout.inl g a) _ hC
    simpa [c₀] using hc
  have hl := absoluteCartesianEquivalences_pushout_changeLeft f₀ g₀ hg₀ b₀ hb₀
  have hr := absoluteCartesianEquivalences_pushout_changeRight (f₀ ≫ b₀) (by
      have : f₀ ≫ b₀ = f' := pushout.inr_desc _ _ _
      rwa [this]) g₀ c₀ hc₀
  have hmid : absoluteCartesianEquivalences
      (pushout.map f₀ g₀ f' g' b₀ c₀ (𝟙 A') (by simp [b₀, f₀]) (by simp [c₀, g₀])) := by
    have heq : pushout.map f₀ g₀ f' g' b₀ c₀ (𝟙 A') (by simp [b₀, f₀]) (by simp [c₀, g₀]) =
        pushout.map f₀ g₀ (f₀ ≫ b₀) g₀ b₀ (𝟙 _) (𝟙 A') (by simp) (by simp) ≫
        pushout.map (f₀ ≫ b₀) g₀ (f₀ ≫ b₀) (g₀ ≫ c₀) (𝟙 B') c₀ (𝟙 A') (by simp) (by simp) ≫
        (pushout.congrHom (pushout.inr_desc b f' eb) (pushout.inr_desc c g' ec)).hom := by
      apply pushout.hom_ext <;> simp [f₀, g₀, b₀, c₀]
    rw [heq]
    exact absoluteCartesianEquivalences.comp_mem _ _ hl
      (absoluteCartesianEquivalences.comp_mem _ _ hr (absoluteCartesianEquivalences.of_isIso _))
  have htot : pushout.map f g f' g' b c a eb ec =
      pushout.map f g f₀ g₀ (pushout.inl f a) (pushout.inl g a) a
        pushout.condition pushout.condition ≫
      pushout.map f₀ g₀ f' g' b₀ c₀ (𝟙 A') (by simp [b₀, f₀]) (by simp [c₀, g₀]) := by
    apply pushout.hom_ext <;> simp [b₀, c₀, f₀, g₀]
  rw [htot]
  exact absoluteCartesianEquivalences.comp_mem _ _ ha₀ hmid

/-- Gluing lemma for `MarkedSSet`: a pointwise absolute Cartesian equivalence of
pushout spans induces an absolute Cartesian equivalence on their pushouts when
the left attaching map of each span is a cofibration. -/
theorem absoluteCartesianEquivalences_pushout_map_of_cofibration_left
    {A B C A' B' C' : MarkedSSet.{u}}
    (f : A ⟶ B) (hf : cofibrations f) (g : A ⟶ C)
    (f' : A' ⟶ B') (hf' : cofibrations f') (g' : A' ⟶ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (eb : f ≫ b = a ≫ f') (ec : g ≫ c = a ≫ g')
    (ha : absoluteCartesianEquivalences a) (hb : absoluteCartesianEquivalences b)
    (hc : absoluteCartesianEquivalences c) :
    absoluteCartesianEquivalences (pushout.map f g f' g' b c a eb ec) := by
  obtain ⟨M, hC, hW, _, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let : HomotopicalAlgebra.ModelCategory MarkedSSet.{u} := M
  let G := factorizationData (HomotopicalAlgebra.cofibrations MarkedSSet.{u})
    (HomotopicalAlgebra.trivialFibrations MarkedSSet.{u}) g
  let G' := factorizationData (HomotopicalAlgebra.cofibrations MarkedSSet.{u})
    (HomotopicalAlgebra.trivialFibrations MarkedSSet.{u}) g'
  have hGi : cofibrations G.i := hC ▸ G.hi
  have hG'i : cofibrations G'.i := hC ▸ G'.hi
  have hGp : absoluteCartesianEquivalences G.p := hW ▸ G.hp.2
  have hG'p : absoluteCartesianEquivalences G'.p := hW ▸ G'.hp.2
  have sq : CommSq (a ≫ G'.i) G.i G'.p (G.p ≫ c) := ⟨by
    calc
      (a ≫ G'.i) ≫ G'.p = a ≫ g' := by rw [Category.assoc, G'.fac]
      _ = g ≫ c := ec.symm
      _ = G.i ≫ G.p ≫ c := by rw [← Category.assoc, G.fac]⟩
  have : HomotopicalAlgebra.Cofibration G.i := (HomotopicalAlgebra.cofibration_iff _).2 G.hi
  have : HomotopicalAlgebra.Fibration G'.p := (HomotopicalAlgebra.fibration_iff _).2 G'.hp.1
  have : HomotopicalAlgebra.WeakEquivalence G'.p := (HomotopicalAlgebra.weakEquivalence_iff _).2 G'.hp.2
  let q := sq.lift
  have hq : absoluteCartesianEquivalences q :=
    absoluteCartesianEquivalences.of_postcomp q G'.p hG'p
      (by rw [show q ≫ G'.p = G.p ≫ c from sq.fac_right]
          exact absoluteCartesianEquivalences.comp_mem _ _ hGp hc)
  have mid := absoluteCartesianEquivalences_pushout_map_of_cofibration
    f hf G.i hGi f' hf' G'.i a b q eb sq.fac_left ha hb hq
  let lhs := pushout.map f G.i f g (𝟙 B) G.p (𝟙 A) (by simp) (by simp [G.fac])
  let rhs := pushout.map f' G'.i f' g' (𝟙 B') G'.p (𝟙 A') (by simp) (by simp [G'.fac])
  have hl : absoluteCartesianEquivalences lhs := by
    have heq : lhs = pushout.map f G.i f (G.i ≫ G.p) (𝟙 B) G.p (𝟙 A) (by simp) (by simp) ≫
        (pushout.congrHom rfl G.fac).hom := by
      apply pushout.hom_ext <;> simp [lhs]
    rw [heq]
    exact absoluteCartesianEquivalences.comp_mem _ _
      (absoluteCartesianEquivalences_pushout_changeRight f hf G.i G.p hGp)
      (absoluteCartesianEquivalences.of_isIso _)
  have hr : absoluteCartesianEquivalences rhs := by
    have heq : rhs = pushout.map f' G'.i f' (G'.i ≫ G'.p) (𝟙 B') G'.p (𝟙 A') (by simp) (by simp) ≫
        (pushout.congrHom rfl G'.fac).hom := by
      apply pushout.hom_ext <;> simp [rhs]
    rw [heq]
    exact absoluteCartesianEquivalences.comp_mem _ _
      (absoluteCartesianEquivalences_pushout_changeRight f' hf' G'.i G'.p hG'p)
      (absoluteCartesianEquivalences.of_isIso _)
  apply absoluteCartesianEquivalences.of_precomp lhs _ hl
  have compare : lhs ≫ pushout.map f g f' g' b c a eb ec =
      pushout.map f G.i f' G'.i b q a eb sq.fac_left ≫ rhs := by
    apply pushout.hom_ext
    · simp [lhs, rhs]
    · simp [lhs, rhs]
      simpa only [Category.assoc] using congrArg (· ≫ pushout.inr f' g') sq.fac_right.symm
  rw [compare]
  exact absoluteCartesianEquivalences.comp_mem _ _ mid hr

/-- General cube lemma for any two pushout squares in `MarkedSSet` whose top
arrows are cofibrations. -/
theorem absoluteCartesianEquivalences_of_isPushout_cube
    {A B C D A' B' C' D' : MarkedSSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {i' : B' ⟶ D'} {j' : C' ⟶ D'}
    (h1 : IsPushout f g i j) (h2 : IsPushout f' g' i' j')
    (hf : cofibrations f) (hf' : cofibrations f')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'}
    (eb : f ≫ b = a ≫ f') (ec : g ≫ c = a ≫ g')
    (hi : i ≫ d = b ≫ i') (hj : j ≫ d = c ≫ j')
    (ha : absoluteCartesianEquivalences a) (hb : absoluteCartesianEquivalences b)
    (hc : absoluteCartesianEquivalences c) :
    absoluteCartesianEquivalences d := by
  let m := pushout.map f g f' g' b c a eb ec
  have hm := absoluteCartesianEquivalences_pushout_map_of_cofibration_left
    f hf g f' hf' g' a b c eb ec ha hb hc
  have hd : h1.isoPushout.inv ≫ d = m ≫ h2.isoPushout.inv := by
    apply pushout.hom_ext
    · rw [← Category.assoc, h1.inl_isoPushout_inv, hi,
        ← Category.assoc, show pushout.inl f g ≫ m = b ≫ pushout.inl f' g' from
          pushout.inl_desc _ _ _, Category.assoc, h2.inl_isoPushout_inv]
    · rw [← Category.assoc, h1.inr_isoPushout_inv, hj,
        ← Category.assoc, show pushout.inr f g ≫ m = c ≫ pushout.inr f' g' from
          pushout.inr_desc _ _ _, Category.assoc, h2.inr_isoPushout_inv]
  exact absoluteCartesianEquivalences.of_precomp h1.isoPushout.inv d
    (absoluteCartesianEquivalences.of_isIso _)
    (hd.symm ▸ absoluteCartesianEquivalences.comp_mem _ _ hm
      (absoluteCartesianEquivalences.of_isIso _))

/-- Any map out of the initial marked simplicial set is a cofibration. -/
private theorem cofibrations_initial_to (X : MarkedSSet.{u}) :
    cofibrations (initial.to X) := by
  change Mono (initial.to X).hom
  have hI : IsInitial ((⊥_ MarkedSSet.{u}).obj) :=
    initialIsInitial.isInitialObj forget (⊥_ MarkedSSet.{u})
  exact ⟨fun g h _ ↦ hI.strict_hom_ext g h⟩

/-- Binary coproducts of absolute Cartesian equivalences are absolute Cartesian equivalences. -/
theorem absoluteCartesianEquivalences_coprod_map {A B A' B' : MarkedSSet.{u}}
    (a : A ⟶ A') (b : B ⟶ B')
    (ha : absoluteCartesianEquivalences a) (hb : absoluteCartesianEquivalences b) :
    absoluteCartesianEquivalences (coprod.map a b) := by
  have h1 : IsPushout (initial.to A) (initial.to B) coprod.inl coprod.inr :=
    IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (initialIsInitial.hom_ext _ _)
      (fun s ↦ coprod.desc s.inl s.inr)
      (fun s ↦ coprod.inl_desc _ _) (fun s ↦ coprod.inr_desc _ _)
      (fun s m hm1 hm2 ↦ coprod.hom_ext (hm1.trans (coprod.inl_desc _ _).symm)
        (hm2.trans (coprod.inr_desc _ _).symm)))
  have h2 : IsPushout (initial.to A') (initial.to B') coprod.inl coprod.inr :=
    IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (initialIsInitial.hom_ext _ _)
      (fun s ↦ coprod.desc s.inl s.inr)
      (fun s ↦ coprod.inl_desc _ _) (fun s ↦ coprod.inr_desc _ _)
      (fun s m hm1 hm2 ↦ coprod.hom_ext (hm1.trans (coprod.inl_desc _ _).symm)
        (hm2.trans (coprod.inr_desc _ _).symm)))
  exact absoluteCartesianEquivalences_of_isPushout_cube h1 h2
    (cofibrations_initial_to A) (cofibrations_initial_to A')
    (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
    (by simp) (by simp) (absoluteCartesianEquivalences.of_isIso (𝟙 _)) ha hb

private def sigmaInsertIso {I : Type u} [DecidableEq I] (X : I → MarkedSSet.{u}) (x : I) (s : Finset I)
    (hx : x ∉ s) :
    X x ⨿ (∐ fun i : s ↦ X i.1) ≅ ∐ fun i : (insert x s : Finset I) ↦ X i.1 where
  hom := coprod.desc
    (Limits.Sigma.ι (fun i : (insert x s : Finset I) ↦ X i.1) ⟨x, Finset.mem_insert_self x s⟩)
    (Limits.Sigma.desc fun i : s ↦ Limits.Sigma.ι (fun j : (insert x s : Finset I) ↦ X j.1)
      ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  inv := Limits.Sigma.desc fun i : (insert x s : Finset I) ↦
    if h : i.1 = x then eqToHom (congrArg X h) ≫ coprod.inl
    else Limits.Sigma.ι (fun j : s ↦ X j.1)
      ⟨i.1, (Finset.mem_insert.1 i.2).resolve_left h⟩ ≫ coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext
    · simp
    · apply Limits.Sigma.hom_ext
      intro i
      have hne : i.1 ≠ x := fun h ↦ hx (h ▸ i.2)
      simp [hne]
  inv_hom_id := by
    apply Limits.Sigma.hom_ext
    intro i
    by_cases h : i.1 = x
    · cases i with
      | mk val mem =>
        dsimp at h
        subst h
        simp
    · simp [h]

set_option backward.isDefEq.respectTransparency true in
private theorem absoluteCartesianEquivalences_sigmaMap_finset {I : Type u}
    {A B : I → MarkedSSet.{u}} (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, absoluteCartesianEquivalences (f i)) (s : Finset I) :
    absoluteCartesianEquivalences (Limits.Sigma.map (fun i : s ↦ f i.1)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hI₁ : IsInitial (∐ fun i : (∅ : Finset I) ↦ A i.1) :=
      IsInitial.ofUniqueHom (fun _ ↦ Limits.Sigma.desc fun i ↦ False.elim (Finset.notMem_empty _ i.2))
        (fun _ _ ↦ Limits.Sigma.hom_ext _ _ fun i ↦ False.elim (Finset.notMem_empty _ i.2))
    have hI₂ : IsInitial (∐ fun i : (∅ : Finset I) ↦ B i.1) :=
      IsInitial.ofUniqueHom (fun _ ↦ Limits.Sigma.desc fun i ↦ False.elim (Finset.notMem_empty _ i.2))
        (fun _ _ ↦ Limits.Sigma.hom_ext _ _ fun i ↦ False.elim (Finset.notMem_empty _ i.2))
    have : IsIso (Limits.Sigma.map (fun i : (∅ : Finset I) ↦ f i.1)) :=
      ⟨⟨hI₂.to _, hI₁.hom_ext _ _, hI₂.hom_ext _ _⟩⟩
    exact absoluteCartesianEquivalences.of_isIso _
  | @insert x s hx ih =>
    let isoA := sigmaInsertIso A x s hx
    let isoB := sigmaInsertIso B x s hx
    have hcomm : isoA.hom ≫ Limits.Sigma.map (fun i : (insert x s : Finset I) ↦ f i.1) =
        coprod.map (f x) (Limits.Sigma.map fun i : s ↦ f i.1) ≫ isoB.hom := by
      apply coprod.hom_ext
      · simp [isoA, isoB, sigmaInsertIso]
      · apply Limits.Sigma.hom_ext
        intro i
        simp [isoA, isoB, sigmaInsertIso]
    have hcop := absoluteCartesianEquivalences_coprod_map (f x)
      (Limits.Sigma.map fun i : s ↦ f i.1) (hf x) ih
    have : IsIso isoA.hom := Iso.isIso_hom isoA
    have : IsIso isoB.hom := Iso.isIso_hom isoB
    apply absoluteCartesianEquivalences.of_precomp isoA.hom _
      (absoluteCartesianEquivalences.of_isIso isoA.hom)
    rw [hcomm]
    exact absoluteCartesianEquivalences.comp_mem _ _ hcop
      (absoluteCartesianEquivalences.of_isIso isoB.hom)

private abbrev sigmaFinsetObjDiag {I : Type u} (X : I → MarkedSSet.{u}) :
    Finset I ⥤ MarkedSSet.{u} where
  obj s := ∐ fun i : s ↦ X i.1
  map {s t} h := Limits.Sigma.desc fun i : s ↦
    Limits.Sigma.ι (fun j : t ↦ X j.1) ⟨i.1, leOfHom h i.2⟩
  map_id _ := by apply Limits.Sigma.hom_ext; intro i; simp
  map_comp _ _ := by apply Limits.Sigma.hom_ext; intro i; simp

private abbrev sigmaFinsetArrowDiag {I : Type u} {A B : I → MarkedSSet.{u}}
    (f : ∀ i, A i ⟶ B i) : Finset I ⥤ Arrow MarkedSSet.{u} where
  obj s := Arrow.mk (Limits.Sigma.map (fun i : s ↦ f i.1))
  map {s t} h := Arrow.homMk ((sigmaFinsetObjDiag A).map h) ((sigmaFinsetObjDiag B).map h) (by
    apply Limits.Sigma.hom_ext
    intro i
    dsimp [sigmaFinsetObjDiag]
    simp)
  map_id s := Arrow.hom_ext _ _ ((sigmaFinsetObjDiag A).map_id s) ((sigmaFinsetObjDiag B).map_id s)
  map_comp h₁ h₂ := Arrow.hom_ext _ _
    ((sigmaFinsetObjDiag A).map_comp h₁ h₂) ((sigmaFinsetObjDiag B).map_comp h₁ h₂)

private abbrev sigmaFinsetCocone {I : Type u} {A B : I → MarkedSSet.{u}}
    (f : ∀ i, A i ⟶ B i) : Cocone (sigmaFinsetArrowDiag f) where
  pt := Arrow.mk (Limits.Sigma.map f)
  ι :=
    { app := fun s ↦ Arrow.homMk
        (Limits.Sigma.desc fun i : s ↦ Limits.Sigma.ι A i.1)
        (Limits.Sigma.desc fun i : s ↦ Limits.Sigma.ι B i.1)
        (by
          apply Limits.Sigma.hom_ext
          intro i
          dsimp [sigmaFinsetArrowDiag]
          simp)
      naturality := fun {s t} h ↦ Arrow.hom_ext _ _
        (by apply Limits.Sigma.hom_ext; intro i; dsimp [sigmaFinsetArrowDiag, sigmaFinsetObjDiag]; simp)
        (by apply Limits.Sigma.hom_ext; intro i; dsimp [sigmaFinsetArrowDiag, sigmaFinsetObjDiag]; simp) }

set_option backward.isDefEq.respectTransparency true in
private def isColimit_sigmaFinsetCocone {I : Type u} {A B : I → MarkedSSet.{u}}
    (f : ∀ i, A i ⟶ B i) : IsColimit (sigmaFinsetCocone f) := by
  let descL (s : Cocone (sigmaFinsetArrowDiag f)) : (∐ A) ⟶ s.pt.left :=
    Limits.Sigma.desc fun i ↦
      Limits.Sigma.ι (fun j : ({i} : Finset I) ↦ A j.1) ⟨i, Finset.mem_singleton_self i⟩ ≫
        (s.ι.app {i}).left
  let descR (s : Cocone (sigmaFinsetArrowDiag f)) : (∐ B) ⟶ s.pt.right :=
    Limits.Sigma.desc fun i ↦
      Limits.Sigma.ι (fun j : ({i} : Finset I) ↦ B j.1) ⟨i, Finset.mem_singleton_self i⟩ ≫
        (s.ι.app {i}).right
  refine
    { desc := fun s ↦ Arrow.homMk (descL s) (descR s) (by
        apply Limits.Sigma.hom_ext
        intro i
        have hmap₁ : Limits.Sigma.ι (fun j : ({i} : Finset I) ↦ A j.1)
            ⟨i, Finset.mem_singleton_self i⟩ ≫ ((sigmaFinsetArrowDiag f).obj {i}).hom =
            f i ≫ Limits.Sigma.ι (fun j : ({i} : Finset I) ↦ B j.1)
              ⟨i, Finset.mem_singleton_self i⟩ := by
          simp [sigmaFinsetArrowDiag]
        have hmap₂ : Limits.Sigma.ι A i ≫ (sigmaFinsetCocone f).pt.hom = f i ≫ Limits.Sigma.ι B i := by
          simp [sigmaFinsetCocone]
        have hw : (s.ι.app {i}).left ≫ s.pt.hom = ((sigmaFinsetArrowDiag f).obj {i}).hom ≫ (s.ι.app {i}).right :=
          Arrow.w (s.ι.app {i})
        change (Limits.Sigma.ι A i ≫ descL s) ≫ s.pt.hom =
          Limits.Sigma.ι A i ≫ (sigmaFinsetCocone f).pt.hom ≫ descR s
        dsimp only [descL, descR]
        rw [Limits.Sigma.ι_comp_desc, ← Category.assoc, hmap₂, Category.assoc (f i),
          Limits.Sigma.ι_comp_desc, Category.assoc, hw, ← Category.assoc, hmap₁,
          Category.assoc])
      fac := fun s t ↦ by
        apply Arrow.hom_ext
        · apply Limits.Sigma.hom_ext
          intro i
          change (Limits.Sigma.ι (fun j : t ↦ A j.1) i ≫
            Limits.Sigma.desc fun j : t ↦ Limits.Sigma.ι A j.1) ≫ descL s = _
          rw [Limits.Sigma.ι_comp_desc]
          dsimp only [descL]
          rw [Limits.Sigma.ι_comp_desc]
          have hle : ({i.1} : Finset I) ≤ t := Finset.singleton_subset_iff.2 i.2
          have hw := congrArg Arrow.Hom.left (s.w (homOfLE hle))
          rw [← hw]
          change Limits.Sigma.ι (fun j : ({i.1} : Finset I) ↦ A j.1) ⟨i.1, _⟩ ≫
            (Limits.Sigma.desc fun j : ({i.1} : Finset I) ↦
              Limits.Sigma.ι (fun k : t ↦ A k.1) ⟨j.1, hle j.2⟩) ≫ (s.ι.app t).left = _
          rw [Limits.Sigma.ι_comp_desc_assoc]
        · apply Limits.Sigma.hom_ext
          intro i
          change (Limits.Sigma.ι (fun j : t ↦ B j.1) i ≫
            Limits.Sigma.desc fun j : t ↦ Limits.Sigma.ι B j.1) ≫ descR s = _
          rw [Limits.Sigma.ι_comp_desc]
          dsimp only [descR]
          rw [Limits.Sigma.ι_comp_desc]
          have hle : ({i.1} : Finset I) ≤ t := Finset.singleton_subset_iff.2 i.2
          have hw := congrArg Arrow.Hom.right (s.w (homOfLE hle))
          rw [← hw]
          change Limits.Sigma.ι (fun j : ({i.1} : Finset I) ↦ B j.1) ⟨i.1, _⟩ ≫
            (Limits.Sigma.desc fun j : ({i.1} : Finset I) ↦
              Limits.Sigma.ι (fun k : t ↦ B k.1) ⟨j.1, hle j.2⟩) ≫ (s.ι.app t).right = _
          rw [Limits.Sigma.ι_comp_desc_assoc]
      uniq := fun s m hm ↦ by
        apply Arrow.hom_ext
        · apply Limits.Sigma.hom_ext
          intro i
          change Limits.Sigma.ι A i ≫ m.left = Limits.Sigma.ι A i ≫ descL s
          dsimp only [descL]
          rw [Limits.Sigma.ι_comp_desc]
          have h := congrArg Arrow.Hom.left (hm {i})
          rw [← h]
          change _ = Limits.Sigma.ι (fun j : ({i} : Finset I) ↦ A j.1) ⟨i, _⟩ ≫
            (Limits.Sigma.desc fun j : ({i} : Finset I) ↦ Limits.Sigma.ι A j.1) ≫ m.left
          rw [Limits.Sigma.ι_comp_desc_assoc]
        · apply Limits.Sigma.hom_ext
          intro i
          change Limits.Sigma.ι B i ≫ m.right = Limits.Sigma.ι B i ≫ descR s
          dsimp only [descR]
          rw [Limits.Sigma.ι_comp_desc]
          have h := congrArg Arrow.Hom.right (hm {i})
          rw [← h]
          change _ = Limits.Sigma.ι (fun j : ({i} : Finset I) ↦ B j.1) ⟨i, _⟩ ≫
            (Limits.Sigma.desc fun j : ({i} : Finset I) ↦ Limits.Sigma.ι B j.1) ≫ m.right
          rw [Limits.Sigma.ι_comp_desc_assoc] }

set_option backward.isDefEq.respectTransparency true in
/-- Small coproducts of absolute Cartesian equivalences are absolute Cartesian equivalences. -/
theorem absoluteCartesianEquivalences_sigmaMap {I : Type u} {A B : I → MarkedSSet.{u}}
    (f : ∀ i, A i ⟶ B i) (hf : ∀ i, absoluteCartesianEquivalences (f i)) :
    absoluteCartesianEquivalences (Limits.Sigma.map f) := by
  classical
  let instF : CategoryTheory.IsFiltered (Finset I) :=
    { cocone_objs := fun s t ↦
        ⟨s ∪ t, homOfLE Finset.subset_union_left, homOfLE Finset.subset_union_right, trivial⟩
      cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := ⟨∅⟩ }
  exact @absoluteCartesianEquivalences_of_isColimit_filtered (Finset I) _ instF
    (sigmaFinsetArrowDiag f) (sigmaFinsetCocone f) (isColimit_sigmaFinsetCocone f)
    (fun s ↦ absoluteCartesianEquivalences_sigmaMap_finset f hf s)

end MarkedSSet

/-! ### Projective (trivial) cofibrations and free diagrams -/

namespace MarkedSimplicialPresheafDiagram

variable {B D : SmallSimplicialCategory.{u}}

/-! The free marked diagram functor `freeMarkedDiagramFunctor x ⊣ evaluateAt x` is `main`'s
(`MarkedStraighteningExtension`). We only record computation rules for it. -/

private theorem freeMarkedPresheaf_action (x : B) (A : MarkedSSet.{u}) (y z : B) :
    (freeMarkedPresheaf x A).action y z =
      (α_ (y ⟶[SSet.{u}] z) (z ⟶[SSet.{u}] x) A.obj).inv ≫ (eComp SSet.{u} y z x ▷ A.obj) :=
  freeMarkedDiagram_action x A y z

theorem freeMarkedDiagramFunctor_obj_value (x : B) (A : MarkedSSet.{u}) (y : B) :
    ((freeMarkedDiagramFunctor x).obj A).value y =
      MarkedSSet.sharp.obj (y ⟶[SSet.{u}] x) ⊗ A :=
  rfl

private theorem freeMarkedDiagramFunctor_map_component_hom (x : B) {A C : MarkedSSet.{u}}
    (f : A ⟶ C) (y : B) :
    SimplicialPresheafDiagram.component ((freeMarkedDiagramFunctor x).map f).hom y =
      (y ⟶[SSet.{u}] x) ◁ f.hom := by
  change SimplicialPresheaf.Transformation.mapValue (freeMarkedDiagramMap x f).hom y = _
  dsimp only [freeMarkedDiagramMap]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ y

theorem freeMarkedDiagramFunctor_map_component (x : B) {A C : MarkedSSet.{u}} (f : A ⟶ C)
    (y : B) :
    component ((freeMarkedDiagramFunctor x).map f) y =
      eqToHom (freeMarkedDiagramFunctor_obj_value x A y) ≫
        (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] x) ◁ f) ≫
        eqToHom (freeMarkedDiagramFunctor_obj_value x C y).symm := by
  apply MarkedSSet.hom_ext
  have h1 : (eqToHom (freeMarkedDiagramFunctor_obj_value x A y)).hom = 𝟙 _ :=
    (eqToHom_hom_eq_id (freeMarkedDiagramFunctor_obj_value x A y)).trans (eqToHom_refl _ rfl)
  have h2 : (eqToHom (freeMarkedDiagramFunctor_obj_value x C y).symm).hom = 𝟙 _ :=
    (eqToHom_hom_eq_id (freeMarkedDiagramFunctor_obj_value x C y).symm).trans
      (eqToHom_refl _ rfl)
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, h1, h2, Category.comp_id, Category.id_comp,
    MarkedSSet.whiskerLeft_hom, component_hom]
  exact freeMarkedDiagramFunctor_map_component_hom x f y

/-- The transpose of `α : free x A ⟶ G` under `freeMarkedDiagramAdjunction x`, on underlying
simplicial sets. -/
theorem freeMarkedDiagramAdjunction_homEquiv_hom (x : B) (A : MarkedSSet.{u})
    (G : MarkedSimplicialPresheafDiagram B) (α : (freeMarkedDiagramFunctor x).obj A ⟶ G) :
    ((freeMarkedDiagramAdjunction x).homEquiv A G α).hom =
      (λ_ A.obj).inv ≫ (eId SSet.{u} x ▷ A.obj) ≫
        SimplicialPresheafDiagram.component α.hom x := by
  change (freeMarkedDiagramUnit x A ≫ component α x).hom = _
  rw [MarkedSSet.comp_hom, component_hom, ← Category.assoc]
  congr 1

/-- Enriched left Kan extension sends the free diagram at `x` to the free diagram at `i x`.
It agrees with `main`'s `extendFreeMarkedEvaluationIso` under the canonical identification of
`main`'s two free functors (`extendFreeIso_hom_eq` in `MarkedStraighteningProductCorollaries`). -/
def extendFreeIso (i : B ⟶ D) (x : B) :
    freeMarkedDiagramFunctor x ⋙ extend i ≅ freeMarkedDiagramFunctor (i.obj x) :=
  ((freeMarkedDiagramAdjunction x).comp (extendAdjunction i)).leftAdjointUniq
    (freeMarkedDiagramAdjunction (i.obj x))

end MarkedSimplicialPresheafDiagram

/-! ### The natural comparison morphism `s_{M, M'}` of HTT Proposition 3.2.1.13 -/

section ProductComparison

variable {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B) (φ' : coherentRealization.obj S' ⟶ B')

/-- Projection of the exterior product `M × M'` in the marked slice onto the first factor
over `S` via `Over.map (fst S S')♯`. -/
def markedExteriorProductFst (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    (Over.map (MarkedSSet.sharp.map (fst S S'))).obj ((MarkedSSet.exteriorProduct M').obj M) ⟶ M :=
  Over.homMk (fst M.left M'.left) (by
    apply MarkedSSet.hom_ext
    change fst M.left.obj M'.left.obj ≫ M.hom.hom = (M.hom.hom ⊗ₘ M'.hom.hom) ≫ fst S S'
    exact (tensorHom_fst M.hom.hom M'.hom.hom).symm)

/-- Projection of the exterior product `M × M'` in the marked slice onto the second factor
over `S'` via `Over.map (snd S S')♯`. -/
def markedExteriorProductSnd (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    (Over.map (MarkedSSet.sharp.map (snd S S'))).obj ((MarkedSSet.exteriorProduct M').obj M) ⟶ M' :=
  Over.homMk (snd M.left M'.left) (by
    apply MarkedSSet.hom_ext
    change snd M.left.obj M'.left.obj ≫ M'.hom.hom = (M.hom.hom ⊗ₘ M'.hom.hom) ≫ snd S S'
    exact (tensorHom_snd M.hom.hom M'.hom.hom).symm)

private def straighteningLabelEqIso {T : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    {ψ₁ ψ₂ : coherentRealization.obj T ⟶ C} (h : ψ₁ = ψ₂) :
    coherentMarkedStraighteningFunctor ψ₁ ≅ coherentMarkedStraighteningFunctor ψ₂ :=
  eqToIso (congrArg coherentMarkedStraighteningFunctor h)

private def straighteningProdFirstCoord (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj
        ((MarkedSSet.exteriorProduct M').obj M) ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₁ B B')).obj
        ((coherentMarkedStraighteningFunctor φ).obj M) := by
  let P := (MarkedSSet.exteriorProduct M').obj M
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
      coherentRealization.map (fst S S') ≫ φ :=
    SimplicialCategoryProduct.pair_π₁ _ _
  let step1 : (MarkedSimplicialPresheafDiagram.extend (SimplicialCategoryProduct.π₁ B B')).obj
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj P) ⟶
      (coherentMarkedStraighteningFunctor (coherentRealization.map (fst S S') ≫ φ)).obj P :=
    (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
      (SimplicialCategoryProduct.π₁ B B')).inv.app P ≫
      (straighteningLabelEqIso hlabel).hom.app P
  let step2 : (coherentMarkedStraighteningFunctor (coherentRealization.map (fst S S') ≫ φ)).obj P ⟶
      (coherentMarkedStraighteningFunctor φ).obj M :=
    (coherentMarkedStraighteningSourceChange (fst S S') φ).inv.app P ≫
      (coherentMarkedStraighteningFunctor φ).map (markedExteriorProductFst M M')
  exact (MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₁ B B')).homEquiv
    _ _ (step1 ≫ step2)

private def straighteningProdSecondCoord (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj
        ((MarkedSSet.exteriorProduct M').obj M) ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₂ B B')).obj
        ((coherentMarkedStraighteningFunctor φ').obj M') := by
  let P := (MarkedSSet.exteriorProduct M').obj M
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
      coherentRealization.map (snd S S') ≫ φ' :=
    SimplicialCategoryProduct.pair_π₂ _ _
  let step1 : (MarkedSimplicialPresheafDiagram.extend (SimplicialCategoryProduct.π₂ B B')).obj
      ((coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj P) ⟶
      (coherentMarkedStraighteningFunctor (coherentRealization.map (snd S S') ≫ φ')).obj P :=
    (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
      (SimplicialCategoryProduct.π₂ B B')).inv.app P ≫
      (straighteningLabelEqIso hlabel).hom.app P
  let step2 : (coherentMarkedStraighteningFunctor (coherentRealization.map (snd S S') ≫ φ')).obj P ⟶
      (coherentMarkedStraighteningFunctor φ').obj M' :=
    (coherentMarkedStraighteningSourceChange (snd S S') φ').inv.app P ≫
      (coherentMarkedStraighteningFunctor φ').map (markedExteriorProductSnd M M')
  exact (MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₂ B B')).homEquiv
    _ _ (step1 ≫ step2)

/-- The natural comparison morphism
`s_{M, M'} : St⁺_{φ ⊠ φ'}(M × M') ⟶ St⁺_φ(M) ⊠ St⁺_{φ'}(M')`
of **HTT Proposition 3.2.1.13** (April 9, 2017, printed p. 176,
[PDF p. 194](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194)). -/
def coherentMarkedStraighteningProductComparison
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj
        ((MarkedSSet.exteriorProduct M').obj M) ⟶
      MarkedSimplicialPresheafDiagram.exteriorProduct
        ((coherentMarkedStraighteningFunctor φ).obj M)
        ((coherentMarkedStraighteningFunctor φ').obj M') :=
  MarkedSimplicialPresheafDiagram.exteriorProductLift
    (straighteningProdFirstCoord φ φ' M M')
    (straighteningProdSecondCoord φ φ' M M')

private theorem straighteningProdFirstCoord_natural_left
    {M N : MarkedSSetOver S} (f : M ⟶ N) (M' : MarkedSSetOver S') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
        ((MarkedSSet.exteriorProduct M').map f) ≫
      straighteningProdFirstCoord φ φ' N M' =
    straighteningProdFirstCoord φ φ' M M' ≫
      (MarkedSimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₁ B B')).map
        ((coherentMarkedStraighteningFunctor φ).map f) := by
  let adj := MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₁ B B')
  let m := (MarkedSSet.exteriorProduct M').map f
  apply (adj.homEquiv _ _).symm.injective
  unfold straighteningProdFirstCoord
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
      coherentRealization.map (fst S S') ≫ φ :=
    SimplicialCategoryProduct.pair_π₁ _ _
  have h1 := (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
    (SimplicialCategoryProduct.π₁ B B')).inv.naturality m
  have h2 := (straighteningLabelEqIso hlabel).hom.naturality m
  have h3 := (coherentMarkedStraighteningSourceChange (fst S S') φ).inv.naturality m
  have h4 : (Over.map (MarkedSSet.sharp.map (fst S S'))).map m ≫ markedExteriorProductFst N M' =
      markedExteriorProductFst M M' ≫ f := by
    apply Over.OverMorphism.ext
    change (f.left ▷ M'.left) ≫ fst N.left M'.left = fst M.left M'.left ≫ f.left
    exact whiskerRight_fst f.left M'.left
  dsimp only [Functor.comp_map] at h1 h3
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, ← Functor.map_comp, h4, Functor.map_comp]

private theorem straighteningProdSecondCoord_natural_left
    {M N : MarkedSSetOver S} (f : M ⟶ N) (M' : MarkedSSetOver S') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
        ((MarkedSSet.exteriorProduct M').map f) ≫
      straighteningProdSecondCoord φ φ' N M' =
    straighteningProdSecondCoord φ φ' M M' := by
  let adj := MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₂ B B')
  let m := (MarkedSSet.exteriorProduct M').map f
  apply (adj.homEquiv _ _).symm.injective
  unfold straighteningProdSecondCoord
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
      coherentRealization.map (snd S S') ≫ φ' :=
    SimplicialCategoryProduct.pair_π₂ _ _
  have h1 := (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
    (SimplicialCategoryProduct.π₂ B B')).inv.naturality m
  have h2 := (straighteningLabelEqIso hlabel).hom.naturality m
  have h3 := (coherentMarkedStraighteningSourceChange (snd S S') φ').inv.naturality m
  have h4 : (Over.map (MarkedSSet.sharp.map (snd S S'))).map m ≫ markedExteriorProductSnd N M' =
      markedExteriorProductSnd M M' := by
    apply Over.OverMorphism.ext
    change (f.left ▷ M'.left) ≫ snd N.left M'.left = snd M.left M'.left
    exact whiskerRight_snd f.left M'.left
  dsimp only [Functor.comp_map] at h1 h3
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, ← Functor.map_comp, h4]

/-- Naturality of `s_{M, M'}` in the first variable `M`. -/
theorem coherentMarkedStraighteningProductComparison_natural_left
    {M N : MarkedSSetOver S} (f : M ⟶ N) (M' : MarkedSSetOver S') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
        ((MarkedSSet.exteriorProduct M').map f) ≫
      coherentMarkedStraighteningProductComparison φ φ' N M' =
    coherentMarkedStraighteningProductComparison φ φ' M M' ≫
      MarkedSimplicialPresheafDiagram.exteriorProductMap
        ((coherentMarkedStraighteningFunctor φ).map f) (𝟙 _) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  rw [← MarkedSimplicialPresheafDiagram.component_hom,
    ← MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.exteriorProductMap_component]
  apply congrArg MarkedSSet.Hom.hom
  apply CartesianMonoidalCategory.hom_ext
    (X := ((coherentMarkedStraighteningFunctor φ).obj N).value x.1)
    (Y := ((coherentMarkedStraighteningFunctor φ').obj M').value x.2)
  · simp only [Category.assoc, tensorHom_fst, coherentMarkedStraighteningProductComparison]
    rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst,
      ← Category.assoc (MarkedSimplicialPresheafDiagram.component
        (MarkedSimplicialPresheafDiagram.exteriorProductLift _ _) x),
      MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst,
      Category.assoc]
    apply MarkedSSet.hom_ext
    have h1 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom x)
      (straighteningProdFirstCoord_natural_left φ φ' f M')
    change SimplicialPresheafDiagram.component (_ ≫ _) x =
      SimplicialPresheafDiagram.component (_ ≫ _) x at h1
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp] at h1
    have heq₁ : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₁ B B') ((coherentMarkedStraighteningFunctor φ).obj N) x)).hom = 𝟙 _ :=
      (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
    have heq₂ : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₁ B B') ((coherentMarkedStraighteningFunctor φ).obj M) x)).hom = 𝟙 _ :=
      (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
    simp only [MarkedSSet.comp_hom, heq₁, heq₂, Category.comp_id,
      MarkedSimplicialPresheafDiagram.component_hom]
    exact h1.trans (congrArg (_ ≫ ·) (SimplicialPresheafDiagram.restrict_component _ _ x))
  · simp only [Category.assoc, tensorHom_snd, MarkedSimplicialPresheafDiagram.component_id,
      Category.comp_id, coherentMarkedStraighteningProductComparison]
    rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd,
      MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd]
    apply MarkedSSet.hom_ext
    have h2 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom x)
      (straighteningProdSecondCoord_natural_left φ φ' f M')
    change SimplicialPresheafDiagram.component (_ ≫ _) x = _ at h2
    rw [SimplicialPresheafDiagram.component_comp] at h2
    have heq : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₂ B B') ((coherentMarkedStraighteningFunctor φ').obj M') x)).hom = 𝟙 _ :=
      (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
    simp only [MarkedSSet.comp_hom, heq, Category.comp_id,
      MarkedSimplicialPresheafDiagram.component_hom]
    exact h2

/-- Map on `M × M'` induced by a map `g : M' ⟶ N'` in the second variable. -/
def markedExteriorProductMapRight (M : MarkedSSetOver S)
    {M' N' : MarkedSSetOver S'} (g : M' ⟶ N') :
    (MarkedSSet.exteriorProduct M').obj M ⟶ (MarkedSSet.exteriorProduct N').obj M :=
  Over.homMk (M.left ◁ g.left) (by
    apply MarkedSSet.hom_ext
    change (M.left ◁ g.left).hom ≫ (M.hom.hom ⊗ₘ N'.hom.hom) = M.hom.hom ⊗ₘ M'.hom.hom
    rw [MarkedSSet.whiskerLeft_hom, whiskerLeft_comp_tensorHom]
    exact congrArg (M.hom.hom ⊗ₘ ·) (congrArg MarkedSSet.Hom.hom (Over.w g)))

private theorem straighteningProdFirstCoord_natural_right
    (M : MarkedSSetOver S) {M' N' : MarkedSSetOver S'} (g : M' ⟶ N') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
        (markedExteriorProductMapRight M g) ≫
      straighteningProdFirstCoord φ φ' M N' =
    straighteningProdFirstCoord φ φ' M M' := by
  let adj := MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₁ B B')
  let m := markedExteriorProductMapRight M g
  apply (adj.homEquiv _ _).symm.injective
  unfold straighteningProdFirstCoord
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
      coherentRealization.map (fst S S') ≫ φ :=
    SimplicialCategoryProduct.pair_π₁ _ _
  have h1 := (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
    (SimplicialCategoryProduct.π₁ B B')).inv.naturality m
  have h2 := (straighteningLabelEqIso hlabel).hom.naturality m
  have h3 := (coherentMarkedStraighteningSourceChange (fst S S') φ).inv.naturality m
  have h4 : (Over.map (MarkedSSet.sharp.map (fst S S'))).map m ≫ markedExteriorProductFst M N' =
      markedExteriorProductFst M M' := by
    apply Over.OverMorphism.ext
    change (M.left ◁ g.left) ≫ fst M.left N'.left = fst M.left M'.left
    exact whiskerLeft_fst M.left g.left
  dsimp only [Functor.comp_map] at h1 h3
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, ← Functor.map_comp, h4]

private theorem straighteningProdSecondCoord_natural_right
    (M : MarkedSSetOver S) {M' N' : MarkedSSetOver S'} (g : M' ⟶ N') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
        (markedExteriorProductMapRight M g) ≫
      straighteningProdSecondCoord φ φ' M N' =
    straighteningProdSecondCoord φ φ' M M' ≫
      (MarkedSimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₂ B B')).map
        ((coherentMarkedStraighteningFunctor φ').map g) := by
  let adj := MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₂ B B')
  let m := markedExteriorProductMapRight M g
  apply (adj.homEquiv _ _).symm.injective
  unfold straighteningProdSecondCoord
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
      coherentRealization.map (snd S S') ≫ φ' :=
    SimplicialCategoryProduct.pair_π₂ _ _
  have h1 := (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
    (SimplicialCategoryProduct.π₂ B B')).inv.naturality m
  have h2 := (straighteningLabelEqIso hlabel).hom.naturality m
  have h3 := (coherentMarkedStraighteningSourceChange (snd S S') φ').inv.naturality m
  have h4 : (Over.map (MarkedSSet.sharp.map (snd S S'))).map m ≫ markedExteriorProductSnd M N' =
      markedExteriorProductSnd M M' ≫ g := by
    apply Over.OverMorphism.ext
    change (M.left ◁ g.left) ≫ snd M.left N'.left = snd M.left M'.left ≫ g.left
    exact whiskerLeft_snd M.left g.left
  dsimp only [Functor.comp_map] at h1 h3
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, ← Functor.map_comp, h4, Functor.map_comp]

/-- Naturality of `s_{M, M'}` in the second variable `M'`. -/
theorem coherentMarkedStraighteningProductComparison_natural_right
    (M : MarkedSSetOver S) {M' N' : MarkedSSetOver S'} (g : M' ⟶ N') :
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map
        (markedExteriorProductMapRight M g) ≫
      coherentMarkedStraighteningProductComparison φ φ' M N' =
    coherentMarkedStraighteningProductComparison φ φ' M M' ≫
      MarkedSimplicialPresheafDiagram.exteriorProductMap
        (𝟙 _) ((coherentMarkedStraighteningFunctor φ').map g) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  rw [← MarkedSimplicialPresheafDiagram.component_hom,
    ← MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.exteriorProductMap_component]
  apply congrArg MarkedSSet.Hom.hom
  apply CartesianMonoidalCategory.hom_ext
    (X := ((coherentMarkedStraighteningFunctor φ).obj M).value x.1)
    (Y := ((coherentMarkedStraighteningFunctor φ').obj N').value x.2)
  · simp only [Category.assoc, tensorHom_fst, MarkedSimplicialPresheafDiagram.component_id,
      Category.comp_id, coherentMarkedStraighteningProductComparison]
    rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst,
      MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst]
    apply MarkedSSet.hom_ext
    have h1 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom x)
      (straighteningProdFirstCoord_natural_right φ φ' M g)
    change SimplicialPresheafDiagram.component (_ ≫ _) x = _ at h1
    rw [SimplicialPresheafDiagram.component_comp] at h1
    have heq : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₁ B B') ((coherentMarkedStraighteningFunctor φ).obj M) x)).hom = 𝟙 _ :=
      (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
    simp only [MarkedSSet.comp_hom, heq, Category.comp_id,
      MarkedSimplicialPresheafDiagram.component_hom]
    exact h1
  · simp only [Category.assoc, tensorHom_snd, coherentMarkedStraighteningProductComparison]
    rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd,
      ← Category.assoc (MarkedSimplicialPresheafDiagram.component
        (MarkedSimplicialPresheafDiagram.exteriorProductLift _ _) x),
      MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd,
      Category.assoc]
    apply MarkedSSet.hom_ext
    have h2 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom x)
      (straighteningProdSecondCoord_natural_right φ φ' M g)
    change SimplicialPresheafDiagram.component (_ ≫ _) x =
      SimplicialPresheafDiagram.component (_ ≫ _) x at h2
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp] at h2
    have heq₁ : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₂ B B') ((coherentMarkedStraighteningFunctor φ').obj N') x)).hom = 𝟙 _ :=
      (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
    have heq₂ : (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value
      (SimplicialCategoryProduct.π₂ B B') ((coherentMarkedStraighteningFunctor φ').obj M') x)).hom = 𝟙 _ :=
      (MarkedSimplicialPresheafDiagram.eqToHom_hom_eq_id _).trans (eqToHom_refl _ rfl)
    simp only [MarkedSSet.comp_hom, heq₁, heq₂, Category.comp_id,
      MarkedSimplicialPresheafDiagram.component_hom]
    exact h2.trans (congrArg (_ ≫ ·) (SimplicialPresheafDiagram.restrict_component _ _ x))

/-- The functor `M ↦ M × M'` in the marked slice preserves all small colimits. -/
instance preservesColimitsOfSize_exteriorProduct (M' : MarkedSSetOver S') :
    PreservesColimitsOfSize.{v, w} (MarkedSSet.exteriorProduct (S := S) M') where
  preservesColimitsOfShape {J} _ :=
    { preservesColimit := fun {F} ↦
        { preserves := fun {c} hc ↦ ⟨by
            let U := Over.forget (MarkedSSet.sharp.obj (S ⊗ S'))
            let hF : IsColimit ((Over.forget (MarkedSSet.sharp.obj S)).mapCocone c) :=
              isColimitOfPreserves (Over.forget _) hc
            let hT : IsColimit ((MonoidalCategory.tensorRight M'.left).mapCocone
                ((Over.forget (MarkedSSet.sharp.obj S)).mapCocone c)) :=
              isColimitOfPreserves (MonoidalCategory.tensorRight M'.left) hF
            refine
              { desc := fun d ↦ Over.homMk (hT.desc (U.mapCocone d)) (by
                  apply hT.hom_ext
                  intro j
                  rw [← Category.assoc, hT.fac]
                  exact (Over.w (d.ι.app j)).trans (Over.w ((MarkedSSet.exteriorProduct M').map (c.ι.app j))).symm)
                fac := fun d j ↦ Over.OverMorphism.ext (hT.fac (U.mapCocone d) j)
                uniq := fun d m hm ↦ Over.OverMorphism.ext
                  (hT.uniq (U.mapCocone d) m.left fun j ↦ congrArg Over.Hom.left (hm j)) }⟩ } }

/-- The exterior product in the second variable `M' ↦ M × M'` as a functor
`MarkedSSetOver S' ⥤ MarkedSSetOver (S ⊗ S')`. -/
def markedExteriorProductRightFunctor (M : MarkedSSetOver S) :
    MarkedSSetOver S' ⥤ MarkedSSetOver (S ⊗ S') where
  obj M' := (MarkedSSet.exteriorProduct M').obj M
  map g := markedExteriorProductMapRight M g
  map_id M' := Over.OverMorphism.ext (whiskerLeft_id M.left M'.left)
  map_comp g h := Over.OverMorphism.ext (whiskerLeft_comp M.left g.left h.left)

/-- The functor `M' ↦ M × M'` in the marked slice preserves all small colimits. -/
instance preservesColimitsOfSize_markedExteriorProductRightFunctor (M : MarkedSSetOver S) :
    PreservesColimitsOfSize.{v, w} (markedExteriorProductRightFunctor (S' := S') M) where
  preservesColimitsOfShape {J} _ :=
    { preservesColimit := fun {F} ↦
        { preserves := fun {c} hc ↦ ⟨by
            let U := Over.forget (MarkedSSet.sharp.obj (S ⊗ S'))
            let hF : IsColimit ((Over.forget (MarkedSSet.sharp.obj S')).mapCocone c) :=
              isColimitOfPreserves (Over.forget _) hc
            let hT : IsColimit ((MonoidalCategory.tensorLeft M.left).mapCocone
                ((Over.forget (MarkedSSet.sharp.obj S')).mapCocone c)) :=
              isColimitOfPreserves (MonoidalCategory.tensorLeft M.left) hF
            refine
              { desc := fun d ↦ Over.homMk (hT.desc (U.mapCocone d)) (by
                  apply hT.hom_ext
                  intro j
                  rw [← Category.assoc, hT.fac]
                  exact (Over.w (d.ι.app j)).trans
                    (Over.w ((markedExteriorProductRightFunctor M).map (c.ι.app j))).symm)
                fac := fun d j ↦ Over.OverMorphism.ext (hT.fac (U.mapCocone d) j)
                uniq := fun d m hm ↦ Over.OverMorphism.ext
                  (hT.uniq (U.mapCocone d) m.left fun j ↦ congrArg Over.Hom.left (hm j)) }⟩ } }

end ProductComparison

end

end HigherToposTheory
