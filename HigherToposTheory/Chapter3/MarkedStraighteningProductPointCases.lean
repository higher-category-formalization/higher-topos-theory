module

public import HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
public import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange
import all HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Point cases and source-change compatibility for marked straightening products

This file proves:
* The Yoneda adjunctions
  `exteriorProductRight (freeMarkedDiagramFunctor b Δ[0]♭) ⊣ restrict (sliceRightFunctor b)` and
  `exteriorProductLeft (freeMarkedDiagramFunctor b' Δ[0]♭) ⊣ restrict (sliceLeftFunctor b')`.
* The point straightening identification
  `St⁺_φ(Δ[0]♭ → S♯) ≅ free (φ(p(0))) Δ[0]♭`.
* Exact relative-cone formulas for the two coordinates of
  `coherentMarkedStraighteningProductComparison`.
* That `coherentMarkedStraighteningProductComparison φ φ' M M'` is an isomorphism
  whenever `M = Δ[0]♭` (for arbitrary `M'`) or `M' = Δ[0]♭` (for arbitrary `M`).
* Compatibility of `coherentMarkedStraighteningProductComparison` with source change
  along arbitrary base maps `p : T ⟶ S`, `p' : T' ⟶ S'`.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp vertex vertex_map)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem simplicialCategoryProduct_hom_ext {E B B' : SmallSimplicialCategory.{u}}
    {F G : E ⟶ SimplicialCategoryProduct.obj B B'}
    (h₁ : F ≫ SimplicialCategoryProduct.π₁ B B' = G ≫ SimplicialCategoryProduct.π₁ B B')
    (h₂ : F ≫ SimplicialCategoryProduct.π₂ B B' = G ≫ SimplicialCategoryProduct.π₂ B B') :
    F = G :=
  BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit B B') h₁ h₂

/-! ### Slice inclusions `b × -` and `- × b'` and Yoneda adjunctions -/

namespace MarkedSimplicialPresheafDiagram

variable {B B' : SmallSimplicialCategory.{u}}

private theorem comp_hom {F G H : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

private theorem id_hom (F : MarkedSimplicialPresheafDiagram B) :
    Hom.hom (𝟙 F) = 𝟙 F.diagram := rfl

private theorem extendUnitComponent_naturality {C D : SmallSimplicialCategory.{u}} (i : C ⟶ D)
    {F G : MarkedSimplicialPresheafDiagram C} (a : F ⟶ G) (x : C) :
    extendUnitComponent i F x ≫ SimplicialPresheafDiagram.component ((extend i).map a).hom (i.obj x) =
      SimplicialPresheafDiagram.component a.hom x ≫ extendUnitComponent i G x := by
  have h := congrArg (fun k ↦ SimplicialPresheafDiagram.component k x)
    ((SimplicialPresheafDiagram.extendAdjunction i).unit.naturality a.hom)
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp] at h
  dsimp only [Functor.id_map, Functor.comp_map] at h
  rw [SimplicialPresheafDiagram.restrict_component] at h
  exact h.symm

private theorem mono_component_of_isIso {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    [IsIso f] (x : B) : Mono (SimplicialPresheafDiagram.component f.hom x) := by
  have h1 : SimplicialPresheafDiagram.component f.hom x ≫
      SimplicialPresheafDiagram.component (inv f).hom x = 𝟙 _ := by
    rw [← SimplicialPresheafDiagram.component_comp, ← comp_hom, IsIso.hom_inv_id]
    exact SimplicialPresheafDiagram.component_id _ _
  have h2 : SimplicialPresheafDiagram.component (inv f).hom x ≫
      SimplicialPresheafDiagram.component f.hom x = 𝟙 _ := by
    rw [← SimplicialPresheafDiagram.component_comp, ← comp_hom, IsIso.inv_hom_id]
    exact SimplicialPresheafDiagram.component_id _ _
  have : IsIso (SimplicialPresheafDiagram.component f.hom x) :=
    ⟨⟨SimplicialPresheafDiagram.component (inv f).hom x, h1, h2⟩⟩
  infer_instance

private theorem markedRestrict_component {C D : SmallSimplicialCategory.{u}} (i : C ⟶ D)
    {F G : MarkedSimplicialPresheafDiagram D} (a : F ⟶ G) (x : C) :
    SimplicialPresheafDiagram.component ((restrict i).map a).hom x =
      SimplicialPresheafDiagram.component a.hom (i.obj x) :=
  SimplicialPresheafDiagram.restrict_component i a.hom x

private theorem exteriorProductMap_component_hom {F G : MarkedSimplicialPresheafDiagram B}
    {F' G' : MarkedSimplicialPresheafDiagram B'}
    (a : F ⟶ G) (b : F' ⟶ G') (x : SimplicialCategoryProduct.obj B B') :
    SimplicialPresheafDiagram.component (exteriorProductMap a b).hom x =
      SimplicialPresheafDiagram.component a.hom x.1 ⊗ₘ
        SimplicialPresheafDiagram.component b.hom x.2 :=
  SimplicialPresheaf.exteriorProductMap_component (F := F.diagram.presheaf)
    (G := F'.diagram.presheaf) a.hom b.hom x

private theorem exteriorProductLift_component_fst_hom
    {H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B')}
    {F : MarkedSimplicialPresheafDiagram B} {G : MarkedSimplicialPresheafDiagram B'}
    (f : H ⟶ (restrict (SimplicialCategoryProduct.π₁ B B')).obj F)
    (g : H ⟶ (restrict (SimplicialCategoryProduct.π₂ B B')).obj G)
    (x : SimplicialCategoryProduct.obj B B') :
    SimplicialPresheafDiagram.component (exteriorProductLift f g).hom x ≫ fst _ _ =
      SimplicialPresheafDiagram.component f.hom x := by
  have h := congrArg MarkedSSet.Hom.hom (exteriorProductLift_component_fst f g x)
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, component_hom, component_hom,
    eqToHom_hom_eq_id, eqToHom_refl, Category.comp_id] at h
  exact h

private theorem exteriorProductLift_component_snd_hom
    {H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B')}
    {F : MarkedSimplicialPresheafDiagram B} {G : MarkedSimplicialPresheafDiagram B'}
    (f : H ⟶ (restrict (SimplicialCategoryProduct.π₁ B B')).obj F)
    (g : H ⟶ (restrict (SimplicialCategoryProduct.π₂ B B')).obj G)
    (x : SimplicialCategoryProduct.obj B B') :
    SimplicialPresheafDiagram.component (exteriorProductLift f g).hom x ≫ snd _ _ =
      SimplicialPresheafDiagram.component g.hom x := by
  have h := congrArg MarkedSSet.Hom.hom (exteriorProductLift_component_snd f g x)
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, component_hom, component_hom,
    eqToHom_hom_eq_id, eqToHom_refl, Category.comp_id] at h
  exact h

private theorem stdSimplex_zero_subsingleton (d : SimplexCategoryᵒᵖ)
    (a b : (Δ[0] : SSet.{u}).obj d) : a = b :=
  SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The simplicial functor `B' ⟶ B × B'` fixing the first coordinate at `b : B`. -/
def sliceRightFunctor (b : B) : B' ⟶ SimplicialCategoryProduct.obj B B' where
  obj y' := (b, y')
  map x' y' := lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 (x' ⟶[SSet.{u}] y'))
  map_id x' := by
    apply CartesianMonoidalCategory.hom_ext
    · change eId SSet.{u} x' ≫ lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _) ≫ fst _ _ = eId SSet.{u} b
      rw [lift_fst, ← Category.assoc]
      have hu : eId SSet.{u} x' ≫ toUnit _ = 𝟙 (𝟙_ SSet.{u}) := toUnit_unique _ _
      rw [hu, Category.id_comp]
    · change eId SSet.{u} x' ≫ lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _) ≫ snd _ _ = eId SSet.{u} x'
      rw [lift_snd, Category.comp_id]
  map_comp x' y' z' := by
    apply CartesianMonoidalCategory.hom_ext
    · change eComp SSet.{u} x' y' z' ≫ lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _) ≫ fst _ _ =
        ((lift (toUnit (x' ⟶[SSet.{u}] y') ≫ eId SSet.{u} b) (𝟙 _) ⊗ₘ
          lift (toUnit (y' ⟶[SSet.{u}] z') ≫ eId SSet.{u} b) (𝟙 _)) ≫
          SimplicialCategoryProduct.productComp B B' (b, x') (b, y') (b, z')) ≫ fst _ _
      rw [lift_fst, Category.assoc, SimplicialCategoryProduct.productComp, lift_fst,
        ← Category.assoc _ _ (eComp SSet.{u} b b b)]
      have h1 : (lift (toUnit (x' ⟶[SSet.{u}] y') ≫ eId SSet.{u} b) (𝟙 _) ⊗ₘ
            lift (toUnit (y' ⟶[SSet.{u}] z') ≫ eId SSet.{u} b) (𝟙 _)) ≫
          (fst (b ⟶[SSet.{u}] b) (x' ⟶[SSet.{u}] y') ⊗ₘ
            fst (b ⟶[SSet.{u}] b) (y' ⟶[SSet.{u}] z')) =
          toUnit ((x' ⟶[SSet.{u}] y') ⊗ (y' ⟶[SSet.{u}] z')) ≫
            (λ_ (𝟙_ SSet.{u})).inv ≫ (eId SSet.{u} b ⊗ₘ eId SSet.{u} b) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [h1, Category.assoc, Category.assoc]
      have hid : (λ_ (𝟙_ SSet.{u})).inv ≫ (eId SSet.{u} b ⊗ₘ eId SSet.{u} b) ≫
          eComp SSet.{u} b b b = eId SSet.{u} b := by
        rw [tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality_assoc,
          Category.assoc, Category.assoc, e_id_comp, Category.comp_id]
      rw [hid, ← Category.assoc, toUnit_unique (eComp SSet.{u} x' y' z' ≫ toUnit _) (toUnit _)]
    · change eComp SSet.{u} x' y' z' ≫ lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _) ≫ snd _ _ =
        ((lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _) ⊗ₘ lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _)) ≫
          SimplicialCategoryProduct.productComp B B' (b, x') (b, y') (b, z')) ≫ snd _ _
      rw [lift_snd, Category.comp_id, Category.assoc, SimplicialCategoryProduct.productComp, lift_snd,
        ← Category.assoc, tensorHom_comp_tensorHom, lift_snd, lift_snd, tensorHom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The simplicial functor `B ⟶ B × B'` fixing the second coordinate at `b' : B'`. -/
def sliceLeftFunctor (b' : B') : B ⟶ SimplicialCategoryProduct.obj B B' where
  obj y := (y, b')
  map x y := lift (𝟙 (x ⟶[SSet.{u}] y)) (toUnit _ ≫ eId SSet.{u} b')
  map_id x := by
    apply CartesianMonoidalCategory.hom_ext
    · change eId SSet.{u} x ≫ lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b') ≫ fst _ _ = eId SSet.{u} x
      rw [lift_fst, Category.comp_id]
    · change eId SSet.{u} x ≫ lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b') ≫ snd _ _ = eId SSet.{u} b'
      rw [lift_snd, ← Category.assoc]
      have hu : eId SSet.{u} x ≫ toUnit _ = 𝟙 (𝟙_ SSet.{u}) := toUnit_unique _ _
      rw [hu, Category.id_comp]
  map_comp x y z := by
    apply CartesianMonoidalCategory.hom_ext
    · change eComp SSet.{u} x y z ≫ lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b') ≫ fst _ _ =
        ((lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b') ⊗ₘ lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b')) ≫
          SimplicialCategoryProduct.productComp B B' (x, b') (y, b') (z, b')) ≫ fst _ _
      rw [lift_fst, Category.comp_id, Category.assoc, SimplicialCategoryProduct.productComp, lift_fst,
        ← Category.assoc, tensorHom_comp_tensorHom, lift_fst, lift_fst, tensorHom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    · change eComp SSet.{u} x y z ≫ lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b') ≫ snd _ _ =
        ((lift (𝟙 (x ⟶[SSet.{u}] y)) (toUnit _ ≫ eId SSet.{u} b') ⊗ₘ
          lift (𝟙 (y ⟶[SSet.{u}] z)) (toUnit _ ≫ eId SSet.{u} b')) ≫
          SimplicialCategoryProduct.productComp B B' (x, b') (y, b') (z, b')) ≫ snd _ _
      rw [lift_snd, Category.assoc, SimplicialCategoryProduct.productComp, lift_snd,
        ← Category.assoc _ _ (eComp SSet.{u} b' b' b')]
      have h1 : (lift (𝟙 (x ⟶[SSet.{u}] y)) (toUnit _ ≫ eId SSet.{u} b') ⊗ₘ
            lift (𝟙 (y ⟶[SSet.{u}] z)) (toUnit _ ≫ eId SSet.{u} b')) ≫
          (snd (x ⟶[SSet.{u}] y) (b' ⟶[SSet.{u}] b') ⊗ₘ
            snd (y ⟶[SSet.{u}] z) (b' ⟶[SSet.{u}] b')) =
          toUnit ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) ≫
            (λ_ (𝟙_ SSet.{u})).inv ≫ (eId SSet.{u} b' ⊗ₘ eId SSet.{u} b') := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp
      rw [h1, Category.assoc, Category.assoc]
      have hid : (λ_ (𝟙_ SSet.{u})).inv ≫ (eId SSet.{u} b' ⊗ₘ eId SSet.{u} b') ≫
          eComp SSet.{u} b' b' b' = eId SSet.{u} b' := by
        rw [tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality_assoc,
          Category.assoc, Category.assoc, e_id_comp, Category.comp_id]
      rw [hid, ← Category.assoc, toUnit_unique (eComp SSet.{u} x y z ≫ toUnit _) (toUnit _)]

theorem sliceRightFunctor_π₂ (b : B) :
    sliceRightFunctor (B' := B') b ≫ SimplicialCategoryProduct.π₂ B B' = 𝟙 B' :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (lift_snd _ _)

theorem sliceLeftFunctor_π₁ (b' : B') :
    sliceLeftFunctor (B := B) b' ≫ SimplicialCategoryProduct.π₁ B B' = 𝟙 B :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (lift_fst _ _)

abbrev flatPoint : MarkedSSet.{u} := MarkedSSet.flat.obj (Δ[0] : SSet.{u})

private def isTerminalFlatPoint : IsTerminal flatPoint.{u} :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ⟨stdSimplex.isTerminalObj₀.from X.obj, fun {e} _ ↦ by
      have h : e ≫ stdSimplex.isTerminalObj₀.from X.obj =
          SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact h ▸ flatPoint.const_mem _⟩)
    (fun _ _ ↦ MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))

private def sliceRightInvData (b : B) (G' : MarkedSimplicialPresheafDiagram B')
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (β : G' ⟶ (restrict (sliceRightFunctor b)).obj H) :
    { a : (exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint)).obj G' ⟶ H //
      ∀ x : SimplicialCategoryProduct.obj B B',
        SimplicialPresheafDiagram.component a.hom x =
          (fst (x.1 ⟶[SSet.{u}] b) (Δ[0] : SSet.{u}) ⊗ₘ
            SimplicialPresheafDiagram.component β.hom x.2) ≫
          ((lift (𝟙 (x.1 ⟶[SSet.{u}] b)) (toUnit _ ≫ eId SSet.{u} x.2)) ▷
            H.diagram.presheaf.value (b, x.2)) ≫
          H.diagram.presheaf.action x (b, x.2) } := by
  let comp (x : SimplicialCategoryProduct.obj B B') :
      (((exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint)).obj G').diagram.presheaf.value x) ⟶
        H.diagram.presheaf.value x :=
    (fst (x.1 ⟶[SSet.{u}] b) (Δ[0] : SSet.{u}) ⊗ₘ
      SimplicialPresheafDiagram.component β.hom x.2) ≫
    ((lift (𝟙 (x.1 ⟶[SSet.{u}] b)) (toUnit _ ≫ eId SSet.{u} x.2)) ▷
      H.diagram.presheaf.value (b, x.2)) ≫
    H.diagram.presheaf.action x (b, x.2)
  have ha : ∀ x y : SimplicialCategoryProduct.obj B B',
      ((exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint)).obj G').diagram.presheaf.action x y ≫ comp x =
        (x ⟶[SSet.{u}] y) ◁ comp y ≫ H.diagram.presheaf.action x y := fun x y ↦ by
    change (SimplicialPresheaf.exteriorProduct (freeMarkedPresheaf b flatPoint)
      G'.diagram.presheaf).action x y ≫ comp x = _
    rw [SimplicialPresheaf.exteriorProduct_action]
    have hact_β : G'.diagram.presheaf.action x.2 y.2 ≫
        SimplicialPresheafDiagram.component β.hom x.2 =
        (x.2 ⟶[SSet.{u}] y.2) ◁ SimplicialPresheafDiagram.component β.hom y.2 ≫
          (lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 (x.2 ⟶[SSet.{u}] y.2)) ▷
            H.diagram.presheaf.value (b, y.2)) ≫
          H.diagram.presheaf.action (b, x.2) (b, y.2) := by
      have h := β.hom.action_naturality x.2 y.2
      change G'.diagram.presheaf.action x.2 y.2 ≫ SimplicialPresheafDiagram.component β.hom x.2 =
        (x.2 ⟶[SSet.{u}] y.2) ◁ SimplicialPresheafDiagram.component β.hom y.2 ≫
          ((SimplicialPresheafDiagram.restrict (sliceRightFunctor b)).obj
            H.diagram).presheaf.action x.2 y.2 at h
      rw [h, SimplicialPresheafDiagram.restrict_action,
        SimplicialPresheafDiagram.restrictionAction]
      rfl
    have hcomp_H1 := H.diagram.presheaf.action_comp x (b, x.2) (b, y.2)
    have hcomp_H2 := H.diagram.presheaf.action_comp x y (b, y.2)
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨f₁, f₂⟩, ⟨⟨g₁, p₀⟩, v⟩⟩
    have hβ_app := ConcreteCategory.congr_hom (NatTrans.congr_app hact_β d) ⟨f₂, v⟩
    have hH1_app := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp_H1 d)
      ⟨⟨(eComp SSet.{u} x.1 y.1 b).app d ⟨f₁, g₁⟩, (eId SSet.{u} x.2).app d PUnit.unit⟩,
        ⟨(eId SSet.{u} b).app d PUnit.unit, f₂⟩,
        (SimplicialPresheafDiagram.component β.hom y.2).app d v⟩
    have hH2_app := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp_H2 d)
      ⟨⟨f₁, f₂⟩, ⟨g₁, (eId SSet.{u} y.2).app d PUnit.unit⟩,
        (SimplicialPresheafDiagram.component β.hom y.2).app d v⟩
    change (H.diagram.presheaf.action x (b, x.2)).app d
        ⟨⟨(((freeMarkedPresheaf b flatPoint).action x.1 y.1).app d ⟨f₁, ⟨g₁, p₀⟩⟩).1,
          (eId SSet.{u} x.2).app d PUnit.unit⟩,
          (SimplicialPresheafDiagram.component β.hom x.2).app d
            ((G'.diagram.presheaf.action x.2 y.2).app d ⟨f₂, v⟩)⟩ =
      (H.diagram.presheaf.action x y).app d
        ⟨⟨f₁, f₂⟩, (H.diagram.presheaf.action y (b, y.2)).app d
          ⟨⟨g₁, (eId SSet.{u} y.2).app d PUnit.unit⟩,
            (SimplicialPresheafDiagram.component β.hom y.2).app d v⟩⟩
    rw [freeMarkedPresheaf_action]
    change (H.diagram.presheaf.action x (b, x.2)).app d
        ⟨⟨(eComp SSet.{u} x.1 y.1 b).app d ⟨f₁, g₁⟩, (eId SSet.{u} x.2).app d PUnit.unit⟩,
          (SimplicialPresheafDiagram.component β.hom x.2).app d
            ((G'.diagram.presheaf.action x.2 y.2).app d ⟨f₂, v⟩)⟩ = _
    refine (congrArg (fun z ↦ (H.diagram.presheaf.action x (b, x.2)).app d
      ⟨⟨(eComp SSet.{u} x.1 y.1 b).app d ⟨f₁, g₁⟩, (eId SSet.{u} x.2).app d PUnit.unit⟩, z⟩) hβ_app).trans ?_
    refine hH1_app.symm.trans ?_
    refine Eq.trans ?_ hH2_app
    have hc1 : (eComp SSet.{u} x.1 b b).app d
        ⟨(eComp SSet.{u} x.1 y.1 b).app d ⟨f₁, g₁⟩, (eId SSet.{u} b).app d PUnit.unit⟩ =
        (eComp SSet.{u} x.1 y.1 b).app d ⟨f₁, g₁⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x.1 b) d) _
    have hc2 : (eComp SSet.{u} x.2 x.2 y.2).app d ⟨(eId SSet.{u} x.2).app d PUnit.unit, f₂⟩ = f₂ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} x.2 y.2) d) f₂
    have hc3 : (eComp SSet.{u} x.2 y.2 y.2).app d ⟨f₂, (eId SSet.{u} y.2).app d PUnit.unit⟩ = f₂ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x.2 y.2) d) f₂
    change (H.diagram.presheaf.action x (b, y.2)).app d
        ⟨⟨(eComp SSet.{u} x.1 b b).app d ⟨(eComp SSet.{u} x.1 y.1 b).app d ⟨f₁, g₁⟩,
            (eId SSet.{u} b).app d PUnit.unit⟩,
          (eComp SSet.{u} x.2 x.2 y.2).app d ⟨(eId SSet.{u} x.2).app d PUnit.unit, f₂⟩⟩,
          (SimplicialPresheafDiagram.component β.hom y.2).app d v⟩ =
      (H.diagram.presheaf.action x (b, y.2)).app d
        ⟨⟨(eComp SSet.{u} x.1 y.1 b).app d ⟨f₁, g₁⟩,
          (eComp SSet.{u} x.2 y.2 y.2).app d ⟨f₂, (eId SSet.{u} y.2).app d PUnit.unit⟩⟩,
          (SimplicialPresheafDiagram.component β.hom y.2).app d v⟩
    rw [hc1, hc2, hc3]
  refine ⟨⟨SimplicialPresheaf.Transformation.ofAction comp ha, ?_⟩,
    SimplicialPresheaf.Transformation.mapValue_ofAction comp ha⟩
  intro x e he
  have h := SimplicialPresheaf.Transformation.mapValue_ofAction comp ha x
  refine (congrArg (fun k ↦ e ≫ k ∈ H.marked x) h).mpr ?_
  let g₁ : (Δ[1] : SSet.{u}) ⟶ (x.1 ⟶[SSet.{u}] b) := e ≫ fst _ _ ≫ fst _ _
  let e₂ : (Δ[1] : SSet.{u}) ⟶ G'.diagram.presheaf.value x.2 := e ≫ snd _ _
  have he₂ : e₂ ∈ G'.marked x.2 := he.2
  have hstep : e ≫ comp x =
      lift (lift g₁ (toUnit _ ≫ eId SSet.{u} x.2)) (e₂ ≫ SimplicialPresheafDiagram.component β.hom x.2) ≫
        H.diagram.presheaf.action x (b, x.2) := by
    dsimp only [comp, g₁, e₂]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H.diagram.presheaf.action x (b, x.2)) ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  rw [hstep]
  exact H.action_mem (y := (b, x.2)) (lift g₁ (toUnit _ ≫ eId SSet.{u} x.2)) (β.map_mem x.2 he₂)

private def sliceRightToFunComp (b : B) (G' : MarkedSimplicialPresheafDiagram B')
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint)).obj G' ⟶ H) (x' : B') :
    G'.diagram.presheaf.value x' ⟶ ((restrict (sliceRightFunctor b)).obj H).diagram.presheaf.value x' :=
  lift (lift (toUnit (G'.diagram.presheaf.value x') ≫ eId SSet.{u} b)
    (stdSimplex.isTerminalObj₀.from (G'.diagram.presheaf.value x')))
    (𝟙 (G'.diagram.presheaf.value x')) ≫
    SimplicialPresheafDiagram.component α.hom (b, x')

private theorem sliceRightToFun_action (b : B) (G' : MarkedSimplicialPresheafDiagram B')
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint)).obj G' ⟶ H) (x' y' : B') :
    G'.diagram.presheaf.action x' y' ≫ sliceRightToFunComp b G' H α x' =
      (x' ⟶[SSet.{u}] y') ◁ sliceRightToFunComp b G' H α y' ≫
        ((SimplicialPresheafDiagram.restrict (sliceRightFunctor b)).obj H.diagram).presheaf.action x' y' := by
  let px := (sliceRightFunctor (B' := B') b).obj x'
  let py := (sliceRightFunctor (B' := B') b).obj y'
  have hnat := α.hom.action_naturality px py
  have hact_ep := SimplicialPresheaf.exteriorProduct_action (freeMarkedPresheaf b flatPoint)
    G'.diagram.presheaf px py
  change (SimplicialPresheaf.exteriorProduct (freeMarkedPresheaf b flatPoint)
      G'.diagram.presheaf).action px py ≫
      SimplicialPresheafDiagram.component α.hom px =
      (px ⟶[SSet.{u}] py) ◁ SimplicialPresheafDiagram.component α.hom py ≫
      H.diagram.presheaf.action px py at hnat
  rw [hact_ep] at hnat
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
  let u : (x' ⟶[SSet.{u}] y') ⊗ G'.diagram.presheaf.value y' ⟶
      (px ⟶[SSet.{u}] py) ⊗
        (((freeMarkedPresheaf b flatPoint).value b) ⊗ G'.diagram.presheaf.value y') :=
    lift (lift (toUnit _ ≫ eId SSet.{u} b) (fst _ _))
      (lift (lift (toUnit _ ≫ eId SSet.{u} b) (stdSimplex.isTerminalObj₀.from _)) (snd _ _))
  have hL : G'.diagram.presheaf.action x' y' ≫ sliceRightToFunComp b G' H α x' =
      u ≫ lift ((fst _ _ ⊗ₘ fst _ _) ≫ (freeMarkedPresheaf b flatPoint).action b b)
        ((snd _ _ ⊗ₘ snd _ _) ≫ G'.diagram.presheaf.action x' y') ≫
        SimplicialPresheafDiagram.component α.hom px := by
    dsimp only [sliceRightToFunComp, px]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ SimplicialPresheafDiagram.component α.hom (b, x')) ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f', v⟩
    refine Prod.ext ?_ rfl
    change ⟨(eId SSet.{u} b).app d PUnit.unit,
        (stdSimplex.isTerminalObj₀.from (G'.diagram.presheaf.value x')).app d
          ((G'.diagram.presheaf.action x' y').app d ⟨f', v⟩)⟩ =
      ((freeMarkedPresheaf b flatPoint).action b b).app d
        ⟨(eId SSet.{u} b).app d PUnit.unit, ⟨(eId SSet.{u} b).app d PUnit.unit,
          (stdSimplex.isTerminalObj₀.from
            ((x' ⟶[SSet.{u}] y') ⊗ G'.diagram.presheaf.value y')).app d ⟨f', v⟩⟩⟩
    rw [freeMarkedPresheaf_action]
    refine Prod.ext ?_ (stdSimplex_zero_subsingleton d _ _)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} b b) d) _).symm
  have hR : u ≫ (px ⟶[SSet.{u}] py) ◁ SimplicialPresheafDiagram.component α.hom py =
      (x' ⟶[SSet.{u}] y') ◁ sliceRightToFunComp b G' H α y' ≫
        ((sliceRightFunctor b).map x' y' ▷ H.diagram.presheaf.value py) := by
    dsimp only [sliceRightToFunComp, u, px, py, sliceRightFunctor]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f', v⟩
    refine Prod.ext rfl ?_
    change (SimplicialPresheafDiagram.component α.hom (b, y')).app d
        ⟨⟨(eId SSet.{u} b).app d PUnit.unit,
          (stdSimplex.isTerminalObj₀.from
            ((x' ⟶[SSet.{u}] y') ⊗ G'.diagram.presheaf.value y')).app d ⟨f', v⟩⟩, v⟩ =
      (SimplicialPresheafDiagram.component α.hom (b, y')).app d
        ⟨⟨(eId SSet.{u} b).app d PUnit.unit,
          (stdSimplex.isTerminalObj₀.from (G'.diagram.presheaf.value y')).app d v⟩, v⟩
    congr 2
  dsimp only [px, py, sliceRightFunctor] at hnat hL hR ⊢
  rw [hL, hnat, ← Category.assoc, hR, Category.assoc]

private theorem sliceRightToFun_marked (b : B) (G' : MarkedSimplicialPresheafDiagram B')
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint)).obj G' ⟶ H)
    (x' : B') {e : (Δ[1] : SSet.{u}) ⟶ G'.diagram.presheaf.value x'} (he : e ∈ G'.marked x') :
    e ≫ SimplicialPresheafDiagram.component
      (SimplicialPresheaf.Transformation.ofAction (sliceRightToFunComp b G' H α)
        (sliceRightToFun_action b G' H α)) x' ∈
      ((restrict (sliceRightFunctor b)).obj H).marked x' := by
  have h := SimplicialPresheaf.Transformation.mapValue_ofAction (sliceRightToFunComp b G' H α)
    (sliceRightToFun_action b G' H α) x'
  refine (congrArg (fun k ↦ e ≫ k ∈ H.marked (b, x')) h).mpr ?_
  dsimp only [sliceRightToFunComp]
  rw [← Category.assoc]
  refine α.map_mem (b, x') ⟨⟨trivial, ?_⟩, ?_⟩
  · have hconst : ((e ≫ lift (lift (toUnit _ ≫ eId SSet.{u} b) (stdSimplex.isTerminalObj₀.from _)) (𝟙 _)) ≫
        fst _ _) ≫ snd _ _ = SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact hconst ▸ flatPoint.const_mem _
  · change (e ≫ lift _ (𝟙 _)) ≫ snd _ _ ∈ G'.marked x'
    rw [Category.assoc, lift_snd, Category.comp_id]
    exact he

private def sliceRightToFunData (b : B) (G' : MarkedSimplicialPresheafDiagram B')
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint)).obj G' ⟶ H) :
    { β : G' ⟶ (restrict (sliceRightFunctor b)).obj H //
      ∀ x' : B', SimplicialPresheafDiagram.component β.hom x' =
        lift (lift (toUnit (G'.diagram.presheaf.value x') ≫ eId SSet.{u} b)
          (stdSimplex.isTerminalObj₀.from (G'.diagram.presheaf.value x')))
          (𝟙 (G'.diagram.presheaf.value x')) ≫
          SimplicialPresheafDiagram.component α.hom (b, x') } :=
  ⟨⟨SimplicialPresheaf.Transformation.ofAction (sliceRightToFunComp b G' H α)
      (sliceRightToFun_action b G' H α),
    fun x' _ he ↦ sliceRightToFun_marked b G' H α x' he⟩,
   SimplicialPresheaf.Transformation.mapValue_ofAction (sliceRightToFunComp b G' H α)
    (sliceRightToFun_action b G' H α)⟩

/-- Yoneda adjunction `free b Δ[0]♭ ⊠ - ⊣ restrict (sliceRightFunctor b)`. -/
def sliceRightAdjunction (b : B) :
    exteriorProductRight (B' := B') ((freeMarkedDiagramFunctor b).obj flatPoint) ⊣ restrict (sliceRightFunctor b) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun G' H ↦
      { toFun := fun α ↦ (sliceRightToFunData b G' H α).val
        invFun := fun β ↦ (sliceRightInvData b G' H β).val
        left_inv := fun α ↦ by
          apply Hom.ext
          apply SimplicialPresheafDiagram.hom_ext
          intro x
          refine ((sliceRightInvData b G' H _).property x).trans ?_
          rw [(sliceRightToFunData b G' H α).property x.2]
          have hnat := α.hom.action_naturality x (b, x.2)
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          rintro ⟨⟨g, p₀⟩, v⟩
          have hα := ConcreteCategory.congr_hom (NatTrans.congr_app hnat d)
            ⟨⟨g, (eId SSet.{u} x.2).app d PUnit.unit⟩,
              ⟨⟨(eId SSet.{u} b).app d PUnit.unit,
                (stdSimplex.isTerminalObj₀.from (G'.diagram.presheaf.value x.2)).app d v⟩, v⟩⟩
          change (H.diagram.presheaf.action x (b, x.2)).app d
              ⟨⟨g, (eId SSet.{u} x.2).app d PUnit.unit⟩,
                (SimplicialPresheafDiagram.component α.hom (b, x.2)).app d
                  ⟨⟨(eId SSet.{u} b).app d PUnit.unit,
                    (stdSimplex.isTerminalObj₀.from (G'.diagram.presheaf.value x.2)).app d v⟩, v⟩⟩ =
            (SimplicialPresheafDiagram.component α.hom x).app d ⟨⟨g, p₀⟩, v⟩
          refine hα.symm.trans ?_
          change (SimplicialPresheafDiagram.component α.hom x).app d
            ((((SimplicialPresheaf.exteriorProduct (freeMarkedPresheaf b flatPoint)
              G'.diagram.presheaf).action x (b, x.2)).app d _)) = _
          congr 1
          rw [SimplicialPresheaf.exteriorProduct_action]
          refine Prod.ext ?_ ?_
          · rw [freeMarkedPresheaf_action]
            refine Prod.ext ?_ (stdSimplex_zero_subsingleton d _ _)
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x.1 b) d) g
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app (G'.diagram.presheaf.action_id x.2) d) v
        right_inv := fun β ↦ by
          apply Hom.ext
          apply SimplicialPresheafDiagram.hom_ext
          intro x'
          refine ((sliceRightToFunData b G' H _).property x').trans ?_
          rw [(sliceRightInvData b G' H β).property (b, x')]
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro v
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (H.diagram.presheaf.action_id (b, x')) d)
            ((SimplicialPresheafDiagram.component β.hom x').app d v) }
    homEquiv_naturality_left_symm := fun {G₁' G₂' H} f β ↦ by
      apply Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      dsimp only [Equiv.coe_fn_symm_mk]
      refine ((sliceRightInvData b G₁' H (f ≫ β)).property x).trans ?_
      refine Eq.trans ?_ (SimplicialPresheafDiagram.component_comp _ _ x).symm
      rw [(sliceRightInvData b G₂' H β).property x, comp_hom,
        SimplicialPresheafDiagram.component_comp]
      dsimp only [exteriorProductRight]
      rw [exteriorProductMap_component_hom, id_hom, SimplicialPresheafDiagram.component_id,
        ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
      rfl
    homEquiv_naturality_right := fun {G' H₁ H₂} α g ↦ by
      apply Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x'
      dsimp only [Equiv.coe_fn_mk]
      refine ((sliceRightToFunData b G' H₂ (α ≫ g)).property x').trans ?_
      refine Eq.trans ?_ (SimplicialPresheafDiagram.component_comp _ _ x').symm
      rw [(sliceRightToFunData b G' H₁ α).property x', markedRestrict_component,
        comp_hom, SimplicialPresheafDiagram.component_comp, Category.assoc]
      rfl }

/-- Natural isomorphism `extend (sliceRightFunctor b) ≅ free b Δ[0]♭ ⊠ -`. -/
def extendSliceRightIso (b : B) :
    extend (sliceRightFunctor (B' := B') b) ≅ exteriorProductRight ((freeMarkedDiagramFunctor b).obj flatPoint) :=
  (extendAdjunction (sliceRightFunctor b)).leftAdjointUniq (sliceRightAdjunction b)

private def sliceLeftInvData (b' : B') (G : MarkedSimplicialPresheafDiagram B)
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (β : G ⟶ (restrict (sliceLeftFunctor b')).obj H) :
    { a : (exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint)).obj G ⟶ H //
      ∀ x : SimplicialCategoryProduct.obj B B',
        SimplicialPresheafDiagram.component a.hom x =
          (SimplicialPresheafDiagram.component β.hom x.1 ⊗ₘ
            fst (x.2 ⟶[SSet.{u}] b') (Δ[0] : SSet.{u})) ≫
          (β_ _ _).hom ≫
          ((lift (toUnit _ ≫ eId SSet.{u} x.1) (𝟙 (x.2 ⟶[SSet.{u}] b'))) ▷
            H.diagram.presheaf.value (x.1, b')) ≫
          H.diagram.presheaf.action x (x.1, b') } := by
  let comp (x : SimplicialCategoryProduct.obj B B') :
      (((exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint)).obj G).diagram.presheaf.value x) ⟶
        H.diagram.presheaf.value x :=
    (SimplicialPresheafDiagram.component β.hom x.1 ⊗ₘ
      fst (x.2 ⟶[SSet.{u}] b') (Δ[0] : SSet.{u})) ≫
    (β_ _ _).hom ≫
    ((lift (toUnit _ ≫ eId SSet.{u} x.1) (𝟙 (x.2 ⟶[SSet.{u}] b'))) ▷
      H.diagram.presheaf.value (x.1, b')) ≫
    H.diagram.presheaf.action x (x.1, b')
  have ha : ∀ x y : SimplicialCategoryProduct.obj B B',
      ((exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint)).obj G).diagram.presheaf.action x y ≫ comp x =
        (x ⟶[SSet.{u}] y) ◁ comp y ≫ H.diagram.presheaf.action x y := fun x y ↦ by
    change (SimplicialPresheaf.exteriorProduct G.diagram.presheaf
      (freeMarkedPresheaf b' flatPoint)).action x y ≫ comp x = _
    rw [SimplicialPresheaf.exteriorProduct_action]
    have hact_β : G.diagram.presheaf.action x.1 y.1 ≫
        SimplicialPresheafDiagram.component β.hom x.1 =
        (x.1 ⟶[SSet.{u}] y.1) ◁ SimplicialPresheafDiagram.component β.hom y.1 ≫
          (lift (𝟙 (x.1 ⟶[SSet.{u}] y.1)) (toUnit _ ≫ eId SSet.{u} b') ▷
            H.diagram.presheaf.value (y.1, b')) ≫
          H.diagram.presheaf.action (x.1, b') (y.1, b') := by
      have h := β.hom.action_naturality x.1 y.1
      change G.diagram.presheaf.action x.1 y.1 ≫ SimplicialPresheafDiagram.component β.hom x.1 =
        (x.1 ⟶[SSet.{u}] y.1) ◁ SimplicialPresheafDiagram.component β.hom y.1 ≫
          ((SimplicialPresheafDiagram.restrict (sliceLeftFunctor b')).obj
            H.diagram).presheaf.action x.1 y.1 at h
      rw [h, SimplicialPresheafDiagram.restrict_action,
        SimplicialPresheafDiagram.restrictionAction]
      rfl
    have hcomp_H1 := H.diagram.presheaf.action_comp x (x.1, b') (y.1, b')
    have hcomp_H2 := H.diagram.presheaf.action_comp x y (y.1, b')
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨f₁, f₂⟩, ⟨v, ⟨g₂, p₀⟩⟩⟩
    have hβ_app := ConcreteCategory.congr_hom (NatTrans.congr_app hact_β d) ⟨f₁, v⟩
    have hH1_app := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp_H1 d)
      ⟨⟨(eId SSet.{u} x.1).app d PUnit.unit, (eComp SSet.{u} x.2 y.2 b').app d ⟨f₂, g₂⟩⟩,
        ⟨f₁, (eId SSet.{u} b').app d PUnit.unit⟩,
        (SimplicialPresheafDiagram.component β.hom y.1).app d v⟩
    have hH2_app := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp_H2 d)
      ⟨⟨f₁, f₂⟩, ⟨(eId SSet.{u} y.1).app d PUnit.unit, g₂⟩,
        (SimplicialPresheafDiagram.component β.hom y.1).app d v⟩
    change (H.diagram.presheaf.action x (x.1, b')).app d
        ⟨⟨(eId SSet.{u} x.1).app d PUnit.unit,
          (((freeMarkedPresheaf b' flatPoint).action x.2 y.2).app d ⟨f₂, ⟨g₂, p₀⟩⟩).1⟩,
          (SimplicialPresheafDiagram.component β.hom x.1).app d
            ((G.diagram.presheaf.action x.1 y.1).app d ⟨f₁, v⟩)⟩ =
      (H.diagram.presheaf.action x y).app d
        ⟨⟨f₁, f₂⟩, (H.diagram.presheaf.action y (y.1, b')).app d
          ⟨⟨(eId SSet.{u} y.1).app d PUnit.unit, g₂⟩,
            (SimplicialPresheafDiagram.component β.hom y.1).app d v⟩⟩
    rw [freeMarkedPresheaf_action]
    change (H.diagram.presheaf.action x (x.1, b')).app d
        ⟨⟨(eId SSet.{u} x.1).app d PUnit.unit, (eComp SSet.{u} x.2 y.2 b').app d ⟨f₂, g₂⟩⟩,
          (SimplicialPresheafDiagram.component β.hom x.1).app d
            ((G.diagram.presheaf.action x.1 y.1).app d ⟨f₁, v⟩)⟩ = _
    refine (congrArg (fun z ↦ (H.diagram.presheaf.action x (x.1, b')).app d
      ⟨⟨(eId SSet.{u} x.1).app d PUnit.unit, (eComp SSet.{u} x.2 y.2 b').app d ⟨f₂, g₂⟩⟩, z⟩) hβ_app).trans ?_
    refine hH1_app.symm.trans ?_
    refine Eq.trans ?_ hH2_app
    have hc1 : (eComp SSet.{u} x.1 x.1 y.1).app d ⟨(eId SSet.{u} x.1).app d PUnit.unit, f₁⟩ = f₁ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} x.1 y.1) d) f₁
    have hc2 : (eComp SSet.{u} x.2 b' b').app d
        ⟨(eComp SSet.{u} x.2 y.2 b').app d ⟨f₂, g₂⟩, (eId SSet.{u} b').app d PUnit.unit⟩ =
        (eComp SSet.{u} x.2 y.2 b').app d ⟨f₂, g₂⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x.2 b') d) _
    have hc3 : (eComp SSet.{u} x.1 y.1 y.1).app d ⟨f₁, (eId SSet.{u} y.1).app d PUnit.unit⟩ = f₁ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x.1 y.1) d) f₁
    change (H.diagram.presheaf.action x (y.1, b')).app d
        ⟨⟨(eComp SSet.{u} x.1 x.1 y.1).app d ⟨(eId SSet.{u} x.1).app d PUnit.unit, f₁⟩,
          (eComp SSet.{u} x.2 b' b').app d ⟨(eComp SSet.{u} x.2 y.2 b').app d ⟨f₂, g₂⟩,
            (eId SSet.{u} b').app d PUnit.unit⟩⟩,
          (SimplicialPresheafDiagram.component β.hom y.1).app d v⟩ =
      (H.diagram.presheaf.action x (y.1, b')).app d
        ⟨⟨(eComp SSet.{u} x.1 y.1 y.1).app d ⟨f₁, (eId SSet.{u} y.1).app d PUnit.unit⟩,
          (eComp SSet.{u} x.2 y.2 b').app d ⟨f₂, g₂⟩⟩,
          (SimplicialPresheafDiagram.component β.hom y.1).app d v⟩
    rw [hc1, hc2, hc3]
  refine ⟨⟨SimplicialPresheaf.Transformation.ofAction comp ha, ?_⟩,
    SimplicialPresheaf.Transformation.mapValue_ofAction comp ha⟩
  intro x e he
  have h := SimplicialPresheaf.Transformation.mapValue_ofAction comp ha x
  refine (congrArg (fun k ↦ e ≫ k ∈ H.marked x) h).mpr ?_
  let e₁ : (Δ[1] : SSet.{u}) ⟶ G.diagram.presheaf.value x.1 := e ≫ fst _ _
  let g₂ : (Δ[1] : SSet.{u}) ⟶ (x.2 ⟶[SSet.{u}] b') := e ≫ snd _ _ ≫ fst _ _
  have he₁ : e₁ ∈ G.marked x.1 := he.1
  have hstep : e ≫ comp x =
      lift (lift (toUnit _ ≫ eId SSet.{u} x.1) g₂) (e₁ ≫ SimplicialPresheafDiagram.component β.hom x.1) ≫
        H.diagram.presheaf.action x (x.1, b') := by
    dsimp only [comp, e₁, g₂]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ H.diagram.presheaf.action x (x.1, b')) ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  rw [hstep]
  exact H.action_mem (y := (x.1, b')) (lift (toUnit _ ≫ eId SSet.{u} x.1) g₂) (β.map_mem x.1 he₁)

private def sliceLeftToFunComp (b' : B') (G : MarkedSimplicialPresheafDiagram B)
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint)).obj G ⟶ H) (x : B) :
    G.diagram.presheaf.value x ⟶ ((restrict (sliceLeftFunctor b')).obj H).diagram.presheaf.value x :=
  lift (𝟙 (G.diagram.presheaf.value x))
    (lift (toUnit (G.diagram.presheaf.value x) ≫ eId SSet.{u} b')
      (stdSimplex.isTerminalObj₀.from (G.diagram.presheaf.value x))) ≫
    SimplicialPresheafDiagram.component α.hom (x, b')

private theorem sliceLeftToFun_action (b' : B') (G : MarkedSimplicialPresheafDiagram B)
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint)).obj G ⟶ H) (x y : B) :
    G.diagram.presheaf.action x y ≫ sliceLeftToFunComp b' G H α x =
      (x ⟶[SSet.{u}] y) ◁ sliceLeftToFunComp b' G H α y ≫
        ((SimplicialPresheafDiagram.restrict (sliceLeftFunctor b')).obj H.diagram).presheaf.action x y := by
  let px := (sliceLeftFunctor (B := B) b').obj x
  let py := (sliceLeftFunctor (B := B) b').obj y
  have hnat := α.hom.action_naturality px py
  have hact_ep := SimplicialPresheaf.exteriorProduct_action G.diagram.presheaf
    (freeMarkedPresheaf b' flatPoint) px py
  change (SimplicialPresheaf.exteriorProduct G.diagram.presheaf
      (freeMarkedPresheaf b' flatPoint)).action px py ≫
      SimplicialPresheafDiagram.component α.hom px =
      (px ⟶[SSet.{u}] py) ◁ SimplicialPresheafDiagram.component α.hom py ≫
      H.diagram.presheaf.action px py at hnat
  rw [hact_ep] at hnat
  rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
  let u : (x ⟶[SSet.{u}] y) ⊗ G.diagram.presheaf.value y ⟶
      (px ⟶[SSet.{u}] py) ⊗
        (G.diagram.presheaf.value y ⊗ (freeMarkedPresheaf b' flatPoint).value b') :=
    lift (lift (fst _ _) (toUnit _ ≫ eId SSet.{u} b'))
      (lift (snd _ _) (lift (toUnit _ ≫ eId SSet.{u} b') (stdSimplex.isTerminalObj₀.from _)))
  have hL : G.diagram.presheaf.action x y ≫ sliceLeftToFunComp b' G H α x =
      u ≫ lift ((fst _ _ ⊗ₘ fst _ _) ≫ G.diagram.presheaf.action x y)
        ((snd _ _ ⊗ₘ snd _ _) ≫ (freeMarkedPresheaf b' flatPoint).action b' b') ≫
        SimplicialPresheafDiagram.component α.hom px := by
    dsimp only [sliceLeftToFunComp, px]
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ SimplicialPresheafDiagram.component α.hom (x, b')) ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    refine Prod.ext rfl ?_
    change ⟨(eId SSet.{u} b').app d PUnit.unit,
        (stdSimplex.isTerminalObj₀.from (G.diagram.presheaf.value x)).app d
          ((G.diagram.presheaf.action x y).app d ⟨f, v⟩)⟩ =
      ((freeMarkedPresheaf b' flatPoint).action b' b').app d
        ⟨(eId SSet.{u} b').app d PUnit.unit, ⟨(eId SSet.{u} b').app d PUnit.unit,
          (stdSimplex.isTerminalObj₀.from
            ((x ⟶[SSet.{u}] y) ⊗ G.diagram.presheaf.value y)).app d ⟨f, v⟩⟩⟩
    rw [freeMarkedPresheaf_action]
    refine Prod.ext ?_ (stdSimplex_zero_subsingleton d _ _)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} b' b') d) _).symm
  have hR : u ≫ (px ⟶[SSet.{u}] py) ◁ SimplicialPresheafDiagram.component α.hom py =
      (x ⟶[SSet.{u}] y) ◁ sliceLeftToFunComp b' G H α y ≫
        ((sliceLeftFunctor b').map x y ▷ H.diagram.presheaf.value py) := by
    dsimp only [sliceLeftToFunComp, u, px, py, sliceLeftFunctor]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    refine Prod.ext rfl ?_
    change (SimplicialPresheafDiagram.component α.hom (y, b')).app d
        ⟨v, ⟨(eId SSet.{u} b').app d PUnit.unit,
          (stdSimplex.isTerminalObj₀.from
            ((x ⟶[SSet.{u}] y) ⊗ G.diagram.presheaf.value y)).app d ⟨f, v⟩⟩⟩ =
      (SimplicialPresheafDiagram.component α.hom (y, b')).app d
        ⟨v, ⟨(eId SSet.{u} b').app d PUnit.unit,
          (stdSimplex.isTerminalObj₀.from (G.diagram.presheaf.value y)).app d v⟩⟩
    congr 2
  dsimp only [px, py, sliceLeftFunctor] at hnat hL hR ⊢
  rw [hL, hnat, ← Category.assoc, hR, Category.assoc]

private theorem sliceLeftToFun_marked (b' : B') (G : MarkedSimplicialPresheafDiagram B)
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint)).obj G ⟶ H)
    (x : B) {e : (Δ[1] : SSet.{u}) ⟶ G.diagram.presheaf.value x} (he : e ∈ G.marked x) :
    e ≫ SimplicialPresheafDiagram.component
      (SimplicialPresheaf.Transformation.ofAction (sliceLeftToFunComp b' G H α)
        (sliceLeftToFun_action b' G H α)) x ∈
      ((restrict (sliceLeftFunctor b')).obj H).marked x := by
  have h := SimplicialPresheaf.Transformation.mapValue_ofAction (sliceLeftToFunComp b' G H α)
    (sliceLeftToFun_action b' G H α) x
  refine (congrArg (fun k ↦ e ≫ k ∈ H.marked (x, b')) h).mpr ?_
  dsimp only [sliceLeftToFunComp]
  rw [← Category.assoc]
  refine α.map_mem (x, b') ⟨?_, ⟨trivial, ?_⟩⟩
  · change (e ≫ lift (𝟙 _) _) ≫ fst _ _ ∈ G.marked x
    rw [Category.assoc, lift_fst, Category.comp_id]
    exact he
  · have hconst : ((e ≫ lift (𝟙 _) (lift (toUnit _ ≫ eId SSet.{u} b') (stdSimplex.isTerminalObj₀.from _))) ≫
        snd _ _) ≫ snd _ _ = SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact hconst ▸ flatPoint.const_mem _

private def sliceLeftToFunData (b' : B') (G : MarkedSimplicialPresheafDiagram B)
    (H : MarkedSimplicialPresheafDiagram (SimplicialCategoryProduct.obj B B'))
    (α : (exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint)).obj G ⟶ H) :
    { β : G ⟶ (restrict (sliceLeftFunctor b')).obj H //
      ∀ x : B, SimplicialPresheafDiagram.component β.hom x =
        lift (𝟙 (G.diagram.presheaf.value x))
          (lift (toUnit (G.diagram.presheaf.value x) ≫ eId SSet.{u} b')
            (stdSimplex.isTerminalObj₀.from (G.diagram.presheaf.value x))) ≫
          SimplicialPresheafDiagram.component α.hom (x, b') } :=
  ⟨⟨SimplicialPresheaf.Transformation.ofAction (sliceLeftToFunComp b' G H α)
      (sliceLeftToFun_action b' G H α),
    fun x _ he ↦ sliceLeftToFun_marked b' G H α x he⟩,
   SimplicialPresheaf.Transformation.mapValue_ofAction (sliceLeftToFunComp b' G H α)
    (sliceLeftToFun_action b' G H α)⟩

/-- Yoneda adjunction `- ⊠ free b' Δ[0]♭ ⊣ restrict (sliceLeftFunctor b')`. -/
def sliceLeftAdjunction (b' : B') :
    exteriorProductLeft (B := B) ((freeMarkedDiagramFunctor b').obj flatPoint) ⊣ restrict (sliceLeftFunctor b') :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun G H ↦
      { toFun := fun α ↦ (sliceLeftToFunData b' G H α).val
        invFun := fun β ↦ (sliceLeftInvData b' G H β).val
        left_inv := fun α ↦ by
          apply Hom.ext
          apply SimplicialPresheafDiagram.hom_ext
          intro x
          refine ((sliceLeftInvData b' G H _).property x).trans ?_
          rw [(sliceLeftToFunData b' G H α).property x.1]
          have hnat := α.hom.action_naturality x (x.1, b')
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          rintro ⟨v, ⟨g, p₀⟩⟩
          have hα := ConcreteCategory.congr_hom (NatTrans.congr_app hnat d)
            ⟨⟨(eId SSet.{u} x.1).app d PUnit.unit, g⟩,
              ⟨v, ⟨(eId SSet.{u} b').app d PUnit.unit,
                (stdSimplex.isTerminalObj₀.from (G.diagram.presheaf.value x.1)).app d v⟩⟩⟩
          change (H.diagram.presheaf.action x (x.1, b')).app d
              ⟨⟨(eId SSet.{u} x.1).app d PUnit.unit, g⟩,
                (SimplicialPresheafDiagram.component α.hom (x.1, b')).app d
                  ⟨v, ⟨(eId SSet.{u} b').app d PUnit.unit,
                    (stdSimplex.isTerminalObj₀.from (G.diagram.presheaf.value x.1)).app d v⟩⟩⟩ =
            (SimplicialPresheafDiagram.component α.hom x).app d ⟨v, ⟨g, p₀⟩⟩
          refine hα.symm.trans ?_
          change (SimplicialPresheafDiagram.component α.hom x).app d
            ((((SimplicialPresheaf.exteriorProduct G.diagram.presheaf
              (freeMarkedPresheaf b' flatPoint)).action x (x.1, b')).app d _)) = _
          congr 1
          rw [SimplicialPresheaf.exteriorProduct_action]
          refine Prod.ext ?_ ?_
          · exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.diagram.presheaf.action_id x.1) d) v
          · rw [freeMarkedPresheaf_action]
            refine Prod.ext ?_ (stdSimplex_zero_subsingleton d _ _)
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} x.2 b') d) g
        right_inv := fun β ↦ by
          apply Hom.ext
          apply SimplicialPresheafDiagram.hom_ext
          intro x
          refine ((sliceLeftToFunData b' G H _).property x).trans ?_
          rw [(sliceLeftInvData b' G H β).property (x, b')]
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          intro v
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app (H.diagram.presheaf.action_id (x, b')) d)
            ((SimplicialPresheafDiagram.component β.hom x).app d v) }
    homEquiv_naturality_left_symm := fun {G₁ G₂ H} f β ↦ by
      apply Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      dsimp only [Equiv.coe_fn_symm_mk]
      refine ((sliceLeftInvData b' G₁ H (f ≫ β)).property x).trans ?_
      refine Eq.trans ?_ (SimplicialPresheafDiagram.component_comp _ _ x).symm
      rw [(sliceLeftInvData b' G₂ H β).property x, comp_hom,
        SimplicialPresheafDiagram.component_comp]
      dsimp only [exteriorProductLeft]
      rw [exteriorProductMap_component_hom, id_hom, SimplicialPresheafDiagram.component_id,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
    homEquiv_naturality_right := fun {G H₁ H₂} α g ↦ by
      apply Hom.ext
      apply SimplicialPresheafDiagram.hom_ext
      intro x
      dsimp only [Equiv.coe_fn_mk]
      refine ((sliceLeftToFunData b' G H₂ (α ≫ g)).property x).trans ?_
      refine Eq.trans ?_ (SimplicialPresheafDiagram.component_comp _ _ x).symm
      rw [(sliceLeftToFunData b' G H₁ α).property x, markedRestrict_component,
        comp_hom, SimplicialPresheafDiagram.component_comp, Category.assoc]
      rfl }

/-- Natural isomorphism `extend (sliceLeftFunctor b') ≅ - ⊠ free b' Δ[0]♭`. -/
def extendSliceLeftIso (b' : B') :
    extend (sliceLeftFunctor (B := B) b') ≅ exteriorProductLeft ((freeMarkedDiagramFunctor b').obj flatPoint) :=
  (extendAdjunction (sliceLeftFunctor b')).leftAdjointUniq (sliceLeftAdjunction b')

end MarkedSimplicialPresheafDiagram

/-! ### Relative-cone component formulas for straightening change-of-base -/

section ConeFormulas

private theorem coherentMarkedStraighteningTargetChange_inv_homEquiv_component
    {S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (P : MarkedSSetOver S) (x : B) :
    SimplicialPresheafDiagram.component
      (((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _
        ((coherentMarkedStraighteningTargetChange φ i).inv.app P)).hom) x =
      coneTargetComponent φ i P.hom.hom x := by
  change SimplicialPresheafDiagram.component
    ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _
      ((coherentStraighteningTargetChange φ i).symm.app (Over.mk P.hom.hom)).hom) x = _
  have hunit : (SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _
      ((coherentStraighteningTargetChange φ i).symm.app (Over.mk P.hom.hom)).hom =
      targetUnit φ i (Over.mk P.hom.hom) :=
    ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv _ _).apply_symm_apply _
  rw [hunit, targetUnit_component]
  rfl

private theorem straighteningLabelEqIso_component
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    {φ₁ φ₂ : coherentRealization.obj S ⟶ B} (h : φ₁ = φ₂) (P : MarkedSSetOver S) (x : B) :
    SimplicialPresheafDiagram.component ((straighteningLabelEqIso h).hom.app P).hom x =
      homMap (isoFromLeg (congrArg (coherentRealization.map P.hom.hom ≫ ·) h)).hom
        (congrArg (fun k : B ⟶ coherentRelativeCone P.hom.hom φ₂ ↦ k.obj x)
          (isoFromLeg_inr (congrArg (coherentRealization.map P.hom.hom ≫ ·) h)))
        (congrArg (fun k ↦ k.obj (coherentConeVertex P.left.obj))
          (isoFromLeg_inl (congrArg (coherentRealization.map P.hom.hom ≫ ·) h))) := by
  subst h
  rw [show ((straighteningLabelEqIso (rfl : φ₁ = φ₁)).hom.app P).hom = 𝟙 _ from rfl,
    SimplicialPresheafDiagram.component_id]
  exact (Category.comp_id _).symm

private theorem coherentRelativeConeSourceChange_inv_inl {T S X : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (r : X ⟶ T) :
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
      (coherentRealization.map r ≫ coherentRealization.map p ≫ φ) ≫
      (coherentRelativeConeSourceChange p φ r).inv =
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
      (coherentRealization.map (r ≫ p) ≫ φ) := by
  rw [← coherentRelativeConeSourceChange_inl p φ r, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem coherentRelativeConeSourceChange_inv_base {T S X : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (r : X ⟶ T) :
    coherentRelativeConeBase r (coherentRealization.map p ≫ φ) ≫
      (coherentRelativeConeSourceChange p φ r).inv =
    coherentRelativeConeBase (r ≫ p) φ := by
  rw [← coherentRelativeConeSourceChange_base p φ r, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem coherentRelativeConeSourceChange_inv_apex {T S X : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (r : X ⟶ T) :
    ((coherentRelativeConeSourceChange p φ r).inv).obj
      (coherentRelativeConeApex r (coherentRealization.map p ≫ φ)) =
    coherentRelativeConeApex (r ≫ p) φ :=
  congrArg (fun k : coherentRealization.obj (simplicialJoin X Δ[0]) ⟶
    coherentRelativeCone (r ≫ p) φ ↦ k.obj (coherentConeVertex X))
    (coherentRelativeConeSourceChange_inv_inl p φ r)

private theorem coherentStraighteningSourceChange_inv_component {T S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (p : T ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (P : Over T) (x : B) :
    SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange p φ).inv.app P) x =
      homMap (coherentRelativeConeSourceChange p φ P.hom).inv
        (congrArg (fun k : B ⟶ coherentRelativeCone (P.hom ≫ p) φ ↦ k.obj x)
          (coherentRelativeConeSourceChange_inv_base p φ P.hom))
        (coherentRelativeConeSourceChange_inv_apex p φ P.hom) := by
  have hcancel :
      SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange p φ).hom.app P) x ≫
        SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange p φ).inv.app P) x =
      𝟙 _ := by
    rw [← SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheafDiagram.component (((coherentStraighteningSourceChange p φ).app P).hom ≫
      ((coherentStraighteningSourceChange p φ).app P).inv) x = 𝟙 _
    rw [Iso.hom_inv_id, SimplicialPresheafDiagram.component_id]
  have hcancel2 :
      SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange p φ).hom.app P) x ≫
        homMap (coherentRelativeConeSourceChange p φ P.hom).inv
          (congrArg (fun k : B ⟶ coherentRelativeCone (P.hom ≫ p) φ ↦ k.obj x)
            (coherentRelativeConeSourceChange_inv_base p φ P.hom))
          (coherentRelativeConeSourceChange_inv_apex p φ P.hom) = 𝟙 _ := by
    rw [coherentStraighteningSourceChange_hom_component]
    have hcomp := homMap_comp (Iso.hom_inv_id (coherentRelativeConeSourceChange p φ P.hom))
      (congrArg (fun k : B ⟶ coherentRelativeCone P.hom (coherentRealization.map p ≫ φ) ↦ k.obj x)
        (coherentRelativeConeSourceChange_base p φ P.hom))
      (coherentRelativeConeSourceChange_apex p φ P.hom)
      (congrArg (fun k : B ⟶ coherentRelativeCone (P.hom ≫ p) φ ↦ k.obj x)
        (coherentRelativeConeSourceChange_inv_base p φ P.hom))
      (coherentRelativeConeSourceChange_inv_apex p φ P.hom)
      rfl rfl
    rw [hcomp]
    change EnrichedFunctor.map (𝟙 (coherentRelativeCone (P.hom ≫ p) φ)) _ _ ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id]
    rfl
  have hiso : IsIso (SimplicialPresheafDiagram.component
      ((coherentStraighteningSourceChange p φ).hom.app P) x) := by
    let e := ((coherentStraighteningSourceChange p φ).app P)
    refine ⟨⟨SimplicialPresheafDiagram.component e.inv x, hcancel, ?_⟩⟩
    rw [← SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheafDiagram.component (e.inv ≫ e.hom) x = 𝟙 _
    rw [Iso.inv_hom_id, SimplicialPresheafDiagram.component_id]
  exact (cancel_epi (SimplicialPresheafDiagram.component
    ((coherentStraighteningSourceChange p φ).hom.app P) x)).1 (hcancel.trans hcancel2.symm)

/-- The canonical relative-cone morphism for a general change of base and target. -/
private def generalConeMor {X Y S T : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (r : X ⟶ S) (q : Y ⟶ T) (φ : coherentRealization.obj S ⟶ B) (ψ : coherentRealization.obj T ⟶ D)
    (f : X ⟶ Y) (k : B ⟶ D)
    (w : coherentRealization.map r ≫ φ ≫ k = coherentRealization.map f ≫ coherentRealization.map q ≫ ψ) :
    coherentRelativeCone r φ ⟶ coherentRelativeCone q ψ :=
  pushout.desc
    (coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl Y (Δ[0] : SSet.{u})))
        (coherentRealization.map q ≫ ψ))
    (k ≫ coherentRelativeConeBase q ψ)
    (by
      calc coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})) ≫
            coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
            pushout.inl (coherentRealization.map (simplicialJoinInl Y (Δ[0] : SSet.{u})))
              (coherentRealization.map q ≫ ψ)
          = coherentRealization.map (f ≫ simplicialJoinInl Y (Δ[0] : SSet.{u})) ≫
              pushout.inl _ _ := by
              rw [← Category.assoc, ← coherentRealization.map_comp,
                simplicialJoinInl_naturality f (𝟙 _)]
        _ = coherentRealization.map f ≫
              (coherentRealization.map q ≫ ψ) ≫ coherentRelativeConeBase q ψ := by
              rw [coherentRealization.map_comp, Category.assoc, pushout.condition]
        _ = (coherentRealization.map r ≫ φ) ≫ k ≫ coherentRelativeConeBase q ψ := by
              rw [← Category.assoc, ← w]
              simp only [Category.assoc])

private theorem generalConeMor_inl {X Y S T : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (r : X ⟶ S) (q : Y ⟶ T) (φ : coherentRealization.obj S ⟶ B) (ψ : coherentRealization.obj T ⟶ D)
    (f : X ⟶ Y) (k : B ⟶ D)
    (w : coherentRealization.map r ≫ φ ≫ k = coherentRealization.map f ≫ coherentRealization.map q ≫ ψ) :
    pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
        (coherentRealization.map r ≫ φ) ≫ generalConeMor r q φ ψ f k w =
      coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        pushout.inl (coherentRealization.map (simplicialJoinInl Y (Δ[0] : SSet.{u})))
          (coherentRealization.map q ≫ ψ) :=
  pushout.inl_desc _ _ _

private theorem generalConeMor_base {X Y S T : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (r : X ⟶ S) (q : Y ⟶ T) (φ : coherentRealization.obj S ⟶ B) (ψ : coherentRealization.obj T ⟶ D)
    (f : X ⟶ Y) (k : B ⟶ D)
    (w : coherentRealization.map r ≫ φ ≫ k = coherentRealization.map f ≫ coherentRealization.map q ≫ ψ) :
    coherentRelativeConeBase r φ ≫ generalConeMor r q φ ψ f k w =
      k ≫ coherentRelativeConeBase q ψ :=
  pushout.inr_desc _ _ _

private theorem generalConeMor_apex {X Y S T : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (r : X ⟶ S) (q : Y ⟶ T) (φ : coherentRealization.obj S ⟶ B) (ψ : coherentRealization.obj T ⟶ D)
    (f : X ⟶ Y) (k : B ⟶ D)
    (w : coherentRealization.map r ≫ φ ≫ k = coherentRealization.map f ≫ coherentRealization.map q ≫ ψ) :
    (generalConeMor r q φ ψ f k w).obj (coherentRelativeConeApex r φ) =
      coherentRelativeConeApex q ψ := by
  have h1 := congrArg (fun t ↦ t.obj (coherentConeVertex X)) (generalConeMor_inl r q φ ψ f k w)
  have h2 : (coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})))).obj
      (coherentConeVertex X) = coherentConeVertex Y := by
    have hr := simplicialJoinInr_naturality f (𝟙 (Δ[0] : SSet.{u}))
    have h0 : coherentConeVertex X =
        (coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u}))).obj
          straighteningPointObject := by
      unfold coherentConeVertex straighteningPointObject
      rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]
    have h0' : coherentConeVertex Y =
        (coherentRealization.map (simplicialJoinInr Y (Δ[0] : SSet.{u}))).obj
          straighteningPointObject := by
      unfold coherentConeVertex straighteningPointObject
      rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]
    rw [h0, h0']
    change (coherentRealization.map (simplicialJoinInr X (Δ[0] : SSet.{u})) ≫
      coherentRealization.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})))).obj _ = _
    rw [← coherentRealization.map_comp, hr, Category.id_comp]
  exact h1.trans (congrArg _ h2)

private theorem straighteningProdFirstCoord_component_eq_homMap
    {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (φ' : coherentRealization.obj S' ⟶ B')
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S') (x : SimplicialCategoryProduct.obj B B') :
    let w : coherentRealization.map (M.hom.hom ⊗ₘ M'.hom.hom) ≫
        exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
        coherentRealization.map (fst M.left.obj M'.left.obj) ≫
          coherentRealization.map M.hom.hom ≫ φ := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁, ← Category.assoc,
        ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp,
        tensorHom_fst]
    SimplicialPresheafDiagram.component
      (straighteningProdFirstCoord φ φ' M M').hom x =
      homMap (generalConeMor (M.hom.hom ⊗ₘ M'.hom.hom) M.hom.hom (exteriorProductLabel φ φ') φ
        (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w)
        (congrArg (fun t ↦ t.obj x) (generalConeMor_base _ _ _ _ _ _ w))
        (generalConeMor_apex _ _ _ _ _ _ w) := by
  intro w
  let P := (MarkedSSet.exteriorProduct M').obj M
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
      coherentRealization.map (fst S S') ≫ φ := SimplicialCategoryProduct.pair_π₁ _ _
  let step1 := (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
      (SimplicialCategoryProduct.π₁ B B')).inv.app P ≫
      (straighteningLabelEqIso hlabel).hom.app P
  let step2 := (coherentMarkedStraighteningSourceChange (fst S S') φ).inv.app P ≫
      (coherentMarkedStraighteningFunctor φ).map (markedExteriorProductFst M M')
  have hcomp :
      SimplicialPresheafDiagram.component (straighteningProdFirstCoord φ φ' M M').hom x =
      coneTargetComponent (exteriorProductLabel φ φ') (SimplicialCategoryProduct.π₁ B B') P.hom.hom x ≫
      SimplicialPresheafDiagram.component ((straighteningLabelEqIso hlabel).hom.app P).hom x.1 ≫
      SimplicialPresheafDiagram.component ((coherentMarkedStraighteningSourceChange (fst S S') φ).inv.app P).hom x.1 ≫
      SimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ).map
        (markedExteriorProductFst M M')).hom x.1 := by
    change SimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₁ B B')).homEquiv _ _
        (step1 ≫ step2)).hom x = _
    have hun : (MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₁ B B')).homEquiv _ _
        ((coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
          (SimplicialCategoryProduct.π₁ B B')).inv.app P ≫
          ((straighteningLabelEqIso hlabel).hom.app P ≫ step2)) =
        (MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₁ B B')).homEquiv _ _
          ((coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
            (SimplicialCategoryProduct.π₁ B B')).inv.app P) ≫
          (MarkedSimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₁ B B')).map
            ((straighteningLabelEqIso hlabel).hom.app P ≫ step2) :=
      (MarkedSimplicialPresheafDiagram.extendAdjunction _).homEquiv_naturality_right _ _
    have hsplit : (step1 ≫ step2) =
        (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
          (SimplicialCategoryProduct.π₁ B B')).inv.app P ≫
          ((straighteningLabelEqIso hlabel).hom.app P ≫ step2) := Category.assoc _ _ _
    rw [hsplit, hun]
    change SimplicialPresheafDiagram.component (_ ≫ _) x = _
    rw [SimplicialPresheafDiagram.component_comp,
      coherentMarkedStraighteningTargetChange_inv_homEquiv_component]
    change _ ≫ SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₁ B B')).map _) x = _
    rw [SimplicialPresheafDiagram.restrict_component]
    simp only [step2, MarkedSimplicialPresheafDiagram.comp_hom,
      SimplicialPresheafDiagram.component_comp]
    rfl
  rw [hcomp, straighteningLabelEqIso_component,
    show SimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningSourceChange (fst S S') φ).inv.app P).hom x.1 =
      SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange (fst S S') φ).inv.app (Over.mk P.hom.hom)) x.1 from rfl,
    coherentStraighteningSourceChange_inv_component,
    show SimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ).map (markedExteriorProductFst M M')).hom x.1 =
      SimplicialPresheafDiagram.component
        ((coherentStraighteningFunctor φ).map
          (Over.homMk (fst M.left.obj M'.left.obj) (tensorHom_fst M.hom.hom M'.hom.hom).symm :
            Over.mk (P.hom.hom ≫ fst S S') ⟶ Over.mk M.hom.hom)) x.1 from rfl,
    coherentStraighteningFunctor_map_component]
  let c1 := coneTargetMap (exteriorProductLabel φ φ') (SimplicialCategoryProduct.π₁ B B') P.hom.hom
  let c2 := (isoFromLeg (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)).hom
  let c3 := (coherentRelativeConeSourceChange (fst S S') φ P.hom.hom).inv
  let c4 := coherentRelativeConeMap (fst M.left.obj M'.left.obj) (tensorHom_fst M.hom.hom M'.hom.hom).symm φ
  have h12_free : coneFree P.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2) =
      coneFree P.hom.hom (coherentRealization.map (fst S S') ≫ φ) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c2) (coneTargetMap_free (exteriorProductLabel φ φ')
        (SimplicialCategoryProduct.π₁ B B') P.hom.hom)).trans (isoFromLeg_inl _))
  have h12_base : coherentRelativeConeBase P.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2) =
      SimplicialCategoryProduct.π₁ B B' ≫ coherentRelativeConeBase P.hom.hom (coherentRealization.map (fst S S') ≫ φ) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c2) (coneTargetMap_base (exteriorProductLabel φ φ')
        (SimplicialCategoryProduct.π₁ B B') P.hom.hom)).trans
        ((Category.assoc _ _ _).trans (congrArg (SimplicialCategoryProduct.π₁ B B' ≫ ·) (isoFromLeg_inr _))))
  have h123_free : coneFree P.hom.hom (exteriorProductLabel φ φ') ≫ ((c1 ≫ c2) ≫ c3) =
      coneFree (P.hom.hom ≫ fst S S') φ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c3) h12_free).trans (coherentRelativeConeSourceChange_inv_inl (fst S S') φ P.hom.hom))
  have h123_base : coherentRelativeConeBase P.hom.hom (exteriorProductLabel φ φ') ≫ ((c1 ≫ c2) ≫ c3) =
      SimplicialCategoryProduct.π₁ B B' ≫ coherentRelativeConeBase (P.hom.hom ≫ fst S S') φ :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c3) h12_base).trans
        ((Category.assoc _ _ _).trans
          (congrArg (SimplicialCategoryProduct.π₁ B B' ≫ ·)
            (coherentRelativeConeSourceChange_inv_base (fst S S') φ P.hom.hom))))
  have hcone : ((c1 ≫ c2) ≫ c3) ≫ c4 =
      generalConeMor (M.hom.hom ⊗ₘ M'.hom.hom) M.hom.hom (exteriorProductLabel φ φ') φ
        (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w := by
    apply pushout.hom_ext
    · change coneFree P.hom.hom (exteriorProductLabel φ φ') ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
      rw [← Category.assoc, h123_free, coherentRelativeConeMap_coneLeg]
      exact (generalConeMor_inl (M.hom.hom ⊗ₘ M'.hom.hom) M.hom.hom (exteriorProductLabel φ φ') φ
        (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w).symm
    · change coherentRelativeConeBase P.hom.hom (exteriorProductLabel φ φ') ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
      rw [← Category.assoc, h123_base, Category.assoc, coherentRelativeConeMap_base]
      exact (generalConeMor_base (M.hom.hom ⊗ₘ M'.hom.hom) M.hom.hom (exteriorProductLabel φ φ') φ
        (fst M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w).symm
  rw [← Category.assoc, ← Category.assoc]
  have h12 := homMap_comp (H := c1 ≫ c2) rfl
    (coneTargetMap_old _ _ _ x) (coneTargetMap_vertex _ _ _)
    (congrArg (fun k ↦ k.obj x.1) (isoFromLeg_inr (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)))
    (congrArg (fun k ↦ k.obj (coherentConeVertex P.left.obj))
      (isoFromLeg_inl (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)))
    (congrArg (fun t ↦ t.obj x) h12_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h12_free)
  rw [h12]
  have h123 := homMap_comp (H := (c1 ≫ c2) ≫ c3) rfl
    (congrArg (fun t ↦ t.obj x) h12_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h12_free)
    (congrArg (fun k ↦ k.obj x.1) (coherentRelativeConeSourceChange_inv_base (fst S S') φ P.hom.hom))
    (coherentRelativeConeSourceChange_inv_apex (fst S S') φ P.hom.hom)
    (congrArg (fun t ↦ t.obj x) h123_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h123_free)
  change (homMap (c1 ≫ c2) _ _ ≫ homMap c3 _ _) ≫ homMap c4 _ _ = _
  rw [h123]
  exact homMap_comp hcone
    (congrArg (fun t ↦ t.obj x) h123_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h123_free)
    (congrArg (fun k ↦ k.obj x.1) (coherentRelativeConeMap_base (fst M.left.obj M'.left.obj) (tensorHom_fst M.hom.hom M'.hom.hom).symm φ))
    (coherentRelativeConeMap_apex φ (fst M.left.obj M'.left.obj) (tensorHom_fst M.hom.hom M'.hom.hom).symm)
    (congrArg (fun t ↦ t.obj x) (generalConeMor_base _ _ _ _ _ _ w))
    (generalConeMor_apex _ _ _ _ _ _ w)

private theorem straighteningProdSecondCoord_component_eq_homMap
    {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (φ' : coherentRealization.obj S' ⟶ B')
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S') (x : SimplicialCategoryProduct.obj B B') :
    let w : coherentRealization.map (M.hom.hom ⊗ₘ M'.hom.hom) ≫
        exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
        coherentRealization.map (snd M.left.obj M'.left.obj) ≫
          coherentRealization.map M'.hom.hom ≫ φ' := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂, ← Category.assoc,
        ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp,
        tensorHom_snd]
    SimplicialPresheafDiagram.component
      (straighteningProdSecondCoord φ φ' M M').hom x =
      homMap (generalConeMor (M.hom.hom ⊗ₘ M'.hom.hom) M'.hom.hom (exteriorProductLabel φ φ') φ'
        (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w)
        (congrArg (fun t ↦ t.obj x) (generalConeMor_base _ _ _ _ _ _ w))
        (generalConeMor_apex _ _ _ _ _ _ w) := by
  intro w
  let P := (MarkedSSet.exteriorProduct M').obj M
  let hlabel : exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
      coherentRealization.map (snd S S') ≫ φ' := SimplicialCategoryProduct.pair_π₂ _ _
  let step1 := (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
      (SimplicialCategoryProduct.π₂ B B')).inv.app P ≫
      (straighteningLabelEqIso hlabel).hom.app P
  let step2 := (coherentMarkedStraighteningSourceChange (snd S S') φ').inv.app P ≫
      (coherentMarkedStraighteningFunctor φ').map (markedExteriorProductSnd M M')
  have hcomp :
      SimplicialPresheafDiagram.component (straighteningProdSecondCoord φ φ' M M').hom x =
      coneTargetComponent (exteriorProductLabel φ φ') (SimplicialCategoryProduct.π₂ B B') P.hom.hom x ≫
      SimplicialPresheafDiagram.component ((straighteningLabelEqIso hlabel).hom.app P).hom x.2 ≫
      SimplicialPresheafDiagram.component ((coherentMarkedStraighteningSourceChange (snd S S') φ').inv.app P).hom x.2 ≫
      SimplicialPresheafDiagram.component ((coherentMarkedStraighteningFunctor φ').map
        (markedExteriorProductSnd M M')).hom x.2 := by
    change SimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₂ B B')).homEquiv _ _
        (step1 ≫ step2)).hom x = _
    have hun : (MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₂ B B')).homEquiv _ _
        ((coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
          (SimplicialCategoryProduct.π₂ B B')).inv.app P ≫
          ((straighteningLabelEqIso hlabel).hom.app P ≫ step2)) =
        (MarkedSimplicialPresheafDiagram.extendAdjunction (SimplicialCategoryProduct.π₂ B B')).homEquiv _ _
          ((coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
            (SimplicialCategoryProduct.π₂ B B')).inv.app P) ≫
          (MarkedSimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₂ B B')).map
            ((straighteningLabelEqIso hlabel).hom.app P ≫ step2) :=
      (MarkedSimplicialPresheafDiagram.extendAdjunction _).homEquiv_naturality_right _ _
    have hsplit : (step1 ≫ step2) =
        (coherentMarkedStraighteningTargetChange (exteriorProductLabel φ φ')
          (SimplicialCategoryProduct.π₂ B B')).inv.app P ≫
          ((straighteningLabelEqIso hlabel).hom.app P ≫ step2) := Category.assoc _ _ _
    rw [hsplit, hun]
    change SimplicialPresheafDiagram.component (_ ≫ _) x = _
    rw [SimplicialPresheafDiagram.component_comp,
      coherentMarkedStraighteningTargetChange_inv_homEquiv_component]
    change _ ≫ SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.restrict (SimplicialCategoryProduct.π₂ B B')).map _) x = _
    rw [SimplicialPresheafDiagram.restrict_component]
    simp only [step2, MarkedSimplicialPresheafDiagram.comp_hom,
      SimplicialPresheafDiagram.component_comp]
    rfl
  rw [hcomp, straighteningLabelEqIso_component,
    show SimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningSourceChange (snd S S') φ').inv.app P).hom x.2 =
      SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange (snd S S') φ').inv.app (Over.mk P.hom.hom)) x.2 from rfl,
    coherentStraighteningSourceChange_inv_component,
    show SimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningFunctor φ').map (markedExteriorProductSnd M M')).hom x.2 =
      SimplicialPresheafDiagram.component
        ((coherentStraighteningFunctor φ').map
          (Over.homMk (snd M.left.obj M'.left.obj) (tensorHom_snd M.hom.hom M'.hom.hom).symm :
            Over.mk (P.hom.hom ≫ snd S S') ⟶ Over.mk M'.hom.hom)) x.2 from rfl,
    coherentStraighteningFunctor_map_component]
  let c1 := coneTargetMap (exteriorProductLabel φ φ') (SimplicialCategoryProduct.π₂ B B') P.hom.hom
  let c2 := (isoFromLeg (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)).hom
  let c3 := (coherentRelativeConeSourceChange (snd S S') φ' P.hom.hom).inv
  let c4 := coherentRelativeConeMap (snd M.left.obj M'.left.obj) (tensorHom_snd M.hom.hom M'.hom.hom).symm φ'
  have h12_free : coneFree P.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2) =
      coneFree P.hom.hom (coherentRealization.map (snd S S') ≫ φ') :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c2) (coneTargetMap_free (exteriorProductLabel φ φ')
        (SimplicialCategoryProduct.π₂ B B') P.hom.hom)).trans (isoFromLeg_inl _))
  have h12_base : coherentRelativeConeBase P.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2) =
      SimplicialCategoryProduct.π₂ B B' ≫ coherentRelativeConeBase P.hom.hom (coherentRealization.map (snd S S') ≫ φ') :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c2) (coneTargetMap_base (exteriorProductLabel φ φ')
        (SimplicialCategoryProduct.π₂ B B') P.hom.hom)).trans
        ((Category.assoc _ _ _).trans (congrArg (SimplicialCategoryProduct.π₂ B B' ≫ ·) (isoFromLeg_inr _))))
  have h123_free : coneFree P.hom.hom (exteriorProductLabel φ φ') ≫ ((c1 ≫ c2) ≫ c3) =
      coneFree (P.hom.hom ≫ snd S S') φ' :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c3) h12_free).trans (coherentRelativeConeSourceChange_inv_inl (snd S S') φ' P.hom.hom))
  have h123_base : coherentRelativeConeBase P.hom.hom (exteriorProductLabel φ φ') ≫ ((c1 ≫ c2) ≫ c3) =
      SimplicialCategoryProduct.π₂ B B' ≫ coherentRelativeConeBase (P.hom.hom ≫ snd S S') φ' :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c3) h12_base).trans
        ((Category.assoc _ _ _).trans
          (congrArg (SimplicialCategoryProduct.π₂ B B' ≫ ·)
            (coherentRelativeConeSourceChange_inv_base (snd S S') φ' P.hom.hom))))
  have hcone : ((c1 ≫ c2) ≫ c3) ≫ c4 =
      generalConeMor (M.hom.hom ⊗ₘ M'.hom.hom) M'.hom.hom (exteriorProductLabel φ φ') φ'
        (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w := by
    apply pushout.hom_ext
    · change coneFree P.hom.hom (exteriorProductLabel φ φ') ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
      rw [← Category.assoc, h123_free, coherentRelativeConeMap_coneLeg]
      exact (generalConeMor_inl (M.hom.hom ⊗ₘ M'.hom.hom) M'.hom.hom (exteriorProductLabel φ φ') φ'
        (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w).symm
    · change coherentRelativeConeBase P.hom.hom (exteriorProductLabel φ φ') ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
      rw [← Category.assoc, h123_base, Category.assoc, coherentRelativeConeMap_base]
      exact (generalConeMor_base (M.hom.hom ⊗ₘ M'.hom.hom) M'.hom.hom (exteriorProductLabel φ φ') φ'
        (snd M.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w).symm
  rw [← Category.assoc, ← Category.assoc]
  have h12 := homMap_comp (H := c1 ≫ c2) rfl
    (coneTargetMap_old _ _ _ x) (coneTargetMap_vertex _ _ _)
    (congrArg (fun k ↦ k.obj x.2) (isoFromLeg_inr (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)))
    (congrArg (fun k ↦ k.obj (coherentConeVertex P.left.obj))
      (isoFromLeg_inl (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)))
    (congrArg (fun t ↦ t.obj x) h12_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h12_free)
  rw [h12]
  have h123 := homMap_comp (H := (c1 ≫ c2) ≫ c3) rfl
    (congrArg (fun t ↦ t.obj x) h12_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h12_free)
    (congrArg (fun k ↦ k.obj x.2) (coherentRelativeConeSourceChange_inv_base (snd S S') φ' P.hom.hom))
    (coherentRelativeConeSourceChange_inv_apex (snd S S') φ' P.hom.hom)
    (congrArg (fun t ↦ t.obj x) h123_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h123_free)
  change (homMap (c1 ≫ c2) _ _ ≫ homMap c3 _ _) ≫ homMap c4 _ _ = _
  rw [h123]
  exact homMap_comp hcone
    (congrArg (fun t ↦ t.obj x) h123_base)
    (congrArg (fun t ↦ t.obj (coherentConeVertex P.left.obj)) h123_free)
    (congrArg (fun k ↦ k.obj x.2) (coherentRelativeConeMap_base (snd M.left.obj M'.left.obj) (tensorHom_snd M.hom.hom M'.hom.hom).symm φ'))
    (coherentRelativeConeMap_apex φ' (snd M.left.obj M'.left.obj) (tensorHom_snd M.hom.hom M'.hom.hom).symm)
    (congrArg (fun t ↦ t.obj x) (generalConeMor_base _ _ _ _ _ _ w))
    (generalConeMor_apex _ _ _ _ _ _ w)

end ConeFormulas

/-! ### Straightening of `Δ[0]♭` and point cases of `s_{M, M'}` -/

section PointCases

variable {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B) (φ' : coherentRealization.obj S' ⟶ B')

private def isTerminal_pointStraightening_value
    (x : coherentRealization.obj (Δ[0] : SSet.{u})) :
    IsTerminal (((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj
      (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})))).value x) := by
  have hx := pointObject_unique x
  subst hx
  have hq : (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hval : ((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj
      (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})))).value
      straighteningPointObject =
      markedPointStraightening (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) := by
    change (coherentMarkedStraightening (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))
      (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity).value straighteningPointObject =
      (coherentMarkedStraightening (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u})) straighteningPointIdentity).value
        straighteningPointObject
    rw [hq]
  haveI : IsIso (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))) :=
    isIso_markedPointStraighteningComparison_of_le_one (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) 0
      (by omega) (Iso.refl _)
  exact hval ▸ MarkedSimplicialPresheafDiagram.isTerminalFlatPoint.ofIso
    (asIso (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u})))).symm

private def isTerminal_pointStraightening_sset
    (x : coherentRealization.obj (Δ[0] : SSet.{u})) :
    IsTerminal (((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj
      (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})))).diagram.presheaf.value x) := by
  have hx := pointObject_unique x
  subst hx
  have hq : (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hval : ((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj
      (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})))).diagram.presheaf.value
      straighteningPointObject =
      (markedPointStraightening (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))).obj := by
    change (coherentStraighteningPresheaf (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity).value
      straighteningPointObject =
      (coherentStraighteningPresheaf (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
        straighteningPointIdentity).value straighteningPointObject
    rw [hq]
  haveI : IsIso (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))) :=
    isIso_markedPointStraighteningComparison_of_le_one (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) 0
      (by omega) (Iso.refl _)
  haveI : IsIso (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))).hom :=
    ⟨⟨(inv (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u})))).hom,
      congrArg MarkedSSet.Hom.hom (IsIso.hom_inv_id (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u})))),
      congrArg MarkedSSet.Hom.hom (IsIso.inv_hom_id (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))))⟩⟩
  exact hval ▸ stdSimplex.isTerminalObj₀.ofIso
    (asIso (markedPointStraighteningComparison (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))).hom).symm

/-- On `B₀ = C[Δ[0]]`, marked straightening of `Δ[0]♭` is isomorphic to `free b₀ Δ[0]♭`. -/
private def pointIdentityStraighteningFreeIso :
    (coherentMarkedStraighteningFunctor straighteningPointIdentity.{u}).obj
        (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))) ≅
      (freeMarkedDiagramFunctor straighteningPointObject).obj
        (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) := by
  let F := (coherentMarkedStraighteningFunctor straighteningPointIdentity.{u}).obj
    (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})))
  let G := (freeMarkedDiagramFunctor straighteningPointObject).obj
    (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))
  have hF (x : coherentRealization.obj (Δ[0] : SSet.{u})) : IsTerminal (F.value x) :=
    isTerminal_pointStraightening_value x
  have hF_sset (x : coherentRealization.obj (Δ[0] : SSet.{u})) :
      IsTerminal (F.diagram.presheaf.value x) :=
    isTerminal_pointStraightening_sset x
  have hG (x : coherentRealization.obj (Δ[0] : SSet.{u})) : IsTerminal (G.value x) := by
    let toHom (Z : MarkedSSet.{u}) : Z.obj ⟶ (x ⟶[SSet.{u}] straighteningPointObject) :=
      { app := fun d ↦ TypeCat.ofHom fun _ ↦ by
          have hx := pointObject_unique x
          subst hx
          exact (eId SSet.{u} straighteningPointObject).app d PUnit.unit
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext
          intro _
          exact (pointHom_subsingleton _ _ _).elim _ _ }
    exact IsTerminal.ofUniqueHom
      (fun Z ↦ ⟨lift (toHom Z) (stdSimplex.isTerminalObj₀.from Z.obj), fun {e} _ ↦
        ⟨trivial, by
          have h : (e ≫ lift (toHom Z) (stdSimplex.isTerminalObj₀.from Z.obj)) ≫ snd _ _ =
              SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          exact h ▸ MarkedSimplicialPresheafDiagram.flatPoint.const_mem _⟩⟩)
      (fun Z f ↦ by
        apply MarkedSSet.hom_ext
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
          exact (pointHom_subsingleton _ _ _).elim _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  let toG : F ⟶ G :=
    ⟨SimplicialPresheaf.Transformation.ofAction (fun x ↦ ((hG x).from (F.value x)).hom)
      (fun x y ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
          exact (pointHom_subsingleton _ _ _).elim _ _
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _),
      fun x e he ↦ by
        change e ≫ (SimplicialPresheaf.Transformation.ofAction _ _).mapValue x ∈ G.marked x
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact ((hG x).from (F.value x)).map_mem he⟩
  let toF : G ⟶ F :=
    ⟨SimplicialPresheaf.Transformation.ofAction (fun x ↦ ((hF x).from (G.value x)).hom)
      (fun x y ↦ (hF_sset x).hom_ext _ _),
      fun x e he ↦ by
        change e ≫ (SimplicialPresheaf.Transformation.ofAction _ _).mapValue x ∈ F.marked x
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact ((hF x).from (G.value x)).map_mem he⟩
  refine ⟨toG, toF, ?_, ?_⟩
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact (hF_sset x).hom_ext _ _
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      exact (pointHom_subsingleton _ _ _).elim _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Marked straightening of a point `Δ[0]♭ → S♯` is isomorphic to the free diagram at
its label `φ(p(0))` on `Δ[0]♭`. -/
def coherentMarkedStraighteningPointIso (p : (Δ[0] : SSet.{u}) ⟶ S) :
    (coherentMarkedStraighteningFunctor φ).obj
        (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p) ≅
      (freeMarkedDiagramFunctor
        ((coherentRealization.map p ≫ φ).obj straighteningPointObject)).obj
        (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) := by
  let P₀ : MarkedSSetOver (Δ[0] : SSet.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
  let isoOver : MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p ≅
      (Over.map (MarkedSSet.sharp.map p)).obj P₀ :=
    Over.isoMk (Iso.refl _) (MarkedSSet.hom_ext (Category.id_comp _))
  let ψ : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ B := coherentRealization.map p ≫ φ
  have hlabel : ψ = straighteningPointIdentity ≫ ψ := (Category.id_comp ψ).symm
  exact (coherentMarkedStraighteningFunctor φ).mapIso isoOver ≪≫
    (coherentMarkedStraighteningSourceChange p φ).app P₀ ≪≫
    (straighteningLabelEqIso hlabel).app P₀ ≪≫
    (coherentMarkedStraighteningTargetChange straighteningPointIdentity ψ).app P₀ ≪≫
    (MarkedSimplicialPresheafDiagram.extend ψ).mapIso pointIdentityStraighteningFreeIso ≪≫
    (MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).app _

private theorem straighteningLabelEqIso_inv_app {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    {φ₁ φ₂ : coherentRealization.obj S ⟶ B} (h : φ₁ = φ₂) (P : MarkedSSetOver S) :
    (straighteningLabelEqIso h).inv.app P = (straighteningLabelEqIso h.symm).hom.app P := by
  subst h
  rfl

private theorem coherentMarkedStraighteningPointIso_unit_component (p : (Δ[0] : SSet.{u}) ⟶ S) :
    let ψ : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ B := coherentRealization.map p ≫ φ
    let b : B := ψ.obj straighteningPointObject
    let w : coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ straighteningPointIdentity ≫ ψ =
        coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ coherentRealization.map p ≫ φ := by
      rw [Category.id_comp]
    homMap (generalConeMor (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w)
        (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w))
        (generalConeMor_apex _ _ _ _ _ _ w) ≫
      SimplicialPresheafDiagram.component (coherentMarkedStraighteningPointIso φ p).hom.hom b =
      lift (toUnit _ ≫ eId SSet.{u} b) (stdSimplex.isTerminalObj₀.from _) := by
  intro ψ b w
  let P₀ : MarkedSSetOver (Δ[0] : SSet.{u}) :=
    MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
  let isoOver : MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p ≅
      (Over.map (MarkedSSet.sharp.map p)).obj P₀ :=
    Over.isoMk (Iso.refl _) (MarkedSSet.hom_ext (Category.id_comp _))
  have hlabel : ψ = straighteningPointIdentity ≫ ψ := (Category.id_comp ψ).symm
  let mid : (coherentMarkedStraighteningFunctor φ).obj
      (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p) ≅
      (MarkedSimplicialPresheafDiagram.extend ψ).obj
        ((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj P₀) :=
    (coherentMarkedStraighteningFunctor φ).mapIso isoOver ≪≫
    (coherentMarkedStraighteningSourceChange p φ).app P₀ ≪≫
    (straighteningLabelEqIso hlabel).app P₀ ≪≫
    (coherentMarkedStraighteningTargetChange straighteningPointIdentity ψ).app P₀
  -- First show `homMap (generalConeMor ...) ≫ mid.hom at b` is `extendUnitComponent ψ _ b₀`.
  have hmid :
      homMap (generalConeMor (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w)
          (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w))
          (generalConeMor_apex _ _ _ _ _ _ w) ≫
        SimplicialPresheafDiagram.component mid.hom.hom b =
      MarkedSimplicialPresheafDiagram.extendUnitComponent ψ
        ((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj P₀)
        straighteningPointObject := by
    have : Mono (SimplicialPresheafDiagram.component mid.inv.hom b) :=
      MarkedSimplicialPresheafDiagram.mono_component_of_isIso mid.inv b
    apply (cancel_mono (SimplicialPresheafDiagram.component mid.inv.hom b)).1
    rw [Category.assoc, ← SimplicialPresheafDiagram.component_comp,
      show mid.hom.hom ≫ mid.inv.hom = 𝟙 _ from congrArg MarkedSimplicialPresheafDiagram.Hom.hom mid.hom_inv_id,
      SimplicialPresheafDiagram.component_id]
    change homMap (generalConeMor (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w)
      (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w))
      (generalConeMor_apex _ _ _ _ _ _ w) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    have hunit_mid :
        MarkedSimplicialPresheafDiagram.extendUnitComponent ψ
          ((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj P₀)
          straighteningPointObject ≫
          SimplicialPresheafDiagram.component mid.inv.hom b =
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.extendAdjunction ψ).homEquiv _ _ mid.inv).hom
            straighteningPointObject :=
      (MarkedSimplicialPresheafDiagram.homEquiv_component ψ _ _ mid.inv.hom straighteningPointObject).symm
    rw [hunit_mid]
    have hmid_inv : mid.inv =
        (coherentMarkedStraighteningTargetChange straighteningPointIdentity ψ).inv.app P₀ ≫
        (straighteningLabelEqIso hlabel).inv.app P₀ ≫
        (coherentMarkedStraighteningSourceChange p φ).inv.app P₀ ≫
        (coherentMarkedStraighteningFunctor φ).map isoOver.inv := by
      simp [mid, Category.assoc]
    rw [hmid_inv, (MarkedSimplicialPresheafDiagram.extendAdjunction ψ).homEquiv_naturality_right,
      MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
      coherentMarkedStraighteningTargetChange_inv_homEquiv_component,
      MarkedSimplicialPresheafDiagram.markedRestrict_component ψ]
    simp only [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp]
    rw [straighteningLabelEqIso_inv_app hlabel P₀,
      straighteningLabelEqIso_component,
      show SimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningSourceChange p φ).inv.app P₀).hom b =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningSourceChange p φ).inv.app (Over.mk (𝟙 _))) b from rfl,
      coherentStraighteningSourceChange_inv_component,
      show SimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor φ).map isoOver.inv).hom b =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningFunctor φ).map
            (Over.homMk (𝟙 _) (Category.id_comp p) : Over.mk (𝟙 _ ≫ p) ⟶ Over.mk p)) b from rfl,
      coherentStraighteningFunctor_map_component]
    let c1 := coneTargetMap straighteningPointIdentity ψ (𝟙 (Δ[0] : SSet.{u}))
    let c2 := (isoFromLeg (congrArg (coherentRealization.map (𝟙 _) ≫ ·) hlabel.symm)).hom
    let c3 := (coherentRelativeConeSourceChange p φ (𝟙 (Δ[0] : SSet.{u}))).inv
    let c4 := coherentRelativeConeMap (𝟙 (Δ[0] : SSet.{u})) (Category.id_comp p) φ
    have h12_free : coneFree (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity ≫ (c1 ≫ c2) =
        coneFree (𝟙 (Δ[0] : SSet.{u})) ψ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c2) (coneTargetMap_free straighteningPointIdentity ψ (𝟙 _))).trans
          (isoFromLeg_inl _))
    have h12_base : coherentRelativeConeBase (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity ≫ (c1 ≫ c2) =
        ψ ≫ coherentRelativeConeBase (𝟙 (Δ[0] : SSet.{u})) ψ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c2) (coneTargetMap_base straighteningPointIdentity ψ (𝟙 _))).trans
          ((Category.assoc _ _ _).trans (congrArg (ψ ≫ ·) (isoFromLeg_inr _))))
    have h123_free : coneFree (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity ≫ ((c1 ≫ c2) ≫ c3) =
        coneFree (𝟙 (Δ[0] : SSet.{u}) ≫ p) φ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c3) h12_free).trans (coherentRelativeConeSourceChange_inv_inl p φ (𝟙 _)))
    have h123_base : coherentRelativeConeBase (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity ≫ ((c1 ≫ c2) ≫ c3) =
        ψ ≫ coherentRelativeConeBase (𝟙 (Δ[0] : SSet.{u}) ≫ p) φ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c3) h12_base).trans
          ((Category.assoc _ _ _).trans
            (congrArg (ψ ≫ ·) (coherentRelativeConeSourceChange_inv_base p φ (𝟙 _)))))
    have hcone : ((c1 ≫ c2) ≫ c3) ≫ c4 =
        generalConeMor (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w := by
      apply pushout.hom_ext
      · change coneFree (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
        rw [← Category.assoc, h123_free, coherentRelativeConeMap_coneLeg]
        exact (generalConeMor_inl (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w).symm
      · change coherentRelativeConeBase (𝟙 (Δ[0] : SSet.{u})) straighteningPointIdentity ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
        rw [← Category.assoc, h123_base, Category.assoc, coherentRelativeConeMap_base]
        exact (generalConeMor_base (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w).symm
    symm
    rw [← Category.assoc, ← Category.assoc]
    have h12 := homMap_comp (H := c1 ≫ c2) rfl
      (coneTargetMap_old _ _ _ straighteningPointObject) (coneTargetMap_vertex _ _ _)
      (congrArg (fun k ↦ k.obj b) (isoFromLeg_inr (congrArg (coherentRealization.map (𝟙 _) ≫ ·) hlabel.symm)))
      (congrArg (fun k ↦ k.obj (coherentConeVertex _)) (isoFromLeg_inl (congrArg (coherentRealization.map (𝟙 _) ≫ ·) hlabel.symm)))
      (congrArg (fun t ↦ t.obj straighteningPointObject) h12_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h12_free)
    change ((homMap c1 _ _ ≫ homMap c2 _ _) ≫ homMap c3 _ _) ≫ homMap c4 _ _ = _
    rw [h12]
    have h123 := homMap_comp (H := (c1 ≫ c2) ≫ c3) rfl
      (congrArg (fun t ↦ t.obj straighteningPointObject) h12_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h12_free)
      (congrArg (fun k ↦ k.obj b) (coherentRelativeConeSourceChange_inv_base p φ (𝟙 _)))
      (coherentRelativeConeSourceChange_inv_apex p φ (𝟙 _))
      (congrArg (fun t ↦ t.obj straighteningPointObject) h123_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h123_free)
    rw [h123]
    exact homMap_comp hcone
      (congrArg (fun t ↦ t.obj straighteningPointObject) h123_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h123_free)
      (congrArg (fun k ↦ k.obj b) (coherentRelativeConeMap_base (𝟙 _) (Category.id_comp p) φ))
      (coherentRelativeConeMap_apex φ (𝟙 _) (Category.id_comp p))
      (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w))
      (generalConeMor_apex _ _ _ _ _ _ w)
  -- Now compose `hmid` with `(extend ψ).map pointIdentityStraighteningFreeIso.hom ≫ (extendFreeIso ψ b₀).hom`.
  have hcomp_iso :
      SimplicialPresheafDiagram.component (coherentMarkedStraighteningPointIso φ p).hom.hom b =
      SimplicialPresheafDiagram.component mid.hom.hom b ≫
      SimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extend ψ).map pointIdentityStraighteningFreeIso.hom ≫
          (MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app _).hom b := by
    dsimp only [coherentMarkedStraighteningPointIso, mid, Iso.trans_hom]
    simp only [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
      Category.assoc]
    rfl
  rw [hcomp_iso, ← Category.assoc, hmid]
  -- By naturality of `extendUnitComponent ψ`:
  have hnat_u :
      MarkedSimplicialPresheafDiagram.extendUnitComponent ψ
        ((coherentMarkedStraighteningFunctor straighteningPointIdentity).obj P₀)
        straighteningPointObject ≫
      SimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extend ψ).map pointIdentityStraighteningFreeIso.hom ≫
          (MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app _).hom b =
      SimplicialPresheafDiagram.component pointIdentityStraighteningFreeIso.hom.hom straighteningPointObject ≫
      MarkedSimplicialPresheafDiagram.extendUnitComponent ψ
        ((freeMarkedDiagramFunctor straighteningPointObject).obj
          (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))) straighteningPointObject ≫
      SimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app _).hom b := by
    rw [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
      ← Category.assoc]
    have h := MarkedSimplicialPresheafDiagram.extendUnitComponent_naturality ψ
      pointIdentityStraighteningFreeIso.hom straighteningPointObject
    rw [h, Category.assoc]
  rw [hnat_u]
  -- Compute `extendUnitComponent ψ (freeMarkedDiagramFunctor b₀ Δ[0]♭) b₀ ≫ (extendFreeIso ψ b₀).hom at b`!
  -- By `extendFreeIso = ((freeMarkedDiagramAdjunction b₀).comp (extendAdjunction ψ)).leftAdjointUniq (freeMarkedDiagramAdjunction b)`,
  -- its transpose under `freeMarkedDiagramAdjunction b₀ ∘ extendAdjunction ψ` is `(freeMarkedDiagramAdjunction b).unit.app Δ[0]♭`!
  have hfree_unit :
      ((λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} straighteningPointObject ▷ (Δ[0] : SSet.{u}))) ≫
      MarkedSimplicialPresheafDiagram.extendUnitComponent ψ
        ((freeMarkedDiagramFunctor straighteningPointObject).obj
          (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))) straighteningPointObject ≫
      SimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app _).hom b =
      (λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} b ▷ (Δ[0] : SSet.{u})) := by
    have huniq :
        ((freeMarkedDiagramAdjunction straighteningPointObject).comp
          (MarkedSimplicialPresheafDiagram.extendAdjunction ψ)).homEquiv _ _
          ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app
            (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))) =
        (freeMarkedDiagramAdjunction b).unit.app
          (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) :=
      Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _
    have hcomp := congrArg MarkedSSet.Hom.hom huniq
    have h1 : (((freeMarkedDiagramAdjunction straighteningPointObject).comp
          (MarkedSimplicialPresheafDiagram.extendAdjunction ψ)).homEquiv _ _
          ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app
            (MarkedSSet.flat.obj (Δ[0] : SSet.{u})))).hom =
        ((λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} straighteningPointObject ▷ (Δ[0] : SSet.{u}))) ≫
        MarkedSimplicialPresheafDiagram.extendUnitComponent ψ
          ((freeMarkedDiagramFunctor straighteningPointObject).obj
            (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))) straighteningPointObject ≫
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app _).hom b := by
      let α_iso := (MarkedSimplicialPresheafDiagram.extendFreeIso ψ straighteningPointObject).hom.app
        (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))
      let g_eq := (MarkedSimplicialPresheafDiagram.extendAdjunction ψ).homEquiv _ _ α_iso
      have hh := MarkedSimplicialPresheafDiagram.homEquiv_component ψ _ _ α_iso.hom
        straighteningPointObject
      have hcomp_eq : (((freeMarkedDiagramAdjunction straighteningPointObject).comp
            (MarkedSimplicialPresheafDiagram.extendAdjunction ψ)).homEquiv _ _ α_iso) =
          (freeMarkedDiagramAdjunction straighteningPointObject).homEquiv _ _ g_eq := by
        rw [Adjunction.comp_homEquiv]
        rfl
      have hfree_eq := MarkedSimplicialPresheafDiagram.freeMarkedDiagramAdjunction_homEquiv_hom
        straighteningPointObject _ _ g_eq
      rw [hcomp_eq, hfree_eq]
      change (λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} straighteningPointObject ▷ (Δ[0] : SSet.{u})) ≫
        SimplicialPresheafDiagram.component
          ((SimplicialPresheafDiagram.extendAdjunction ψ).homEquiv _ _ α_iso.hom)
          straighteningPointObject = _
      rw [hh, Category.assoc]
    have h2 : ((freeMarkedDiagramAdjunction b).unit.app
          (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))).hom =
        (λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} b ▷ (Δ[0] : SSet.{u})) := by
      change ((λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} b ▷ (Δ[0] : SSet.{u})) ≫
        SimplicialPresheafDiagram.component (𝟙 ((freeMarkedDiagramFunctor b).obj
          (MarkedSSet.flat.obj (Δ[0] : SSet.{u}))).diagram) b) = _
      rw [SimplicialPresheafDiagram.component_id]
      change (λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} b ▷ (Δ[0] : SSet.{u})) ≫ 𝟙 _ = _
      rw [Category.comp_id]
    rw [← h1, hcomp, h2]
  -- Now note `(freeMarkedDiagramFunctor b₀ Δ[0]♭).value b₀` is terminal, so `pointIdentityStraighteningFreeIso.hom`
  -- factors through `(λ_ Δ[0]).inv ≫ (eId b₀ ▷ Δ[0])`!
  have hfac :
      SimplicialPresheafDiagram.component pointIdentityStraighteningFreeIso.hom.hom
        straighteningPointObject =
      stdSimplex.isTerminalObj₀.from _ ≫
        ((λ_ (Δ[0] : SSet.{u})).inv ≫ (eId SSet.{u} straighteningPointObject ▷ (Δ[0] : SSet.{u}))) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
      exact (pointHom_subsingleton _ _ _).elim _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfac, Category.assoc, hfree_unit]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, lift_fst, leftUnitor_inv_fst_assoc]
    rw [← Category.assoc]
    exact congrArg (· ≫ eId SSet.{u} b) (toUnit_unique _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem map_from_point_eq {C B : SmallSimplicialCategory.{u}}
    (F : C ⟶ coherentRealization.obj (Δ[0] : SSet.{u}))
    (G : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ B) (x y : C) :
    (F ≫ G).map x y ≫ eqToHom (by
      congr 1
      · exact congrArg G.obj (pointObject_unique (F.obj x))
      · exact congrArg G.obj (pointObject_unique (F.obj y))) =
    toUnit _ ≫ eId SSet.{u} (G.obj straighteningPointObject) := by
  have hx := pointObject_unique (F.obj x)
  have hy := pointObject_unique (F.obj y)
  have hF : F.map x y = toUnit _ ≫ eId SSet.{u} straighteningPointObject ≫
      eqToHom (by rw [hx, hy]) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    exact (pointHom_subsingleton _ _ _).elim _ _
  change (F.map x y ≫ G.map (F.obj x) (F.obj y)) ≫ _ = _
  rw [hF]
  have aux : ∀ (u v : coherentRealization.obj (Δ[0] : SSet.{u}))
      (hu : u = straighteningPointObject) (hv : v = straighteningPointObject),
      ((toUnit (x ⟶[SSet.{u}] y) ≫ eId SSet.{u} straighteningPointObject ≫
        eqToHom (by rw [hu, hv])) ≫ G.map u v) ≫
        eqToHom (by congr 1; exact congrArg G.obj hu; exact congrArg G.obj hv) =
      toUnit _ ≫ eId SSet.{u} (G.obj straighteningPointObject) := by
    rintro u v rfl rfl
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    exact congrArg (toUnit _ ≫ ·) (G.map_id straighteningPointObject)
  exact aux (F.obj x) (F.obj y) hx hy

private theorem coherentRealization_toPoint_comp_eq (p : (Δ[0] : SSet.{u}) ⟶ S) :
    let j_p : S' ⟶ S ⊗ S' := lift (stdSimplex.isTerminalObj₀.from S' ≫ p) (𝟙 S')
    let b : B := (coherentRealization.map p ≫ φ).obj straighteningPointObject
    coherentRealization.map j_p ≫ exteriorProductLabel φ φ' =
      φ' ≫ MarkedSimplicialPresheafDiagram.sliceRightFunctor b := by
  intro j_p b
  apply simplicialCategoryProduct_hom_ext
  · rw [Category.assoc, exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
      ← Category.assoc, ← coherentRealization.map_comp, lift_fst,
      coherentRealization.map_comp, Category.assoc]
    apply EnrichedFunctor.ext
    · intro x y
      have hlhs := map_from_point_eq (coherentRealization.map (stdSimplex.isTerminalObj₀.from S'))
        (coherentRealization.map p ≫ φ) x y
      have hrhs : ((φ' ≫ MarkedSimplicialPresheafDiagram.sliceRightFunctor b) ≫
          SimplicialCategoryProduct.π₁ B B').map x y = toUnit _ ≫ eId SSet.{u} b := by
        change (φ'.map x y ≫ lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _)) ≫ fst _ _ = _
        rw [Category.assoc, lift_fst, ← Category.assoc, toUnit_unique (φ'.map x y ≫ toUnit _) (toUnit _)]
      exact hlhs.trans hrhs.symm
    · intro x
      change (coherentRealization.map p ≫ φ).obj
        ((coherentRealization.map (stdSimplex.isTerminalObj₀.from S')).obj x) = b
      exact congrArg (coherentRealization.map p ≫ φ).obj (pointObject_unique _)
  · rw [Category.assoc, exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
      ← Category.assoc, ← coherentRealization.map_comp, lift_snd,
      coherentRealization.map_id, Category.id_comp, Category.assoc,
      MarkedSimplicialPresheafDiagram.sliceRightFunctor_π₂, Category.comp_id]

private theorem coherentRealization_toPoint_comp_eq_right (p' : (Δ[0] : SSet.{u}) ⟶ S') :
    let j_p' : S ⟶ S ⊗ S' := lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ p')
    let b' : B' := (coherentRealization.map p' ≫ φ').obj straighteningPointObject
    coherentRealization.map j_p' ≫ exteriorProductLabel φ φ' =
      φ ≫ MarkedSimplicialPresheafDiagram.sliceLeftFunctor b' := by
  intro j_p' b'
  apply simplicialCategoryProduct_hom_ext
  · rw [Category.assoc, exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
      ← Category.assoc, ← coherentRealization.map_comp, lift_fst,
      coherentRealization.map_id, Category.id_comp, Category.assoc,
      MarkedSimplicialPresheafDiagram.sliceLeftFunctor_π₁, Category.comp_id]
  · rw [Category.assoc, exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
      ← Category.assoc, ← coherentRealization.map_comp, lift_snd,
      coherentRealization.map_comp, Category.assoc]
    apply EnrichedFunctor.ext
    · intro x y
      have hlhs := map_from_point_eq (coherentRealization.map (stdSimplex.isTerminalObj₀.from S))
        (coherentRealization.map p' ≫ φ') x y
      have hrhs : ((φ ≫ MarkedSimplicialPresheafDiagram.sliceLeftFunctor b') ≫
          SimplicialCategoryProduct.π₂ B B').map x y = toUnit _ ≫ eId SSet.{u} b' := by
        change (φ.map x y ≫ lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b')) ≫ snd _ _ = _
        rw [Category.assoc, lift_snd, ← Category.assoc, toUnit_unique (φ.map x y ≫ toUnit _) (toUnit _)]
      exact hlhs.trans hrhs.symm
    · intro x
      change (coherentRealization.map p' ≫ φ').obj
        ((coherentRealization.map (stdSimplex.isTerminalObj₀.from S)).obj x) = b'
      exact congrArg (coherentRealization.map p' ≫ φ').obj (pointObject_unique _)

/-- **Point case (left) of HTT Proposition 3.2.1.13.** When `M = Δ[0]♭ → S♯`, the
comparison morphism `s_{M, M'}` is an isomorphism of marked diagrams on `B × B'`. -/
theorem isIso_coherentMarkedStraighteningProductComparison_point_left
    (p : (Δ[0] : SSet.{u}) ⟶ S) (M' : MarkedSSetOver S') :
    IsIso (coherentMarkedStraighteningProductComparison φ φ'
      (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p) M') := by
  let M₀ : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p
  let P := (MarkedSSet.exteriorProduct M').obj M₀
  let ψ : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ B := coherentRealization.map p ≫ φ
  let b : B := ψ.obj straighteningPointObject
  let j_p : S' ⟶ S ⊗ S' := lift (stdSimplex.isTerminalObj₀.from S' ≫ p) (𝟙 S')
  let j_b : B' ⟶ SimplicialCategoryProduct.obj B B' :=
    MarkedSimplicialPresheafDiagram.sliceRightFunctor b
  let isoM' : (Over.map (MarkedSSet.sharp.map j_p)).obj M' ≅ P :=
    Over.isoMk
      { hom := lift (MarkedSimplicialPresheafDiagram.isTerminalFlatPoint.from M'.left) (𝟙 M'.left)
        inv := snd _ _
        hom_inv_id := lift_snd _ _
        inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
          (MarkedSimplicialPresheafDiagram.isTerminalFlatPoint.hom_ext _ _) (by simp) }
      (by
        apply MarkedSSet.hom_ext
        apply CartesianMonoidalCategory.hom_ext
        · rw [MarkedSSet.comp_hom, MarkedSSet.lift_hom, Category.assoc]
          change lift (stdSimplex.isTerminalObj₀.from M'.left.obj) (𝟙 _) ≫
              (p ⊗ₘ M'.hom.hom) ≫ fst S S' =
            M'.hom.hom ≫ lift (stdSimplex.isTerminalObj₀.from S' ≫ p) (𝟙 S') ≫ fst S S'
          rw [tensorHom_fst, ← Category.assoc, lift_fst, lift_fst, ← Category.assoc]
          exact congrArg (· ≫ p) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · rw [MarkedSSet.comp_hom, MarkedSSet.lift_hom, Category.assoc]
          change lift (stdSimplex.isTerminalObj₀.from M'.left.obj) (𝟙 _) ≫
              (p ⊗ₘ M'.hom.hom) ≫ snd S S' =
            M'.hom.hom ≫ lift (stdSimplex.isTerminalObj₀.from S' ≫ p) (𝟙 S') ≫ snd S S'
          rw [tensorHom_snd, ← Category.assoc, lift_snd, Category.id_comp,
            lift_snd, Category.comp_id])
  have hlabel : coherentRealization.map j_p ≫ exteriorProductLabel φ φ' = φ' ≫ j_b :=
    coherentRealization_toPoint_comp_eq φ φ' p
  let eSrc : (MarkedSimplicialPresheafDiagram.extend j_b).obj
      ((coherentMarkedStraighteningFunctor φ').obj M') ≅
      (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj P :=
    (coherentMarkedStraighteningTargetChange φ' j_b).symm.app M' ≪≫
    (straighteningLabelEqIso hlabel.symm).app M' ≪≫
    (coherentMarkedStraighteningSourceChange j_p (exteriorProductLabel φ φ')).symm.app M' ≪≫
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).mapIso isoM'
  let ePt : ((freeMarkedDiagramFunctor b).obj MarkedSimplicialPresheafDiagram.flatPoint) ≅
      (coherentMarkedStraighteningFunctor φ).obj M₀ :=
    (coherentMarkedStraighteningPointIso φ p).symm
  let eYon : (MarkedSimplicialPresheafDiagram.extend j_b).obj
      ((coherentMarkedStraighteningFunctor φ').obj M') ≅
      MarkedSimplicialPresheafDiagram.exteriorProduct
        ((coherentMarkedStraighteningFunctor φ).obj M₀)
        ((coherentMarkedStraighteningFunctor φ').obj M') :=
    (MarkedSimplicialPresheafDiagram.extendSliceRightIso b).app _ ≪≫
      (MarkedSimplicialPresheafDiagram.exteriorProductLeft _).mapIso ePt
  suffices h : eSrc.hom ≫ coherentMarkedStraighteningProductComparison φ φ' M₀ M' = eYon.hom by
    have : IsIso (eSrc.hom ≫ coherentMarkedStraighteningProductComparison φ φ' M₀ M') :=
      h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left eSrc.hom _
  let adj_jb := MarkedSimplicialPresheafDiagram.extendAdjunction j_b
  -- Helper: compute `adj_jb.homEquiv eSrc.hom` on any component `y'`.
  have heSrc_unit (y' : B') :
      let w : coherentRealization.map M'.hom.hom ≫ φ' ≫ j_b =
          coherentRealization.map isoM'.hom.left.hom ≫
            coherentRealization.map P.hom.hom ≫ exteriorProductLabel φ φ' := by
        rw [← hlabel, ← Category.assoc, ← coherentRealization.map_comp,
          ← Category.assoc, ← coherentRealization.map_comp]
        exact congrArg (coherentRealization.map · ≫ exteriorProductLabel φ φ')
          (congrArg MarkedSSet.Hom.hom (Over.w isoM'.hom)).symm
      SimplicialPresheafDiagram.component (adj_jb.homEquiv _ _ eSrc.hom).hom y' =
        homMap (generalConeMor M'.hom.hom P.hom.hom φ' (exteriorProductLabel φ φ')
          isoM'.hom.left.hom j_b w)
          (congrArg (fun t ↦ t.obj y') (generalConeMor_base _ _ _ _ _ _ w))
          (generalConeMor_apex _ _ _ _ _ _ w) := by
    intro w
    have hsplit : eSrc.hom =
        (coherentMarkedStraighteningTargetChange φ' j_b).inv.app M' ≫
        ((straighteningLabelEqIso hlabel.symm).hom.app M' ≫
         (coherentMarkedStraighteningSourceChange j_p (exteriorProductLabel φ φ')).inv.app M' ≫
         (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map isoM'.hom) := by
      simp [eSrc]
    rw [hsplit, adj_jb.homEquiv_naturality_right]
    change SimplicialPresheafDiagram.component (_ ≫ _) y' = _
    rw [SimplicialPresheafDiagram.component_comp,
      coherentMarkedStraighteningTargetChange_inv_homEquiv_component]
    change _ ≫ SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.restrict j_b).map _) y' = _
    rw [SimplicialPresheafDiagram.restrict_component]
    simp only [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp]
    dsimp only [j_b, MarkedSimplicialPresheafDiagram.sliceRightFunctor]
    rw [straighteningLabelEqIso_component,
      show SimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningSourceChange j_p (exteriorProductLabel φ φ')).inv.app M').hom (b, y') =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningSourceChange j_p (exteriorProductLabel φ φ')).inv.app (Over.mk M'.hom.hom))
          (b, y') from rfl,
      coherentStraighteningSourceChange_inv_component,
      show SimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map isoM'.hom).hom (b, y') =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningFunctor (exteriorProductLabel φ φ')).map
            (Over.homMk isoM'.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM'.hom)) :
              Over.mk (M'.hom.hom ≫ j_p) ⟶ Over.mk P.hom.hom)) (b, y') from rfl,
      coherentStraighteningFunctor_map_component]
    let c1 := coneTargetMap φ' j_b M'.hom.hom
    let c2 := (isoFromLeg (congrArg (coherentRealization.map M'.hom.hom ≫ ·) hlabel.symm)).hom
    let c3 := (coherentRelativeConeSourceChange j_p (exteriorProductLabel φ φ') M'.hom.hom).inv
    let c4 := coherentRelativeConeMap isoM'.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM'.hom))
      (exteriorProductLabel φ φ')
    have h12_free : coneFree M'.hom.hom φ' ≫ (c1 ≫ c2) =
        coneFree M'.hom.hom (coherentRealization.map j_p ≫ exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c2) (coneTargetMap_free φ' j_b M'.hom.hom)).trans (isoFromLeg_inl _))
    have h12_base : coherentRelativeConeBase M'.hom.hom φ' ≫ (c1 ≫ c2) =
        j_b ≫ coherentRelativeConeBase M'.hom.hom (coherentRealization.map j_p ≫ exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c2) (coneTargetMap_base φ' j_b M'.hom.hom)).trans
          ((Category.assoc _ _ _).trans (congrArg (j_b ≫ ·) (isoFromLeg_inr _))))
    have h123_free : coneFree M'.hom.hom φ' ≫ ((c1 ≫ c2) ≫ c3) =
        coneFree (M'.hom.hom ≫ j_p) (exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c3) h12_free).trans
          (coherentRelativeConeSourceChange_inv_inl j_p (exteriorProductLabel φ φ') M'.hom.hom))
    have h123_base : coherentRelativeConeBase M'.hom.hom φ' ≫ ((c1 ≫ c2) ≫ c3) =
        j_b ≫ coherentRelativeConeBase (M'.hom.hom ≫ j_p) (exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c3) h12_base).trans
          ((Category.assoc _ _ _).trans (congrArg (j_b ≫ ·)
            (coherentRelativeConeSourceChange_inv_base j_p (exteriorProductLabel φ φ') M'.hom.hom))))
    have hcone : ((c1 ≫ c2) ≫ c3) ≫ c4 =
        generalConeMor M'.hom.hom P.hom.hom φ' (exteriorProductLabel φ φ')
          isoM'.hom.left.hom j_b w := by
      apply pushout.hom_ext
      · change coneFree M'.hom.hom φ' ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
        rw [← Category.assoc, h123_free, coherentRelativeConeMap_coneLeg]
        exact (generalConeMor_inl M'.hom.hom P.hom.hom φ' (exteriorProductLabel φ φ')
          isoM'.hom.left.hom j_b w).symm
      · change coherentRelativeConeBase M'.hom.hom φ' ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
        rw [← Category.assoc, h123_base, Category.assoc, coherentRelativeConeMap_base]
        exact (generalConeMor_base M'.hom.hom P.hom.hom φ' (exteriorProductLabel φ φ')
          isoM'.hom.left.hom j_b w).symm
    rw [← Category.assoc, ← Category.assoc]
    have h12 := homMap_comp (H := c1 ≫ c2) rfl
      (coneTargetMap_old _ _ _ y') (coneTargetMap_vertex _ _ _)
      (congrArg (fun k ↦ k.obj (j_b.obj y')) (isoFromLeg_inr (congrArg (coherentRealization.map M'.hom.hom ≫ ·) hlabel.symm)))
      (congrArg (fun k ↦ k.obj (coherentConeVertex _)) (isoFromLeg_inl (congrArg (coherentRealization.map M'.hom.hom ≫ ·) hlabel.symm)))
      (congrArg (fun t ↦ t.obj y') h12_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h12_free)
    change ((homMap c1 _ _ ≫ homMap c2 _ _) ≫ homMap c3 _ _) ≫ homMap c4 _ _ = _
    rw [h12]
    have h123 := homMap_comp (H := (c1 ≫ c2) ≫ c3) rfl
      (congrArg (fun t ↦ t.obj y') h12_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h12_free)
      (congrArg (fun k ↦ k.obj (j_b.obj y')) (coherentRelativeConeSourceChange_inv_base j_p (exteriorProductLabel φ φ') M'.hom.hom))
      (coherentRelativeConeSourceChange_inv_apex j_p (exteriorProductLabel φ φ') M'.hom.hom)
      (congrArg (fun t ↦ t.obj y') h123_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h123_free)
    rw [h123]
    exact homMap_comp hcone
      (congrArg (fun t ↦ t.obj y') h123_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h123_free)
      (congrArg (fun k ↦ k.obj (j_b.obj y')) (coherentRelativeConeMap_base isoM'.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM'.hom)) (exteriorProductLabel φ φ')))
      (coherentRelativeConeMap_apex (exteriorProductLabel φ φ') isoM'.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM'.hom)))
      (congrArg (fun t ↦ t.obj y') (generalConeMor_base _ _ _ _ _ _ w))
      (generalConeMor_apex _ _ _ _ _ _ w)
  apply (adj_jb.homEquiv _ _).injective
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro y'
  -- Compute `adj_jb.homEquiv eYon.hom` via `sliceRightAdjunction b`!
  have hYon_unit :
      adj_jb.homEquiv _ _ (eYon.hom ≫ MarkedSimplicialPresheafDiagram.exteriorProductMap ePt.inv (𝟙 _)) =
      (MarkedSimplicialPresheafDiagram.sliceRightAdjunction b).unit.app
        ((coherentMarkedStraighteningFunctor φ').obj M') := by
    have h1 : eYon.hom ≫ MarkedSimplicialPresheafDiagram.exteriorProductMap ePt.inv (𝟙 _) =
        (MarkedSimplicialPresheafDiagram.extendSliceRightIso b).hom.app _ := by
      dsimp only [eYon, Iso.trans_hom, Functor.mapIso_hom]
      rw [Category.assoc]
      change (MarkedSimplicialPresheafDiagram.extendSliceRightIso b).hom.app _ ≫
        (MarkedSimplicialPresheafDiagram.exteriorProductLeft _).map ePt.hom ≫
        (MarkedSimplicialPresheafDiagram.exteriorProductLeft _).map ePt.inv = _
      rw [← CategoryTheory.Functor.map_comp, ePt.hom_inv_id, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [h1]
    change adj_jb.homEquiv _ _
      ((adj_jb.leftAdjointUniq (MarkedSimplicialPresheafDiagram.sliceRightAdjunction b)).hom.app _) = _
    exact Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _
  apply CartesianMonoidalCategory.hom_ext
  · -- First coordinate: postcompose with the isomorphism `ePt.inv` at `b`.
    have : Mono (SimplicialPresheafDiagram.component ePt.inv.hom b) :=
      MarkedSimplicialPresheafDiagram.mono_component_of_isIso ePt.inv b
    apply (cancel_mono (SimplicialPresheafDiagram.component ePt.inv.hom b)).1
    have hRHS :
        SimplicialPresheafDiagram.component (adj_jb.homEquiv _ _ eYon.hom).hom y' ≫
          fst _ _ ≫ SimplicialPresheafDiagram.component ePt.inv.hom b =
        lift (toUnit _ ≫ eId SSet.{u} b) (stdSimplex.isTerminalObj₀.from _) := by
      have h2 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom y' ≫ fst _ _)
        ((adj_jb.homEquiv_naturality_right eYon.hom _).symm.trans hYon_unit)
      have h6 : SimplicialPresheafDiagram.component
          (adj_jb.homEquiv _ _ eYon.hom ≫
            (MarkedSimplicialPresheafDiagram.restrict j_b).map
              (MarkedSimplicialPresheafDiagram.exteriorProductMap ePt.inv (𝟙 _))).hom y' ≫ fst _ _ =
          SimplicialPresheafDiagram.component (adj_jb.homEquiv _ _ eYon.hom).hom y' ≫
            fst _ _ ≫ SimplicialPresheafDiagram.component ePt.inv.hom b := by
        rw [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
          Category.assoc]
        refine congrArg (_ ≫ ·) ?_
        rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom]
        exact tensorHom_fst _ _
      rw [← h6, h2]
      have hu : (MarkedSimplicialPresheafDiagram.sliceRightAdjunction b).unit.app
          ((coherentMarkedStraighteningFunctor φ').obj M') =
          (MarkedSimplicialPresheafDiagram.sliceRightToFunData b _ _ (𝟙 _)).val := rfl
      rw [hu, (MarkedSimplicialPresheafDiagram.sliceRightToFunData b _ _ (𝟙 _)).property y',
        MarkedSimplicialPresheafDiagram.id_hom, SimplicialPresheafDiagram.component_id]
      change (lift _ _ ≫ 𝟙 _) ≫ fst _ _ = _
      rw [Category.comp_id, lift_fst]
      rfl
    rw [Category.assoc, Category.assoc, hRHS]
    -- Compute the LHS first coordinate via `generalConeMor`!
    rw [adj_jb.homEquiv_naturality_right, MarkedSimplicialPresheafDiagram.comp_hom,
      SimplicialPresheafDiagram.component_comp, Category.assoc]
    have hcomp_s :
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict j_b).map
            (coherentMarkedStraighteningProductComparison φ φ' M₀ M')).hom y' ≫ fst _ _ =
        SimplicialPresheafDiagram.component
          (straighteningProdFirstCoord φ φ' M₀ M').hom (b, y') := by
      rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b]
      exact MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst_hom _ _ (b, y')
    rw [← Category.assoc _ (fst _ _), hcomp_s, heSrc_unit y',
      straighteningProdFirstCoord_component_eq_homMap]
    -- Factor the composite `generalConeMor` through `coherentRelativeCone (𝟙 Δ[0]) id`!
    let toB₀ : B' ⟶ coherentRealization.obj (Δ[0] : SSet.{u}) :=
      { obj := fun _ ↦ straighteningPointObject
        map := fun _ _ ↦ toUnit _ ≫ eId SSet.{u} straighteningPointObject
        map_id := fun _ ↦ by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
          exact (pointHom_subsingleton _ _ _).elim _ _
        map_comp := fun _ _ _ ↦ by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
          exact (pointHom_subsingleton _ _ _).elim _ _ }
    have w1 : coherentRealization.map M'.hom.hom ≫ φ' ≫ toB₀ =
        coherentRealization.map (stdSimplex.isTerminalObj₀.from M'.left.obj) ≫
          coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ straighteningPointIdentity := by
      apply EnrichedFunctor.ext
      · intro u v
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        exact (pointHom_subsingleton _ _ _).elim _ _
      · intro u
        exact (pointObject_unique _).trans (pointObject_unique _).symm
    have w2 : coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ straighteningPointIdentity ≫ ψ =
        coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ coherentRealization.map p ≫ φ := by
      rw [Category.id_comp]
    have hjb_π₁ : j_b ≫ SimplicialCategoryProduct.π₁ B B' = toB₀ ≫ ψ := by
      apply EnrichedFunctor.ext
      · intro u v
        change lift (toUnit _ ≫ eId SSet.{u} b) (𝟙 _) ≫ fst _ _ =
          (toUnit _ ≫ eId SSet.{u} straighteningPointObject) ≫ ψ.map _ _
        rw [lift_fst, Category.assoc, ψ.map_id]
      · intro u
        rfl
    have w_src : coherentRealization.map M'.hom.hom ≫ φ' ≫ j_b =
        coherentRealization.map isoM'.hom.left.hom ≫
          coherentRealization.map P.hom.hom ≫ exteriorProductLabel φ φ' := by
      rw [← hlabel, ← Category.assoc, ← coherentRealization.map_comp, ← Category.assoc,
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ exteriorProductLabel φ φ')
        (congrArg MarkedSSet.Hom.hom (Over.w isoM'.hom)).symm
    have w_fst : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
        coherentRealization.map (fst M₀.left.obj M'.left.obj) ≫
          coherentRealization.map M₀.hom.hom ≫ φ := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (fst M₀.left.obj M'.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ φ) (tensorHom_fst _ _)
    have hcone_eq :
        generalConeMor M'.hom.hom P.hom.hom φ' (exteriorProductLabel φ φ') isoM'.hom.left.hom j_b w_src ≫
        generalConeMor P.hom.hom M₀.hom.hom (exteriorProductLabel φ φ') φ
          (fst M₀.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w_fst =
        generalConeMor M'.hom.hom (𝟙 (Δ[0] : SSet.{u})) φ' straighteningPointIdentity
          (stdSimplex.isTerminalObj₀.from M'.left.obj) toB₀ w1 ≫
        generalConeMor (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w2 := by
      apply pushout.hom_ext
      · rw [← Category.assoc, generalConeMor_inl, Category.assoc, generalConeMor_inl,
          ← Category.assoc, ← coherentRealization.map_comp,
          ← Category.assoc, generalConeMor_inl, Category.assoc, generalConeMor_inl,
          ← Category.assoc, ← coherentRealization.map_comp,
          ← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp]
        exact congrArg (fun k ↦ coherentRealization.map (simplicialJoinBifunctor.map k) ≫ _)
          (Prod.ext (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl)
      · change coherentRelativeConeBase _ _ ≫ _ = coherentRelativeConeBase _ _ ≫ _
        rw [← Category.assoc (coherentRelativeConeBase _ _), generalConeMor_base,
          Category.assoc, generalConeMor_base, ← Category.assoc, hjb_π₁,
          ← Category.assoc (coherentRelativeConeBase _ _), generalConeMor_base]
        refine Eq.trans (Category.assoc toB₀ ψ _) ?_
        refine Eq.trans ?_ (Category.assoc toB₀ _ _).symm
        exact congrArg (toB₀ ≫ ·) (generalConeMor_base (𝟙 (Δ[0] : SSet.{u})) p
          straighteningPointIdentity φ (𝟙 _) ψ w2).symm
    have hhom_eq :
        homMap (generalConeMor M'.hom.hom P.hom.hom φ' (exteriorProductLabel φ φ')
            isoM'.hom.left.hom j_b w_src)
            (congrArg (fun t ↦ t.obj y') (generalConeMor_base _ _ _ _ _ _ w_src))
            (generalConeMor_apex _ _ _ _ _ _ w_src) ≫
          homMap (generalConeMor P.hom.hom M₀.hom.hom (exteriorProductLabel φ φ') φ
            (fst M₀.left.obj M'.left.obj) (SimplicialCategoryProduct.π₁ B B') w_fst)
            (congrArg (fun t ↦ t.obj (b, y')) (generalConeMor_base _ _ _ _ _ _ w_fst))
            (generalConeMor_apex _ _ _ _ _ _ w_fst) =
        homMap (generalConeMor M'.hom.hom (𝟙 (Δ[0] : SSet.{u})) φ' straighteningPointIdentity
            (stdSimplex.isTerminalObj₀.from M'.left.obj) toB₀ w1)
            (congrArg (fun t ↦ t.obj y') (generalConeMor_base _ _ _ _ _ _ w1))
            (generalConeMor_apex _ _ _ _ _ _ w1) ≫
          homMap (generalConeMor (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w2)
            (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w2))
            (generalConeMor_apex _ _ _ _ _ _ w2) := by
      have hbase_comp : coherentRelativeConeBase _ _ ≫
          (generalConeMor M'.hom.hom (𝟙 (Δ[0] : SSet.{u})) φ' straighteningPointIdentity
            (stdSimplex.isTerminalObj₀.from M'.left.obj) toB₀ w1 ≫
          generalConeMor (𝟙 (Δ[0] : SSet.{u})) p straighteningPointIdentity φ (𝟙 _) ψ w2) =
          (toB₀ ≫ ψ) ≫ coherentRelativeConeBase p φ := by
        rw [← Category.assoc, generalConeMor_base, Category.assoc, generalConeMor_base,
          ← Category.assoc]
      have hl := homMap_comp hcone_eq
        (congrArg (fun t ↦ t.obj y') (generalConeMor_base _ _ _ _ _ _ w_src))
        (generalConeMor_apex _ _ _ _ _ _ w_src)
        (congrArg (fun t ↦ t.obj (b, y')) (generalConeMor_base _ _ _ _ _ _ w_fst))
        (generalConeMor_apex _ _ _ _ _ _ w_fst)
        (congrArg (fun t ↦ t.obj y') hbase_comp)
        (by
          change ((generalConeMor _ _ _ _ _ _ w2).obj ((generalConeMor _ _ _ _ _ _ w1).obj _)) = _
          rw [generalConeMor_apex, generalConeMor_apex]; rfl)
      have hr := homMap_comp rfl
        (congrArg (fun t ↦ t.obj y') (generalConeMor_base _ _ _ _ _ _ w1))
        (generalConeMor_apex _ _ _ _ _ _ w1)
        (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w2))
        (generalConeMor_apex _ _ _ _ _ _ w2)
        (congrArg (fun t ↦ t.obj y') hbase_comp)
        (by
          change ((generalConeMor _ _ _ _ _ _ w2).obj ((generalConeMor _ _ _ _ _ _ w1).obj _)) = _
          rw [generalConeMor_apex, generalConeMor_apex])
      exact hl.trans hr.symm
    rw [← Category.assoc]
    refine (congrArg (· ≫ SimplicialPresheafDiagram.component ePt.inv.hom b) hhom_eq).trans ?_
    rw [Category.assoc]
    dsimp only [ePt, Iso.symm_inv]
    rw [coherentMarkedStraighteningPointIso_unit_component φ p]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [← Category.assoc]
      exact congrArg (· ≫ eId SSet.{u} b) (toUnit_unique _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · -- Second coordinate: both sides are `𝟙 ((St⁺_{φ'}(M')).diagram.presheaf.value y')`!
    have hRHS :
        SimplicialPresheafDiagram.component (adj_jb.homEquiv _ _ eYon.hom).hom y' ≫
          snd _ _ = 𝟙 _ := by
      have h2 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom y' ≫ snd _ _)
        ((adj_jb.homEquiv_naturality_right eYon.hom _).symm.trans hYon_unit)
      have h6 : SimplicialPresheafDiagram.component
          (adj_jb.homEquiv _ _ eYon.hom ≫
            (MarkedSimplicialPresheafDiagram.restrict j_b).map
              (MarkedSimplicialPresheafDiagram.exteriorProductMap ePt.inv (𝟙 _))).hom y' ≫ snd _ _ =
          SimplicialPresheafDiagram.component (adj_jb.homEquiv _ _ eYon.hom).hom y' ≫ snd _ _ := by
        rw [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
          Category.assoc]
        refine congrArg (_ ≫ ·) ?_
        rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
          MarkedSimplicialPresheafDiagram.id_hom, SimplicialPresheafDiagram.component_id]
        exact (tensorHom_snd _ _).trans (Category.comp_id _)
      rw [← h6, h2]
      have hu : (MarkedSimplicialPresheafDiagram.sliceRightAdjunction b).unit.app
          ((coherentMarkedStraighteningFunctor φ').obj M') =
          (MarkedSimplicialPresheafDiagram.sliceRightToFunData b _ _ (𝟙 _)).val := rfl
      rw [hu, (MarkedSimplicialPresheafDiagram.sliceRightToFunData b _ _ (𝟙 _)).property y',
        MarkedSimplicialPresheafDiagram.id_hom, SimplicialPresheafDiagram.component_id]
      change (lift _ _ ≫ 𝟙 _) ≫ snd _ _ = _
      rw [Category.comp_id, lift_snd]
      rfl
    rw [hRHS, adj_jb.homEquiv_naturality_right, MarkedSimplicialPresheafDiagram.comp_hom,
      SimplicialPresheafDiagram.component_comp, Category.assoc]
    have hcomp_s :
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict j_b).map
            (coherentMarkedStraighteningProductComparison φ φ' M₀ M')).hom y' ≫ snd _ _ =
        SimplicialPresheafDiagram.component
          (straighteningProdSecondCoord φ φ' M₀ M').hom (b, y') := by
      rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b]
      exact MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd_hom _ _ (b, y')
    rw [hcomp_s, heSrc_unit y', straighteningProdSecondCoord_component_eq_homMap]
    have w_src : coherentRealization.map M'.hom.hom ≫ φ' ≫ j_b =
        coherentRealization.map isoM'.hom.left.hom ≫
          coherentRealization.map P.hom.hom ≫ exteriorProductLabel φ φ' := by
      rw [← hlabel, ← Category.assoc, ← coherentRealization.map_comp, ← Category.assoc,
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ exteriorProductLabel φ φ')
        (congrArg MarkedSSet.Hom.hom (Over.w isoM'.hom)).symm
    have w_snd : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
        coherentRealization.map (snd M₀.left.obj M'.left.obj) ≫
          coherentRealization.map M'.hom.hom ≫ φ' := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (snd M₀.left.obj M'.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ φ') (tensorHom_snd _ _)
    have hcone_id :
        generalConeMor M'.hom.hom P.hom.hom φ' (exteriorProductLabel φ φ') isoM'.hom.left.hom j_b w_src ≫
        generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel φ φ') φ'
          (snd M₀.left.obj M'.left.obj) (SimplicialCategoryProduct.π₂ B B') w_snd =
        𝟙 (coherentRelativeCone M'.hom.hom φ') := by
      apply pushout.hom_ext
      · rw [← Category.assoc, generalConeMor_inl, Category.assoc, generalConeMor_inl,
          ← Category.assoc, ← coherentRealization.map_comp, ← simplicialJoinBifunctor.map_comp]
        have hpr : (isoM'.hom.left.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (snd M₀.left.obj M'.left.obj ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := by
          apply Prod.ext
          · exact lift_snd _ _
          · exact Category.id_comp _
        change coherentRealization.map (simplicialJoinBifunctor.map
          ((isoM'.hom.left.hom ×ₘ 𝟙 _) ≫ (snd M₀.left.obj M'.left.obj ×ₘ 𝟙 _))) ≫ _ = _
        rw [hpr, simplicialJoinBifunctor.map_id, coherentRealization.map_id, Category.id_comp]
        exact (Category.comp_id _).symm
      · change coherentRelativeConeBase _ _ ≫ _ = coherentRelativeConeBase _ _ ≫ _
        rw [← Category.assoc, generalConeMor_base, Category.assoc, generalConeMor_base,
          ← Category.assoc, MarkedSimplicialPresheafDiagram.sliceRightFunctor_π₂,
          Category.id_comp, Category.comp_id]
    have hhom := homMap_comp hcone_id
      (congrArg (fun t ↦ t.obj y') (generalConeMor_base _ _ _ _ _ _ w_src))
      (generalConeMor_apex _ _ _ _ _ _ w_src)
      (congrArg (fun t ↦ t.obj (b, y')) (generalConeMor_base _ _ _ _ _ _ w_snd))
      (generalConeMor_apex _ _ _ _ _ _ w_snd)
      rfl rfl
    exact hhom.trans (by simp [homMap]; rfl)

/-- **Point case (right) of HTT Proposition 3.2.1.13.** When `M' = Δ[0]♭ → (S')♯`, the
comparison morphism `s_{M, M'}` is an isomorphism of marked diagrams on `B × B'`. -/
theorem isIso_coherentMarkedStraighteningProductComparison_point_right
    (M : MarkedSSetOver S) (p' : (Δ[0] : SSet.{u}) ⟶ S') :
    IsIso (coherentMarkedStraighteningProductComparison φ φ' M
      (MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p')) := by
  let M'₀ : MarkedSSetOver S' := MarkedSSetOver.mk (MarkedSSet.flat.obj (Δ[0] : SSet.{u})) p'
  let P := (MarkedSSet.exteriorProduct M'₀).obj M
  let ψ' : coherentRealization.obj (Δ[0] : SSet.{u}) ⟶ B' := coherentRealization.map p' ≫ φ'
  let b' : B' := ψ'.obj straighteningPointObject
  let j_p' : S ⟶ S ⊗ S' := lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ p')
  let j_b' : B ⟶ SimplicialCategoryProduct.obj B B' :=
    MarkedSimplicialPresheafDiagram.sliceLeftFunctor b'
  let isoM : (Over.map (MarkedSSet.sharp.map j_p')).obj M ≅ P :=
    Over.isoMk
      { hom := lift (𝟙 M.left) (MarkedSimplicialPresheafDiagram.isTerminalFlatPoint.from M.left)
        inv := fst _ _
        hom_inv_id := lift_fst _ _
        inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (MarkedSimplicialPresheafDiagram.isTerminalFlatPoint.hom_ext _ _) }
      (by
        apply MarkedSSet.hom_ext
        apply CartesianMonoidalCategory.hom_ext
        · rw [MarkedSSet.comp_hom, MarkedSSet.lift_hom, Category.assoc]
          change lift (𝟙 _) (stdSimplex.isTerminalObj₀.from M.left.obj) ≫
              (M.hom.hom ⊗ₘ p') ≫ fst S S' =
            M.hom.hom ≫ lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ p') ≫ fst S S'
          rw [tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp,
            lift_fst, Category.comp_id]
        · rw [MarkedSSet.comp_hom, MarkedSSet.lift_hom, Category.assoc]
          change lift (𝟙 _) (stdSimplex.isTerminalObj₀.from M.left.obj) ≫
              (M.hom.hom ⊗ₘ p') ≫ snd S S' =
            M.hom.hom ≫ lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S ≫ p') ≫ snd S S'
          rw [tensorHom_snd, ← Category.assoc, lift_snd, lift_snd, ← Category.assoc]
          exact congrArg (· ≫ p') (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hlabel : coherentRealization.map j_p' ≫ exteriorProductLabel φ φ' = φ ≫ j_b' :=
    coherentRealization_toPoint_comp_eq_right φ φ' p'
  let eSrc : (MarkedSimplicialPresheafDiagram.extend j_b').obj
      ((coherentMarkedStraighteningFunctor φ).obj M) ≅
      (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj P :=
    (coherentMarkedStraighteningTargetChange φ j_b').symm.app M ≪≫
    (straighteningLabelEqIso hlabel.symm).app M ≪≫
    (coherentMarkedStraighteningSourceChange j_p' (exteriorProductLabel φ φ')).symm.app M ≪≫
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).mapIso isoM
  let ePt' : ((freeMarkedDiagramFunctor b').obj MarkedSimplicialPresheafDiagram.flatPoint) ≅
      (coherentMarkedStraighteningFunctor φ').obj M'₀ :=
    (coherentMarkedStraighteningPointIso φ' p').symm
  let eYon : (MarkedSimplicialPresheafDiagram.extend j_b').obj
      ((coherentMarkedStraighteningFunctor φ).obj M) ≅
      MarkedSimplicialPresheafDiagram.exteriorProduct
        ((coherentMarkedStraighteningFunctor φ).obj M)
        ((coherentMarkedStraighteningFunctor φ').obj M'₀) :=
    (MarkedSimplicialPresheafDiagram.extendSliceLeftIso b').app _ ≪≫
      (MarkedSimplicialPresheafDiagram.exteriorProductRight _).mapIso ePt'
  suffices h : eSrc.hom ≫ coherentMarkedStraighteningProductComparison φ φ' M M'₀ = eYon.hom by
    have : IsIso (eSrc.hom ≫ coherentMarkedStraighteningProductComparison φ φ' M M'₀) :=
      h.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_left eSrc.hom _
  let adj_jb' := MarkedSimplicialPresheafDiagram.extendAdjunction j_b'
  have heSrc_unit (y : B) :
      let w : coherentRealization.map M.hom.hom ≫ φ ≫ j_b' =
          coherentRealization.map isoM.hom.left.hom ≫
            coherentRealization.map P.hom.hom ≫ exteriorProductLabel φ φ' := by
        rw [← hlabel, ← Category.assoc, ← coherentRealization.map_comp,
          ← Category.assoc, ← coherentRealization.map_comp]
        exact congrArg (coherentRealization.map · ≫ exteriorProductLabel φ φ')
          (congrArg MarkedSSet.Hom.hom (Over.w isoM.hom)).symm
      SimplicialPresheafDiagram.component (adj_jb'.homEquiv _ _ eSrc.hom).hom y =
        homMap (generalConeMor M.hom.hom P.hom.hom φ (exteriorProductLabel φ φ')
          isoM.hom.left.hom j_b' w)
          (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ w))
          (generalConeMor_apex _ _ _ _ _ _ w) := by
    intro w
    have hsplit : eSrc.hom =
        (coherentMarkedStraighteningTargetChange φ j_b').inv.app M ≫
        ((straighteningLabelEqIso hlabel.symm).hom.app M ≫
         (coherentMarkedStraighteningSourceChange j_p' (exteriorProductLabel φ φ')).inv.app M ≫
         (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map isoM.hom) := by
      simp [eSrc]
    rw [hsplit, adj_jb'.homEquiv_naturality_right]
    change SimplicialPresheafDiagram.component (_ ≫ _) y = _
    rw [SimplicialPresheafDiagram.component_comp,
      coherentMarkedStraighteningTargetChange_inv_homEquiv_component]
    change _ ≫ SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.restrict j_b').map _) y = _
    rw [SimplicialPresheafDiagram.restrict_component]
    simp only [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp]
    dsimp only [j_b', MarkedSimplicialPresheafDiagram.sliceLeftFunctor]
    rw [straighteningLabelEqIso_component,
      show SimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningSourceChange j_p' (exteriorProductLabel φ φ')).inv.app M).hom (y, b') =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningSourceChange j_p' (exteriorProductLabel φ φ')).inv.app (Over.mk M.hom.hom))
          (y, b') from rfl,
      coherentStraighteningSourceChange_inv_component,
      show SimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map isoM.hom).hom (y, b') =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningFunctor (exteriorProductLabel φ φ')).map
            (Over.homMk isoM.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM.hom)) :
              Over.mk (M.hom.hom ≫ j_p') ⟶ Over.mk P.hom.hom)) (y, b') from rfl,
      coherentStraighteningFunctor_map_component]
    let c1 := coneTargetMap φ j_b' M.hom.hom
    let c2 := (isoFromLeg (congrArg (coherentRealization.map M.hom.hom ≫ ·) hlabel.symm)).hom
    let c3 := (coherentRelativeConeSourceChange j_p' (exteriorProductLabel φ φ') M.hom.hom).inv
    let c4 := coherentRelativeConeMap isoM.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM.hom))
      (exteriorProductLabel φ φ')
    have h12_free : coneFree M.hom.hom φ ≫ (c1 ≫ c2) =
        coneFree M.hom.hom (coherentRealization.map j_p' ≫ exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c2) (coneTargetMap_free φ j_b' M.hom.hom)).trans (isoFromLeg_inl _))
    have h12_base : coherentRelativeConeBase M.hom.hom φ ≫ (c1 ≫ c2) =
        j_b' ≫ coherentRelativeConeBase M.hom.hom (coherentRealization.map j_p' ≫ exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c2) (coneTargetMap_base φ j_b' M.hom.hom)).trans
          ((Category.assoc _ _ _).trans (congrArg (j_b' ≫ ·) (isoFromLeg_inr _))))
    have h123_free : coneFree M.hom.hom φ ≫ ((c1 ≫ c2) ≫ c3) =
        coneFree (M.hom.hom ≫ j_p') (exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c3) h12_free).trans
          (coherentRelativeConeSourceChange_inv_inl j_p' (exteriorProductLabel φ φ') M.hom.hom))
    have h123_base : coherentRelativeConeBase M.hom.hom φ ≫ ((c1 ≫ c2) ≫ c3) =
        j_b' ≫ coherentRelativeConeBase (M.hom.hom ≫ j_p') (exteriorProductLabel φ φ') :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c3) h12_base).trans
          ((Category.assoc _ _ _).trans (congrArg (j_b' ≫ ·)
            (coherentRelativeConeSourceChange_inv_base j_p' (exteriorProductLabel φ φ') M.hom.hom))))
    have hcone : ((c1 ≫ c2) ≫ c3) ≫ c4 =
        generalConeMor M.hom.hom P.hom.hom φ (exteriorProductLabel φ φ')
          isoM.hom.left.hom j_b' w := by
      apply pushout.hom_ext
      · change coneFree M.hom.hom φ ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
        rw [← Category.assoc, h123_free, coherentRelativeConeMap_coneLeg]
        exact (generalConeMor_inl M.hom.hom P.hom.hom φ (exteriorProductLabel φ φ')
          isoM.hom.left.hom j_b' w).symm
      · change coherentRelativeConeBase M.hom.hom φ ≫ (((c1 ≫ c2) ≫ c3) ≫ c4) = _
        rw [← Category.assoc, h123_base, Category.assoc, coherentRelativeConeMap_base]
        exact (generalConeMor_base M.hom.hom P.hom.hom φ (exteriorProductLabel φ φ')
          isoM.hom.left.hom j_b' w).symm
    rw [← Category.assoc, ← Category.assoc]
    have h12 := homMap_comp (H := c1 ≫ c2) rfl
      (coneTargetMap_old _ _ _ y) (coneTargetMap_vertex _ _ _)
      (congrArg (fun k ↦ k.obj (j_b'.obj y)) (isoFromLeg_inr (congrArg (coherentRealization.map M.hom.hom ≫ ·) hlabel.symm)))
      (congrArg (fun k ↦ k.obj (coherentConeVertex _)) (isoFromLeg_inl (congrArg (coherentRealization.map M.hom.hom ≫ ·) hlabel.symm)))
      (congrArg (fun t ↦ t.obj y) h12_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h12_free)
    change ((homMap c1 _ _ ≫ homMap c2 _ _) ≫ homMap c3 _ _) ≫ homMap c4 _ _ = _
    rw [h12]
    have h123 := homMap_comp (H := (c1 ≫ c2) ≫ c3) rfl
      (congrArg (fun t ↦ t.obj y) h12_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h12_free)
      (congrArg (fun k ↦ k.obj (j_b'.obj y)) (coherentRelativeConeSourceChange_inv_base j_p' (exteriorProductLabel φ φ') M.hom.hom))
      (coherentRelativeConeSourceChange_inv_apex j_p' (exteriorProductLabel φ φ') M.hom.hom)
      (congrArg (fun t ↦ t.obj y) h123_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h123_free)
    rw [h123]
    exact homMap_comp hcone
      (congrArg (fun t ↦ t.obj y) h123_base)
      (congrArg (fun t ↦ t.obj (coherentConeVertex _)) h123_free)
      (congrArg (fun k ↦ k.obj (j_b'.obj y)) (coherentRelativeConeMap_base isoM.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM.hom)) (exteriorProductLabel φ φ')))
      (coherentRelativeConeMap_apex (exteriorProductLabel φ φ') isoM.hom.left.hom (congrArg MarkedSSet.Hom.hom (Over.w isoM.hom)))
      (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ w))
      (generalConeMor_apex _ _ _ _ _ _ w)
  apply (adj_jb'.homEquiv _ _).injective
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro y
  have hYon_unit :
      adj_jb'.homEquiv _ _ (eYon.hom ≫ MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 _) ePt'.inv) =
      (MarkedSimplicialPresheafDiagram.sliceLeftAdjunction b').unit.app
        ((coherentMarkedStraighteningFunctor φ).obj M) := by
    have h1 : eYon.hom ≫ MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 _) ePt'.inv =
        (MarkedSimplicialPresheafDiagram.extendSliceLeftIso b').hom.app _ := by
      dsimp only [eYon, Iso.trans_hom, Functor.mapIso_hom]
      rw [Category.assoc]
      change (MarkedSimplicialPresheafDiagram.extendSliceLeftIso b').hom.app _ ≫
        (MarkedSimplicialPresheafDiagram.exteriorProductRight _).map ePt'.hom ≫
        (MarkedSimplicialPresheafDiagram.exteriorProductRight _).map ePt'.inv = _
      rw [← CategoryTheory.Functor.map_comp, ePt'.hom_inv_id, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [h1]
    change adj_jb'.homEquiv _ _
      ((adj_jb'.leftAdjointUniq (MarkedSimplicialPresheafDiagram.sliceLeftAdjunction b')).hom.app _) = _
    exact Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _
  apply CartesianMonoidalCategory.hom_ext
  · -- First coordinate: both sides are `𝟙 ((St⁺_φ(M)).diagram.presheaf.value y)`!
    have hRHS :
        SimplicialPresheafDiagram.component (adj_jb'.homEquiv _ _ eYon.hom).hom y ≫
          fst _ _ = 𝟙 _ := by
      have h2 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom y ≫ fst _ _)
        ((adj_jb'.homEquiv_naturality_right eYon.hom _).symm.trans hYon_unit)
      have h6 : SimplicialPresheafDiagram.component
          (adj_jb'.homEquiv _ _ eYon.hom ≫
            (MarkedSimplicialPresheafDiagram.restrict j_b').map
              (MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 _) ePt'.inv)).hom y ≫ fst _ _ =
          SimplicialPresheafDiagram.component (adj_jb'.homEquiv _ _ eYon.hom).hom y ≫ fst _ _ := by
        rw [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
          Category.assoc]
        refine congrArg (_ ≫ ·) ?_
        rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b',
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
          MarkedSimplicialPresheafDiagram.id_hom, SimplicialPresheafDiagram.component_id]
        exact (tensorHom_fst _ _).trans (Category.comp_id _)
      rw [← h6, h2]
      have hu : (MarkedSimplicialPresheafDiagram.sliceLeftAdjunction b').unit.app
          ((coherentMarkedStraighteningFunctor φ).obj M) =
          (MarkedSimplicialPresheafDiagram.sliceLeftToFunData b' _ _ (𝟙 _)).val := rfl
      rw [hu, (MarkedSimplicialPresheafDiagram.sliceLeftToFunData b' _ _ (𝟙 _)).property y,
        MarkedSimplicialPresheafDiagram.id_hom, SimplicialPresheafDiagram.component_id]
      change (lift _ _ ≫ 𝟙 _) ≫ fst _ _ = _
      rw [Category.comp_id, lift_fst]
      rfl
    rw [hRHS, adj_jb'.homEquiv_naturality_right, MarkedSimplicialPresheafDiagram.comp_hom,
      SimplicialPresheafDiagram.component_comp, Category.assoc]
    have hcomp_s :
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict j_b').map
            (coherentMarkedStraighteningProductComparison φ φ' M M'₀)).hom y ≫ fst _ _ =
        SimplicialPresheafDiagram.component
          (straighteningProdFirstCoord φ φ' M M'₀).hom (y, b') := by
      rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b']
      exact MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst_hom _ _ (y, b')
    rw [hcomp_s, heSrc_unit y, straighteningProdFirstCoord_component_eq_homMap]
    have w_src : coherentRealization.map M.hom.hom ≫ φ ≫ j_b' =
        coherentRealization.map isoM.hom.left.hom ≫
          coherentRealization.map P.hom.hom ≫ exteriorProductLabel φ φ' := by
      rw [← hlabel, ← Category.assoc, ← coherentRealization.map_comp, ← Category.assoc,
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ exteriorProductLabel φ φ')
        (congrArg MarkedSSet.Hom.hom (Over.w isoM.hom)).symm
    have w_fst : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
        coherentRealization.map (fst M.left.obj M'₀.left.obj) ≫
          coherentRealization.map M.hom.hom ≫ φ := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (fst M.left.obj M'₀.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ φ) (tensorHom_fst _ _)
    have hcone_id :
        generalConeMor M.hom.hom P.hom.hom φ (exteriorProductLabel φ φ') isoM.hom.left.hom j_b' w_src ≫
        generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel φ φ') φ
          (fst M.left.obj M'₀.left.obj) (SimplicialCategoryProduct.π₁ B B') w_fst =
        𝟙 (coherentRelativeCone M.hom.hom φ) := by
      apply pushout.hom_ext
      · rw [← Category.assoc, generalConeMor_inl, Category.assoc, generalConeMor_inl,
          ← Category.assoc, ← coherentRealization.map_comp, ← simplicialJoinBifunctor.map_comp]
        have hpr : (isoM.hom.left.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (fst M.left.obj M'₀.left.obj ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := by
          apply Prod.ext
          · exact lift_fst _ _
          · exact Category.id_comp _
        change coherentRealization.map (simplicialJoinBifunctor.map
          ((isoM.hom.left.hom ×ₘ 𝟙 _) ≫ (fst M.left.obj M'₀.left.obj ×ₘ 𝟙 _))) ≫ _ = _
        rw [hpr, simplicialJoinBifunctor.map_id, coherentRealization.map_id, Category.id_comp]
        exact (Category.comp_id _).symm
      · change coherentRelativeConeBase _ _ ≫ _ = coherentRelativeConeBase _ _ ≫ _
        rw [← Category.assoc, generalConeMor_base, Category.assoc, generalConeMor_base,
          ← Category.assoc, MarkedSimplicialPresheafDiagram.sliceLeftFunctor_π₁,
          Category.id_comp, Category.comp_id]
    have hhom := homMap_comp hcone_id
      (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ w_src))
      (generalConeMor_apex _ _ _ _ _ _ w_src)
      (congrArg (fun t ↦ t.obj (y, b')) (generalConeMor_base _ _ _ _ _ _ w_fst))
      (generalConeMor_apex _ _ _ _ _ _ w_fst)
      rfl rfl
    exact hhom.trans (by simp [homMap]; rfl)
  · -- Second coordinate: postcompose with the isomorphism `ePt'.inv` at `b'`.
    have : Mono (SimplicialPresheafDiagram.component ePt'.inv.hom b') :=
      MarkedSimplicialPresheafDiagram.mono_component_of_isIso ePt'.inv b'
    apply (cancel_mono (SimplicialPresheafDiagram.component ePt'.inv.hom b')).1
    have hRHS :
        SimplicialPresheafDiagram.component (adj_jb'.homEquiv _ _ eYon.hom).hom y ≫
          snd _ _ ≫ SimplicialPresheafDiagram.component ePt'.inv.hom b' =
        lift (toUnit _ ≫ eId SSet.{u} b') (stdSimplex.isTerminalObj₀.from _) := by
      have h2 := congrArg (fun k ↦ SimplicialPresheafDiagram.component k.hom y ≫ snd _ _)
        ((adj_jb'.homEquiv_naturality_right eYon.hom _).symm.trans hYon_unit)
      have h6 : SimplicialPresheafDiagram.component
          (adj_jb'.homEquiv _ _ eYon.hom ≫
            (MarkedSimplicialPresheafDiagram.restrict j_b').map
              (MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 _) ePt'.inv)).hom y ≫ snd _ _ =
          SimplicialPresheafDiagram.component (adj_jb'.homEquiv _ _ eYon.hom).hom y ≫
            snd _ _ ≫ SimplicialPresheafDiagram.component ePt'.inv.hom b' := by
        rw [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp,
          Category.assoc]
        refine congrArg (_ ≫ ·) ?_
        rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b',
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom]
        exact tensorHom_snd _ _
      rw [← h6, h2]
      have hu : (MarkedSimplicialPresheafDiagram.sliceLeftAdjunction b').unit.app
          ((coherentMarkedStraighteningFunctor φ).obj M) =
          (MarkedSimplicialPresheafDiagram.sliceLeftToFunData b' _ _ (𝟙 _)).val := rfl
      rw [hu, (MarkedSimplicialPresheafDiagram.sliceLeftToFunData b' _ _ (𝟙 _)).property y,
        MarkedSimplicialPresheafDiagram.id_hom, SimplicialPresheafDiagram.component_id]
      change (lift _ _ ≫ 𝟙 _) ≫ snd _ _ = _
      rw [Category.comp_id, lift_snd]
      rfl
    rw [Category.assoc, Category.assoc, hRHS]
    rw [adj_jb'.homEquiv_naturality_right, MarkedSimplicialPresheafDiagram.comp_hom,
      SimplicialPresheafDiagram.component_comp, Category.assoc]
    have hcomp_s :
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict j_b').map
            (coherentMarkedStraighteningProductComparison φ φ' M M'₀)).hom y ≫ snd _ _ =
        SimplicialPresheafDiagram.component
          (straighteningProdSecondCoord φ φ' M M'₀).hom (y, b') := by
      rw [MarkedSimplicialPresheafDiagram.markedRestrict_component j_b']
      exact MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd_hom _ _ (y, b')
    rw [← Category.assoc _ (snd _ _), hcomp_s, heSrc_unit y,
      straighteningProdSecondCoord_component_eq_homMap]
    let toB₀ : B ⟶ coherentRealization.obj (Δ[0] : SSet.{u}) :=
      { obj := fun _ ↦ straighteningPointObject
        map := fun _ _ ↦ toUnit _ ≫ eId SSet.{u} straighteningPointObject
        map_id := fun _ ↦ by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
          exact (pointHom_subsingleton _ _ _).elim _ _
        map_comp := fun _ _ _ ↦ by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
          exact (pointHom_subsingleton _ _ _).elim _ _ }
    have w1 : coherentRealization.map M.hom.hom ≫ φ ≫ toB₀ =
        coherentRealization.map (stdSimplex.isTerminalObj₀.from M.left.obj) ≫
          coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ straighteningPointIdentity := by
      apply EnrichedFunctor.ext
      · intro u v
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        exact (pointHom_subsingleton _ _ _).elim _ _
      · intro u
        exact (pointObject_unique _).trans (pointObject_unique _).symm
    have w2 : coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ straighteningPointIdentity ≫ ψ' =
        coherentRealization.map (𝟙 (Δ[0] : SSet.{u})) ≫ coherentRealization.map p' ≫ φ' := by
      rw [Category.id_comp]
    have hjb_π₂ : j_b' ≫ SimplicialCategoryProduct.π₂ B B' = toB₀ ≫ ψ' := by
      apply EnrichedFunctor.ext
      · intro u v
        change lift (𝟙 _) (toUnit _ ≫ eId SSet.{u} b') ≫ snd _ _ =
          (toUnit _ ≫ eId SSet.{u} straighteningPointObject) ≫ ψ'.map _ _
        rw [lift_snd, Category.assoc, ψ'.map_id]
      · intro u
        rfl
    have w_src : coherentRealization.map M.hom.hom ≫ φ ≫ j_b' =
        coherentRealization.map isoM.hom.left.hom ≫
          coherentRealization.map P.hom.hom ≫ exteriorProductLabel φ φ' := by
      rw [← hlabel, ← Category.assoc, ← coherentRealization.map_comp, ← Category.assoc,
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ exteriorProductLabel φ φ')
        (congrArg MarkedSSet.Hom.hom (Over.w isoM.hom)).symm
    have w_snd : coherentRealization.map P.hom.hom ≫
        exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
        coherentRealization.map (snd M.left.obj M'₀.left.obj) ≫
          coherentRealization.map M'₀.hom.hom ≫ φ' := by
      rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
        ← Category.assoc (coherentRealization.map P.hom.hom), ← coherentRealization.map_comp,
        ← Category.assoc (coherentRealization.map (snd M.left.obj M'₀.left.obj)),
        ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ φ') (tensorHom_snd _ _)
    have hcone_eq :
        generalConeMor M.hom.hom P.hom.hom φ (exteriorProductLabel φ φ') isoM.hom.left.hom j_b' w_src ≫
        generalConeMor P.hom.hom M'₀.hom.hom (exteriorProductLabel φ φ') φ'
          (snd M.left.obj M'₀.left.obj) (SimplicialCategoryProduct.π₂ B B') w_snd =
        generalConeMor M.hom.hom (𝟙 (Δ[0] : SSet.{u})) φ straighteningPointIdentity
          (stdSimplex.isTerminalObj₀.from M.left.obj) toB₀ w1 ≫
        generalConeMor (𝟙 (Δ[0] : SSet.{u})) p' straighteningPointIdentity φ' (𝟙 _) ψ' w2 := by
      apply pushout.hom_ext
      · rw [← Category.assoc, generalConeMor_inl, Category.assoc, generalConeMor_inl,
          ← Category.assoc, ← coherentRealization.map_comp,
          ← Category.assoc, generalConeMor_inl, Category.assoc, generalConeMor_inl,
          ← Category.assoc, ← coherentRealization.map_comp,
          ← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp]
        exact congrArg (fun k ↦ coherentRealization.map (simplicialJoinBifunctor.map k) ≫ _)
          (Prod.ext (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl)
      · change coherentRelativeConeBase _ _ ≫ _ = coherentRelativeConeBase _ _ ≫ _
        rw [← Category.assoc (coherentRelativeConeBase _ _), generalConeMor_base,
          Category.assoc, generalConeMor_base, ← Category.assoc, hjb_π₂,
          ← Category.assoc (coherentRelativeConeBase _ _), generalConeMor_base]
        refine Eq.trans (Category.assoc toB₀ ψ' _) ?_
        refine Eq.trans ?_ (Category.assoc toB₀ _ _).symm
        exact congrArg (toB₀ ≫ ·) (generalConeMor_base (𝟙 (Δ[0] : SSet.{u})) p'
          straighteningPointIdentity φ' (𝟙 _) ψ' w2).symm
    have hhom_eq :
        homMap (generalConeMor M.hom.hom P.hom.hom φ (exteriorProductLabel φ φ')
            isoM.hom.left.hom j_b' w_src)
            (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ w_src))
            (generalConeMor_apex _ _ _ _ _ _ w_src) ≫
          homMap (generalConeMor P.hom.hom M'₀.hom.hom (exteriorProductLabel φ φ') φ'
            (snd M.left.obj M'₀.left.obj) (SimplicialCategoryProduct.π₂ B B') w_snd)
            (congrArg (fun t ↦ t.obj (y, b')) (generalConeMor_base _ _ _ _ _ _ w_snd))
            (generalConeMor_apex _ _ _ _ _ _ w_snd) =
        homMap (generalConeMor M.hom.hom (𝟙 (Δ[0] : SSet.{u})) φ straighteningPointIdentity
            (stdSimplex.isTerminalObj₀.from M.left.obj) toB₀ w1)
            (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ w1))
            (generalConeMor_apex _ _ _ _ _ _ w1) ≫
          homMap (generalConeMor (𝟙 (Δ[0] : SSet.{u})) p' straighteningPointIdentity φ' (𝟙 _) ψ' w2)
            (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w2))
            (generalConeMor_apex _ _ _ _ _ _ w2) := by
      have hbase_comp : coherentRelativeConeBase _ _ ≫
          (generalConeMor M.hom.hom (𝟙 (Δ[0] : SSet.{u})) φ straighteningPointIdentity
            (stdSimplex.isTerminalObj₀.from M.left.obj) toB₀ w1 ≫
          generalConeMor (𝟙 (Δ[0] : SSet.{u})) p' straighteningPointIdentity φ' (𝟙 _) ψ' w2) =
          (toB₀ ≫ ψ') ≫ coherentRelativeConeBase p' φ' := by
        rw [← Category.assoc, generalConeMor_base, Category.assoc, generalConeMor_base,
          ← Category.assoc]
      have hl := homMap_comp hcone_eq
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ w_src))
        (generalConeMor_apex _ _ _ _ _ _ w_src)
        (congrArg (fun t ↦ t.obj (y, b')) (generalConeMor_base _ _ _ _ _ _ w_snd))
        (generalConeMor_apex _ _ _ _ _ _ w_snd)
        (congrArg (fun t ↦ t.obj y) hbase_comp)
        (by
          change ((generalConeMor _ _ _ _ _ _ w2).obj ((generalConeMor _ _ _ _ _ _ w1).obj _)) = _
          rw [generalConeMor_apex, generalConeMor_apex]; rfl)
      have hr := homMap_comp rfl
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ w1))
        (generalConeMor_apex _ _ _ _ _ _ w1)
        (congrArg (fun t ↦ t.obj straighteningPointObject) (generalConeMor_base _ _ _ _ _ _ w2))
        (generalConeMor_apex _ _ _ _ _ _ w2)
        (congrArg (fun t ↦ t.obj y) hbase_comp)
        (by
          change ((generalConeMor _ _ _ _ _ _ w2).obj ((generalConeMor _ _ _ _ _ _ w1).obj _)) = _
          rw [generalConeMor_apex, generalConeMor_apex])
      exact hl.trans hr.symm
    rw [← Category.assoc]
    refine (congrArg (· ≫ SimplicialPresheafDiagram.component ePt'.inv.hom b') hhom_eq).trans ?_
    rw [Category.assoc]
    dsimp only [ePt', Iso.symm_inv]
    rw [coherentMarkedStraighteningPointIso_unit_component φ' p']
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [← Category.assoc]
      exact congrArg (· ≫ eId SSet.{u} b') (toUnit_unique _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-! ### Source-change compatibility of `coherentMarkedStraighteningProductComparison` -/

set_option maxHeartbeats 800000 in
/-- Source-change compatibility for `coherentMarkedStraighteningProductComparison`:
pulling back along `p : T ⟶ S`, `p' : T' ⟶ S'` commutes with the comparison morphism
up to the canonical source-change isomorphisms. -/
theorem coherentMarkedStraighteningProductComparison_sourceChange
    {T T' : SSet.{u}} (p : T ⟶ S) (p' : T' ⟶ S')
    (M : MarkedSSetOver T) (M' : MarkedSSetOver T') (x : SimplicialCategoryProduct.obj B B') :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ'
        ((Over.map (MarkedSSet.sharp.map p)).obj M)
        ((Over.map (MarkedSSet.sharp.map p')).obj M')) x) ↔
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison
        (coherentRealization.map p ≫ φ) (coherentRealization.map p' ≫ φ') M M') x) := by
  let ψ := coherentRealization.map p ≫ φ
  let ψ' := coherentRealization.map p' ≫ φ'
  let P := (MarkedSSet.exteriorProduct M').obj M
  let Q := (MarkedSSet.exteriorProduct ((Over.map (MarkedSSet.sharp.map p')).obj M')).obj
    ((Over.map (MarkedSSet.sharp.map p)).obj M)
  have hlabel : coherentRealization.map (p ⊗ₘ p') ≫ exteriorProductLabel φ φ' =
      exteriorProductLabel ψ ψ' := by
    apply simplicialCategoryProduct_hom_ext
    · rw [Category.assoc, exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
        ← Category.assoc, ← coherentRealization.map_comp, tensorHom_fst,
        coherentRealization.map_comp, Category.assoc, exteriorProductLabel,
        SimplicialCategoryProduct.pair_π₁]
    · rw [Category.assoc, exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
        ← Category.assoc, ← coherentRealization.map_comp, tensorHom_snd,
        coherentRealization.map_comp, Category.assoc, exteriorProductLabel,
        SimplicialCategoryProduct.pair_π₂]
  let isoProd : Q ≅ (Over.map (MarkedSSet.sharp.map (p ⊗ₘ p'))).obj P :=
    Over.isoMk (Iso.refl _) (by
      apply MarkedSSet.hom_ext
      change 𝟙 _ ≫ (M.hom.hom ⊗ₘ M'.hom.hom) ≫ (p ⊗ₘ p') = (M.hom.hom ≫ p) ⊗ₘ (M'.hom.hom ≫ p')
      rw [Category.id_comp, tensorHom_comp_tensorHom])
  let eL : (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).obj Q ≅
      (coherentMarkedStraighteningFunctor (exteriorProductLabel ψ ψ')).obj P :=
    (coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).mapIso isoProd ≪≫
    (coherentMarkedStraighteningSourceChange (p ⊗ₘ p') (exteriorProductLabel φ φ')).app P ≪≫
    (straighteningLabelEqIso hlabel).app P
  let eR₁ := (coherentMarkedStraighteningSourceChange p φ).app M
  let eR₂ := (coherentMarkedStraighteningSourceChange p' φ').app M'
  let eR : MarkedSimplicialPresheafDiagram.exteriorProduct
      ((coherentMarkedStraighteningFunctor φ).obj ((Over.map (MarkedSSet.sharp.map p)).obj M))
      ((coherentMarkedStraighteningFunctor φ').obj ((Over.map (MarkedSSet.sharp.map p')).obj M')) ≅
      MarkedSimplicialPresheafDiagram.exteriorProduct
      ((coherentMarkedStraighteningFunctor ψ).obj M)
      ((coherentMarkedStraighteningFunctor ψ').obj M') :=
    (MarkedSimplicialPresheafDiagram.exteriorProductLeft _).mapIso eR₁ ≪≫
    (MarkedSimplicialPresheafDiagram.exteriorProductRight _).mapIso eR₂
  have hsq :
      coherentMarkedStraighteningProductComparison φ φ'
        ((Over.map (MarkedSSet.sharp.map p)).obj M)
        ((Over.map (MarkedSSet.sharp.map p')).obj M') ≫ eR.hom =
      eL.hom ≫ coherentMarkedStraighteningProductComparison ψ ψ' M M' := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro y
    rw [MarkedSimplicialPresheafDiagram.comp_hom, MarkedSimplicialPresheafDiagram.comp_hom,
      SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
    have wQ : coherentRealization.map Q.hom.hom ≫ exteriorProductLabel φ φ' ≫
        𝟙 (SimplicialCategoryProduct.obj B B') =
        coherentRealization.map (𝟙 Q.left.obj) ≫ coherentRealization.map P.hom.hom ≫
          exteriorProductLabel ψ ψ' := by
      rw [Category.comp_id, coherentRealization.map_id, Category.id_comp, ← hlabel,
        ← Category.assoc, ← coherentRealization.map_comp]
      exact congrArg (coherentRealization.map · ≫ exteriorProductLabel φ φ')
        (tensorHom_comp_tensorHom M.hom.hom M'.hom.hom p p').symm
    have heL_comp :
        SimplicialPresheafDiagram.component eL.hom.hom y =
        homMap (generalConeMor Q.hom.hom P.hom.hom (exteriorProductLabel φ φ')
            (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ)
          (congrArg (fun t ↦ t.obj y) (generalConeMor_base Q.hom.hom P.hom.hom
            (exteriorProductLabel φ φ') (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ))
          (generalConeMor_apex Q.hom.hom P.hom.hom
            (exteriorProductLabel φ φ') (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ) := by
      dsimp only [eL, Iso.trans_hom, Functor.mapIso_hom]
      simp only [MarkedSimplicialPresheafDiagram.comp_hom, SimplicialPresheafDiagram.component_comp]
      rw [show SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ')).map isoProd.hom).hom y =
          SimplicialPresheafDiagram.component
            ((coherentStraighteningFunctor (exteriorProductLabel φ φ')).map
              (Over.homMk (𝟙 _) (by
                change 𝟙 _ ≫ (M.hom.hom ⊗ₘ M'.hom.hom) ≫ (p ⊗ₘ p') = _
                rw [Category.id_comp, tensorHom_comp_tensorHom]; rfl) :
                Over.mk Q.hom.hom ⟶ Over.mk (P.hom.hom ≫ (p ⊗ₘ p')))) y from rfl,
        coherentStraighteningFunctor_map_component,
        show SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningSourceChange (p ⊗ₘ p') (exteriorProductLabel φ φ')).app P).hom.hom y =
          SimplicialPresheafDiagram.component
            ((coherentStraighteningSourceChange (p ⊗ₘ p') (exteriorProductLabel φ φ')).hom.app
              (Over.mk P.hom.hom)) y from rfl,
        coherentStraighteningSourceChange_hom_component,
        show SimplicialPresheafDiagram.component
          ((straighteningLabelEqIso hlabel).app P).hom.hom y =
          SimplicialPresheafDiagram.component
            ((straighteningLabelEqIso hlabel).hom.app P).hom y from rfl,
        straighteningLabelEqIso_component]
      have hQ_eq : 𝟙 Q.left.obj ≫ (M.hom.hom ⊗ₘ M'.hom.hom) ≫ (p ⊗ₘ p') = Q.hom.hom := by
        change 𝟙 _ ≫ (M.hom.hom ⊗ₘ M'.hom.hom) ≫ (p ⊗ₘ p') = (M.hom.hom ≫ p) ⊗ₘ (M'.hom.hom ≫ p')
        rw [Category.id_comp, tensorHom_comp_tensorHom]
      let c1 := coherentRelativeConeMap (𝟙 Q.left.obj) hQ_eq (exteriorProductLabel φ φ')
      let c2 := (coherentRelativeConeSourceChange (p ⊗ₘ p') (exteriorProductLabel φ φ') P.hom.hom).hom
      let c3 := (isoFromLeg (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)).hom
      have h12_base : coherentRelativeConeBase Q.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2) =
          coherentRelativeConeBase P.hom.hom (coherentRealization.map (p ⊗ₘ p') ≫ exteriorProductLabel φ φ') :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ c2) (coherentRelativeConeMap_base (𝟙 Q.left.obj) hQ_eq (exteriorProductLabel φ φ'))).trans
            (coherentRelativeConeSourceChange_base (p ⊗ₘ p') (exteriorProductLabel φ φ') P.hom.hom))
      have h12_inl : coneFree Q.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2) =
          coherentRealization.map (simplicialJoinBifunctor.map (𝟙 Q.left.obj ×ₘ 𝟙 Δ[0])) ≫
            coneFree P.hom.hom (coherentRealization.map (p ⊗ₘ p') ≫ exteriorProductLabel φ φ') := by
        rw [← Category.assoc]
        change (coneFree Q.hom.hom (exteriorProductLabel φ φ') ≫ c1) ≫ c2 = _
        rw [coherentRelativeConeMap_coneLeg, Category.assoc]
        exact congrArg (_ ≫ ·) (coherentRelativeConeSourceChange_inl (p ⊗ₘ p') (exteriorProductLabel φ φ') P.hom.hom)
      have hcone : (c1 ≫ c2) ≫ c3 =
          generalConeMor Q.hom.hom P.hom.hom (exteriorProductLabel φ φ')
            (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ := by
        apply pushout.hom_ext
        · change (coneFree Q.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2)) ≫ c3 = _
          rw [h12_inl, Category.assoc, isoFromLeg_inl]
          exact (generalConeMor_inl Q.hom.hom P.hom.hom (exteriorProductLabel φ φ')
            (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ).symm
        · change (coherentRelativeConeBase Q.hom.hom (exteriorProductLabel φ φ') ≫ (c1 ≫ c2)) ≫ c3 = _
          rw [h12_base, isoFromLeg_inr, generalConeMor_base, Category.id_comp]
      rw [← Category.assoc]
      have h12 := homMap_comp (H := c1 ≫ c2) rfl
        (congrArg (fun k ↦ k.obj y) (coherentRelativeConeMap_base (𝟙 Q.left.obj) hQ_eq (exteriorProductLabel φ φ')))
        (coherentRelativeConeMap_apex (exteriorProductLabel φ φ') (𝟙 Q.left.obj) hQ_eq)
        (congrArg (fun k ↦ k.obj y) (coherentRelativeConeSourceChange_base (p ⊗ₘ p') (exteriorProductLabel φ φ') P.hom.hom))
        (coherentRelativeConeSourceChange_apex (p ⊗ₘ p') (exteriorProductLabel φ φ') P.hom.hom)
        (congrArg (fun t ↦ t.obj y) h12_base)
        ((congrArg c2.obj (coherentRelativeConeMap_apex (exteriorProductLabel φ φ') (𝟙 Q.left.obj) hQ_eq)).trans
          (coherentRelativeConeSourceChange_apex (p ⊗ₘ p') (exteriorProductLabel φ φ') P.hom.hom))
      change (homMap c1 _ _ ≫ homMap c2 _ _) ≫ homMap c3 _ _ = _
      rw [h12]
      exact homMap_comp hcone
        (congrArg (fun t ↦ t.obj y) h12_base)
        ((congrArg c2.obj (coherentRelativeConeMap_apex (exteriorProductLabel φ φ') (𝟙 Q.left.obj) hQ_eq)).trans
          (coherentRelativeConeSourceChange_apex (p ⊗ₘ p') (exteriorProductLabel φ φ') P.hom.hom))
        (congrArg (fun k ↦ k.obj y) (isoFromLeg_inr (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)))
        (congrArg (fun k ↦ k.obj (coherentConeVertex _)) (isoFromLeg_inl (congrArg (coherentRealization.map P.hom.hom ≫ ·) hlabel)))
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base Q.hom.hom P.hom.hom (exteriorProductLabel φ φ') (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ))
        (generalConeMor_apex Q.hom.hom P.hom.hom (exteriorProductLabel φ φ') (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ)
    apply CartesianMonoidalCategory.hom_ext
    · -- First coordinate
      have heR_fst : SimplicialPresheafDiagram.component eR.hom.hom y ≫ fst _ _ =
          fst (((coherentMarkedStraighteningFunctor φ).obj
              ((Over.map (MarkedSSet.sharp.map p)).obj M)).diagram.presheaf.value (unop (op y)).1) _ ≫
            SimplicialPresheafDiagram.component eR₁.hom.hom y.1 := by
        dsimp only [eR, Iso.trans_hom, Functor.mapIso_hom]
        change SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.exteriorProductMap eR₁.hom (𝟙 _)).hom ≫
            (MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 _) eR₂.hom).hom) y ≫ fst _ _ = _
        rw [SimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
          MarkedSimplicialPresheafDiagram.id_hom, MarkedSimplicialPresheafDiagram.id_hom,
          SimplicialPresheafDiagram.component_id, SimplicialPresheafDiagram.component_id,
          Category.assoc, tensorHom_fst, Category.comp_id, tensorHom_fst]
        rfl
      rw [Category.assoc, heR_fst, ← Category.assoc]
      unfold coherentMarkedStraighteningProductComparison
      rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst_hom,
        Category.assoc,
        MarkedSimplicialPresheafDiagram.exteriorProductLift_component_fst_hom,
        heL_comp, straighteningProdFirstCoord_component_eq_homMap,
        straighteningProdFirstCoord_component_eq_homMap,
        show SimplicialPresheafDiagram.component eR₁.hom.hom y.1 =
          SimplicialPresheafDiagram.component
            ((coherentStraighteningSourceChange p φ).hom.app (Over.mk M.hom.hom)) y.1 from rfl,
        coherentStraighteningSourceChange_hom_component]
      have wQ1 : coherentRealization.map Q.hom.hom ≫
          exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₁ B B' =
          coherentRealization.map (fst M.left.obj M'.left.obj) ≫
            coherentRealization.map (M.hom.hom ≫ p) ≫ φ := by
        rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁, ← Category.assoc,
          ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp]
        exact congrArg (coherentRealization.map · ≫ φ) (tensorHom_fst _ _)
      have wP1 : coherentRealization.map P.hom.hom ≫
          exteriorProductLabel ψ ψ' ≫ SimplicialCategoryProduct.π₁ B B' =
          coherentRealization.map (fst M.left.obj M'.left.obj) ≫
            coherentRealization.map M.hom.hom ≫ ψ := by
        rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₁,
          ← Category.assoc (coherentRealization.map P.hom.hom),
          ← coherentRealization.map_comp,
          ← Category.assoc (coherentRealization.map (fst M.left.obj M'.left.obj)),
          ← coherentRealization.map_comp]
        exact congrArg (coherentRealization.map · ≫ ψ) (tensorHom_fst _ _)
      have hcone :
          generalConeMor Q.hom.hom (M.hom.hom ≫ p) (exteriorProductLabel φ φ') φ
            (fst _ _) (SimplicialCategoryProduct.π₁ B B') wQ1 ≫
          (coherentRelativeConeSourceChange p φ M.hom.hom).hom =
          generalConeMor Q.hom.hom P.hom.hom (exteriorProductLabel φ φ')
            (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ ≫
          generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel ψ ψ') ψ
            (fst _ _) (SimplicialCategoryProduct.π₁ B B') wP1 := by
        apply pushout.hom_ext
        · change (coneFree Q.hom.hom (exteriorProductLabel φ φ') ≫
              generalConeMor Q.hom.hom (M.hom.hom ≫ p) (exteriorProductLabel φ φ') φ
                (fst _ _) (SimplicialCategoryProduct.π₁ B B') wQ1) ≫
              (coherentRelativeConeSourceChange p φ M.hom.hom).hom =
            (coneFree Q.hom.hom (exteriorProductLabel φ φ') ≫
              generalConeMor Q.hom.hom P.hom.hom (exteriorProductLabel φ φ')
                (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ) ≫
              generalConeMor P.hom.hom M.hom.hom (exteriorProductLabel ψ ψ') ψ
                (fst _ _) (SimplicialCategoryProduct.π₁ B B') wP1
          rw [generalConeMor_inl, Category.assoc, coherentRelativeConeSourceChange_inl,
            generalConeMor_inl, Category.assoc, generalConeMor_inl]
          have hid : coherentRealization.map
              (simplicialJoinBifunctor.map (𝟙 Q.left.obj ×ₘ 𝟙 (Δ[0] : SSet.{u}))) =
              𝟙 (coherentRealization.obj (simplicialJoin Q.left.obj (Δ[0] : SSet.{u}))) := by
            change coherentRealization.map (simplicialJoinBifunctor.map (𝟙 _)) = _
            rw [simplicialJoinBifunctor.map_id, coherentRealization.map_id]
          rw [hid, Category.id_comp]
          rfl
        · rw [← Category.assoc, generalConeMor_base, Category.assoc,
            coherentRelativeConeSourceChange_base, ← Category.assoc, generalConeMor_base,
            Category.id_comp, generalConeMor_base]
      have hl := homMap_comp hcone
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ wQ1))
        (generalConeMor_apex _ _ _ _ _ _ wQ1)
        (congrArg (fun k ↦ k.obj y.1) (coherentRelativeConeSourceChange_base p φ M.hom.hom))
        (coherentRelativeConeSourceChange_apex p φ M.hom.hom)
        (congrArg (fun t ↦ t.obj y) (by
          rw [← Category.assoc, generalConeMor_base, Category.id_comp, generalConeMor_base] :
          coherentRelativeConeBase _ _ ≫ (generalConeMor _ _ _ _ _ _ wQ ≫ generalConeMor _ _ _ _ _ _ wP1) =
            SimplicialCategoryProduct.π₁ B B' ≫ _))
        ((congrArg (generalConeMor _ _ _ _ _ _ wP1).obj (generalConeMor_apex _ _ _ _ _ _ wQ)).trans
          (generalConeMor_apex _ _ _ _ _ _ wP1))
      have hr := homMap_comp rfl
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ wQ))
        (generalConeMor_apex _ _ _ _ _ _ wQ)
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ wP1))
        (generalConeMor_apex _ _ _ _ _ _ wP1)
        (congrArg (fun t ↦ t.obj y) (by
          rw [← Category.assoc, generalConeMor_base, Category.id_comp, generalConeMor_base] :
          coherentRelativeConeBase _ _ ≫ (generalConeMor _ _ _ _ _ _ wQ ≫ generalConeMor _ _ _ _ _ _ wP1) =
            SimplicialCategoryProduct.π₁ B B' ≫ _))
        ((congrArg (generalConeMor _ _ _ _ _ _ wP1).obj (generalConeMor_apex _ _ _ _ _ _ wQ)).trans
          (generalConeMor_apex _ _ _ _ _ _ wP1))
      exact hl.trans hr.symm
    · -- Second coordinate
      have heR_snd : SimplicialPresheafDiagram.component eR.hom.hom y ≫ snd _ _ =
          snd _ (((coherentMarkedStraighteningFunctor φ').obj
              ((Over.map (MarkedSSet.sharp.map p')).obj M')).diagram.presheaf.value (unop (op y)).2) ≫
            SimplicialPresheafDiagram.component eR₂.hom.hom y.2 := by
        dsimp only [eR, Iso.trans_hom, Functor.mapIso_hom]
        change SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.exteriorProductMap eR₁.hom (𝟙 _)).hom ≫
            (MarkedSimplicialPresheafDiagram.exteriorProductMap (𝟙 _) eR₂.hom).hom) y ≫ snd _ _ = _
        rw [SimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component_hom,
          MarkedSimplicialPresheafDiagram.id_hom, MarkedSimplicialPresheafDiagram.id_hom,
          SimplicialPresheafDiagram.component_id, SimplicialPresheafDiagram.component_id,
          Category.assoc, tensorHom_snd, ← Category.assoc, tensorHom_snd, Category.comp_id]
        rfl
      rw [Category.assoc, heR_snd, ← Category.assoc]
      unfold coherentMarkedStraighteningProductComparison
      rw [MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd_hom,
        Category.assoc,
        MarkedSimplicialPresheafDiagram.exteriorProductLift_component_snd_hom,
        heL_comp, straighteningProdSecondCoord_component_eq_homMap,
        straighteningProdSecondCoord_component_eq_homMap,
        show SimplicialPresheafDiagram.component eR₂.hom.hom y.2 =
          SimplicialPresheafDiagram.component
            ((coherentStraighteningSourceChange p' φ').hom.app (Over.mk M'.hom.hom)) y.2 from rfl,
        coherentStraighteningSourceChange_hom_component]
      have wQ2 : coherentRealization.map Q.hom.hom ≫
          exteriorProductLabel φ φ' ≫ SimplicialCategoryProduct.π₂ B B' =
          coherentRealization.map (snd M.left.obj M'.left.obj) ≫
            coherentRealization.map (M'.hom.hom ≫ p') ≫ φ' := by
        rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂, ← Category.assoc,
          ← coherentRealization.map_comp, ← Category.assoc, ← coherentRealization.map_comp]
        exact congrArg (coherentRealization.map · ≫ φ') (tensorHom_snd _ _)
      have wP2 : coherentRealization.map P.hom.hom ≫
          exteriorProductLabel ψ ψ' ≫ SimplicialCategoryProduct.π₂ B B' =
          coherentRealization.map (snd M.left.obj M'.left.obj) ≫
            coherentRealization.map M'.hom.hom ≫ ψ' := by
        rw [exteriorProductLabel, SimplicialCategoryProduct.pair_π₂,
          ← Category.assoc (coherentRealization.map P.hom.hom),
          ← coherentRealization.map_comp,
          ← Category.assoc (coherentRealization.map (snd M.left.obj M'.left.obj)),
          ← coherentRealization.map_comp]
        exact congrArg (coherentRealization.map · ≫ ψ') (tensorHom_snd _ _)
      have hcone :
          generalConeMor Q.hom.hom (M'.hom.hom ≫ p') (exteriorProductLabel φ φ') φ'
            (snd _ _) (SimplicialCategoryProduct.π₂ B B') wQ2 ≫
          (coherentRelativeConeSourceChange p' φ' M'.hom.hom).hom =
          generalConeMor Q.hom.hom P.hom.hom (exteriorProductLabel φ φ')
            (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ ≫
          generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel ψ ψ') ψ'
            (snd _ _) (SimplicialCategoryProduct.π₂ B B') wP2 := by
        apply pushout.hom_ext
        · change (coneFree Q.hom.hom (exteriorProductLabel φ φ') ≫
              generalConeMor Q.hom.hom (M'.hom.hom ≫ p') (exteriorProductLabel φ φ') φ'
                (snd _ _) (SimplicialCategoryProduct.π₂ B B') wQ2) ≫
              (coherentRelativeConeSourceChange p' φ' M'.hom.hom).hom =
            (coneFree Q.hom.hom (exteriorProductLabel φ φ') ≫
              generalConeMor Q.hom.hom P.hom.hom (exteriorProductLabel φ φ')
                (exteriorProductLabel ψ ψ') (𝟙 _) (𝟙 _) wQ) ≫
              generalConeMor P.hom.hom M'.hom.hom (exteriorProductLabel ψ ψ') ψ'
                (snd _ _) (SimplicialCategoryProduct.π₂ B B') wP2
          rw [generalConeMor_inl, Category.assoc, coherentRelativeConeSourceChange_inl,
            generalConeMor_inl, Category.assoc, generalConeMor_inl]
          have hid : coherentRealization.map
              (simplicialJoinBifunctor.map (𝟙 Q.left.obj ×ₘ 𝟙 (Δ[0] : SSet.{u}))) =
              𝟙 (coherentRealization.obj (simplicialJoin Q.left.obj (Δ[0] : SSet.{u}))) := by
            change coherentRealization.map (simplicialJoinBifunctor.map (𝟙 _)) = _
            rw [simplicialJoinBifunctor.map_id, coherentRealization.map_id]
          rw [hid, Category.id_comp]
          rfl
        · rw [← Category.assoc, generalConeMor_base, Category.assoc,
            coherentRelativeConeSourceChange_base, ← Category.assoc, generalConeMor_base,
            Category.id_comp, generalConeMor_base]
      have hl := homMap_comp hcone
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ wQ2))
        (generalConeMor_apex _ _ _ _ _ _ wQ2)
        (congrArg (fun k ↦ k.obj y.2) (coherentRelativeConeSourceChange_base p' φ' M'.hom.hom))
        (coherentRelativeConeSourceChange_apex p' φ' M'.hom.hom)
        (congrArg (fun t ↦ t.obj y) (by
          rw [← Category.assoc, generalConeMor_base, Category.id_comp, generalConeMor_base] :
          coherentRelativeConeBase _ _ ≫ (generalConeMor _ _ _ _ _ _ wQ ≫ generalConeMor _ _ _ _ _ _ wP2) =
            SimplicialCategoryProduct.π₂ B B' ≫ _))
        ((congrArg (generalConeMor _ _ _ _ _ _ wP2).obj (generalConeMor_apex _ _ _ _ _ _ wQ)).trans
          (generalConeMor_apex _ _ _ _ _ _ wP2))
      have hr := homMap_comp rfl
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ wQ))
        (generalConeMor_apex _ _ _ _ _ _ wQ)
        (congrArg (fun t ↦ t.obj y) (generalConeMor_base _ _ _ _ _ _ wP2))
        (generalConeMor_apex _ _ _ _ _ _ wP2)
        (congrArg (fun t ↦ t.obj y) (by
          rw [← Category.assoc, generalConeMor_base, Category.id_comp, generalConeMor_base] :
          coherentRelativeConeBase _ _ ≫ (generalConeMor _ _ _ _ _ _ wQ ≫ generalConeMor _ _ _ _ _ _ wP2) =
            SimplicialCategoryProduct.π₂ B B' ≫ _))
        ((congrArg (generalConeMor _ _ _ _ _ _ wP2).obj (generalConeMor_apex _ _ _ _ _ _ wQ)).trans
          (generalConeMor_apex _ _ _ _ _ _ wP2))
      exact hl.trans hr.symm
  have hcomp_x := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x) hsq
  rw [MarkedSimplicialPresheafDiagram.component_comp,
    MarkedSimplicialPresheafDiagram.component_comp] at hcomp_x
  have : IsIso (MarkedSimplicialPresheafDiagram.component eL.hom x) :=
    ⟨⟨MarkedSimplicialPresheafDiagram.component eL.inv x,
      by rw [← MarkedSimplicialPresheafDiagram.component_comp, eL.hom_inv_id,
        MarkedSimplicialPresheafDiagram.component_id],
      by rw [← MarkedSimplicialPresheafDiagram.component_comp, eL.inv_hom_id,
        MarkedSimplicialPresheafDiagram.component_id]⟩⟩
  have : IsIso (MarkedSimplicialPresheafDiagram.component eR.hom x) :=
    ⟨⟨MarkedSimplicialPresheafDiagram.component eR.inv x,
      by rw [← MarkedSimplicialPresheafDiagram.component_comp, eR.hom_inv_id,
        MarkedSimplicialPresheafDiagram.component_id],
      by rw [← MarkedSimplicialPresheafDiagram.component_comp, eR.inv_hom_id,
        MarkedSimplicialPresheafDiagram.component_id]⟩⟩
  constructor
  · intro h
    apply MarkedSSet.absoluteCartesianEquivalences.of_precomp
      (MarkedSimplicialPresheafDiagram.component eL.hom x) _
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
    rw [← hcomp_x]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ h
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
  · intro h
    apply MarkedSSet.absoluteCartesianEquivalences.of_postcomp _
      (MarkedSimplicialPresheafDiagram.component eR.hom x)
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _)
    rw [hcomp_x]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
      (MarkedSSet.absoluteCartesianEquivalences.of_isIso _) h

end PointCases

end

end HigherToposTheory
