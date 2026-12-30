module

public import HigherToposTheory.Chapter3.MarkedDiagramProjectiveModel
public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter1.GeometricKanLifting
import all HigherToposTheory.Chapter1.EnrichedDiagramModels

/-!
# Sharp simplicial enrichment and Quillen tensors on marked diagrams

For any small simplicial category `B`, `MarkedSimplicialPresheafDiagram B` carries the
sharp simplicial enrichment whose Hom simplicial set `diagramSharpMap F G` is the
enriched end `EnrichedFunctorCategory.diagramEnrichedHom (toEnrichedFunctor F) (toEnrichedFunctor G)`.
Maps `K ⟶ diagramSharpMap F G` correspond naturally to diagram morphisms
`sharpDiagramTensor K F ⟶ G` and to `F ⟶ sharpDiagramCotensor K G`.

Using the projective model structure
(`MarkedSimplicialPresheafDiagram.exists_projectiveModelCategory`, from
`MarkedProjectiveEnrichedModel`) and the
pushout-product compatibility of `MarkedSSet` (`sharpEnrichedTensors_isModelCompatible`),
this equips `MarkedSimplicialPresheafDiagram B` with `EnrichedModelTensors SSet.{u}`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.CartesianMonoidalCategory
  CategoryTheory.MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [-instance] SimplicialObject.instEnrichedCategorySSet
  Enriched.Functor.instEnrichedCategoryFunctorType

variable {B : SmallSimplicialCategory.{u}}

private theorem id_hom_eq (F : MarkedSimplicialPresheafDiagram B) :
    Hom.hom (𝟙 F) = 𝟙 F.diagram := rfl

private theorem comp_hom_eq {F G H : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (b : G ⟶ H) :
    Hom.hom (a ≫ b) = a.hom ≫ b.hom := rfl

private theorem sharpDiagramTensor_action_eq (K : SSet.{u})
    (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    (sharpDiagramTensor K F).diagram.presheaf.action x y =
      lift (snd _ _ ≫ fst K (F.value y).obj)
        (lift (fst _ _) (snd _ _ ≫ snd K (F.value y).obj) ≫ F.diagram.presheaf.action x y) := by
  change (β_ _ _).hom ≫ uncurry (curry _) = _
  rw [uncurry_curry]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, ⟨k, v⟩⟩
  rfl

/-- Unit isomorphism `sharpDiagramTensor (𝟙_ SSet) F ≅ F`. -/
@[expose] def sharpDiagramTensorUnitIso (B : SmallSimplicialCategory.{u}) :
    (sharpDiagramTensorBifunctor B).flip.obj (𝟙_ SSet.{u}) ≅ 𝟭 (MarkedSimplicialPresheafDiagram B) :=
  NatIso.ofComponents (fun F ↦
    { hom :=
        { hom := SimplicialPresheaf.Transformation.ofAction
            (fun x ↦ snd (𝟙_ SSet.{u}) (F.value x).obj) (fun x y ↦ by
              change (sharpDiagramTensor (𝟙_ SSet.{u}) F).diagram.presheaf.action x y ≫
                snd (𝟙_ SSet.{u}) (F.value x).obj = _
              rw [sharpDiagramTensor_action_eq]
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, ⟨⟨⟩, v⟩⟩
              rfl)
          map_mem := fun x e he ↦ by
            change e ≫ SimplicialPresheaf.Transformation.mapValue
              (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
            rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
            exact he }
      inv :=
        { hom := SimplicialPresheaf.Transformation.ofAction
            (fun x ↦ lift (isTerminalTensorUnit.from (F.value x).obj) (𝟙 (F.value x).obj))
            (fun x y ↦ by
              change F.diagram.presheaf.action x y ≫ _ =
                _ ≫ (sharpDiagramTensor (𝟙_ SSet.{u}) F).diagram.presheaf.action x y
              rw [sharpDiagramTensor_action_eq]
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, v⟩
              rfl)
          map_mem := fun x e he ↦ by
            change (e ≫ SimplicialPresheaf.Transformation.mapValue
                (SimplicialPresheaf.Transformation.ofAction
                  (P := F.diagram.presheaf)
                  (Q := (sharpDiagramTensor (𝟙_ SSet.{u}) F).diagram.presheaf) _ _) x) ≫
              snd (𝟙_ SSet.{u}) (F.value x).obj ∈ F.marked x
            rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.assoc, lift_snd]
            exact (Category.comp_id e).symm ▸ he }
      hom_inv_id := by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        rw [comp_hom_eq, id_hom_eq, SimplicialPresheafDiagram.component_comp,
          SimplicialPresheafDiagram.component_id]
        simp only [SimplicialPresheafDiagram.component,
          SimplicialPresheaf.Transformation.mapValue_ofAction]
        apply CartesianMonoidalCategory.hom_ext
        · exact isTerminalTensorUnit.hom_ext _ _
        · rw [Category.assoc, lift_snd]
          exact Category.comp_id _
      inv_hom_id := by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        rw [comp_hom_eq, id_hom_eq, SimplicialPresheafDiagram.component_comp,
          SimplicialPresheafDiagram.component_id]
        simp only [SimplicialPresheafDiagram.component,
          SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact lift_snd _ _ })
    (fun {F G} a ↦ by
      apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
      rw [comp_hom_eq, comp_hom_eq, SimplicialPresheafDiagram.component_comp,
        SimplicialPresheafDiagram.component_comp]
      have hL : SimplicialPresheaf.Transformation.mapValue (sharpDiagramTensorMap (𝟙 (𝟙_ SSet.{u})) a).hom x =
          𝟙 (𝟙_ SSet.{u}) ⊗ₘ (component a x).hom := by
        rw [← SimplicialPresheafDiagram.component, ← component_hom, sharpDiagramTensorMap_component]
      simp only [SimplicialPresheafDiagram.component,
        SimplicialPresheaf.Transformation.mapValue_ofAction]
      change SimplicialPresheaf.Transformation.mapValue (sharpDiagramTensorMap (𝟙 (𝟙_ SSet.{u})) a).hom x ≫
          snd (𝟙_ SSet.{u}) (G.value x).obj =
        snd (𝟙_ SSet.{u}) (F.value x).obj ≫ SimplicialPresheaf.Transformation.mapValue a.hom x
      rw [hL, ← SimplicialPresheafDiagram.component, ← component_hom, tensorHom_snd])

section SharpDiagramEnrichment

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment

/-- The sharp simplicial mapping space between marked enriched diagrams, given by
the enriched end of component sharp mapping spaces. -/
@[expose] def diagramSharpMap (F G : MarkedSimplicialPresheafDiagram B) : SSet.{u} :=
  EnrichedFunctorCategory.diagramEnrichedHom (toEnrichedFunctor F) (toEnrichedFunctor G)

/-- Projection from the diagram sharp mapping space to the component sharp mapping space at `x`. -/
def diagramSharpMapProj (F G : MarkedSimplicialPresheafDiagram B) (x : B) :
    diagramSharpMap F G ⟶ (MarkedSSet.sharpMap (F.value x) (G.value x) : SSet.{u}) :=
  EnrichedFunctorCategory.diagramEnrichedHomProjection (toEnrichedFunctor F) (toEnrichedFunctor G)
    (op x)

theorem diagramSharpMap_hom_ext {K : SSet.{u}} {F G : MarkedSimplicialPresheafDiagram B}
    {f g : K ⟶ diagramSharpMap F G}
    (h : ∀ x : B, f ≫ diagramSharpMapProj F G x = g ≫ diagramSharpMapProj F G x) :
    f = g := by
  apply (EnrichedFunctorCategory.diagramEnrichedHomEquiv
    (toEnrichedFunctor F) (toEnrichedFunctor G) K).injective
  apply GradedNatTrans.ext
  funext x
  cases x with
  | op x =>
    rw [EnrichedFunctorCategory.diagramEnrichedHomEquiv_app,
      EnrichedFunctorCategory.diagramEnrichedHomEquiv_app]
    exact h x

private theorem diagramSharpMap_symm_proj {K : SSet.{u}} {F G : MarkedSimplicialPresheafDiagram B}
    (η : GradedNatTrans ((Center.ofBraided SSet.{u}).obj K)
      (toEnrichedFunctor F) (toEnrichedFunctor G)) (x : B) :
    (EnrichedFunctorCategory.diagramEnrichedHomEquiv
      (toEnrichedFunctor F) (toEnrichedFunctor G) K).symm η ≫ diagramSharpMapProj F G x =
      η.app (op x) := by
  have h := EnrichedFunctorCategory.diagramEnrichedHomEquiv_app
    (toEnrichedFunctor F) (toEnrichedFunctor G)
    ((EnrichedFunctorCategory.diagramEnrichedHomEquiv
      (toEnrichedFunctor F) (toEnrichedFunctor G) K).symm η) (op x)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Transposition between simplicial maps `K ⟶ diagramSharpMap F G` and diagram morphisms
`sharpDiagramTensor K F ⟶ G`. -/
def diagramSharpMapHomEquiv (F G : MarkedSimplicialPresheafDiagram B) (K : SSet.{u}) :
    (K ⟶ diagramSharpMap F G) ≃ (sharpDiagramTensor K F ⟶ G) where
  toFun f :=
    let comp (x : B) : MarkedSSet.sharp.obj K ⊗ F.value x ⟶ G.value x :=
      (β_ (MarkedSSet.sharp.obj K) (F.value x)).hom ≫
        MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K (f ≫ diagramSharpMapProj F G x)
    { hom := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (comp x).hom) (fun x y ↦ by
        have hnat := (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor F)
          (toEnrichedFunctor G) K f).naturality (op y) (op x)
        rw [EnrichedFunctorCategory.diagramEnrichedHomEquiv_app,
          EnrichedFunctorCategory.diagramEnrichedHomEquiv_app] at hnat
        have h := congrArg (· ≫ MarkedSSet.sharpMapIncl (F.value y) (G.value x)) hnat
        dsimp only [toEnrichedFunctor] at h
        change (β_ K (x ⟶[SSet.{u}] y)).hom ≫
            (((toEnrichedFunctor F).map (op y) (op x) ⊗ₘ (f ≫ diagramSharpMapProj F G x)) ≫
              (eComp SSet.{u} (F.value y) (F.value x) (G.value x) ≫
                MarkedSSet.sharpMapIncl (F.value y) (G.value x))) =
          (((f ≫ diagramSharpMapProj F G y) ⊗ₘ (toEnrichedFunctor G).map (op y) (op x)) ≫
              (eComp SSet.{u} (F.value y) (G.value y) (G.value x) ≫
                MarkedSSet.sharpMapIncl (F.value y) (G.value x))) at h
        rw [MarkedSSet.sharpMap_eComp_incl, MarkedSSet.sharpMap_eComp_incl,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
          toEnrichedFunctor_map_incl, toEnrichedFunctor_map_incl] at h
        have hu := congrArg uncurry h
        rw [sharpDiagramTensor_action_eq]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, ⟨k, v⟩⟩
        have hd := ConcreteCategory.congr_hom (NatTrans.congr_app hu d)
          (show ((F.value y).obj ⊗ K ⊗ (x ⟶[SSet.{u}] y)).obj d from (v, (k, m)))
        simp only [MonoidalClosed.comp_eq, uncurry_natural_left] at hd
        exact hd)
      map_mem := fun x e he ↦ by
        change e ≫ SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact (comp x).map_mem ⟨trivial, he⟩ }
  invFun a :=
    (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor F)
      (toEnrichedFunctor G) K).symm
      ⟨fun x ↦ (MarkedSSet.sharpMapHomEquiv (F.value x.unop) (G.value x.unop) K).symm
          ((β_ (F.value x.unop) (MarkedSSet.sharp.obj K)).hom ≫
            (sharpDiagramTensorValueIso K F x.unop).inv ≫ component a x.unop),
        fun x y ↦ by
          have : Mono (MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop)) := inferInstance
          apply (cancel_mono (MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop))).1
          change (β_ K (x ⟶[SSet.{u}] y)).hom ≫
              (((toEnrichedFunctor F).map x y ⊗ₘ _) ≫
                (eComp SSet.{u} (F.value x.unop) (F.value y.unop) (G.value y.unop) ≫
                  MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop))) =
            ((_ ⊗ₘ (toEnrichedFunctor G).map x y) ≫
                (eComp SSet.{u} (F.value x.unop) (G.value x.unop) (G.value y.unop) ≫
                  MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop)))
          rw [MarkedSSet.sharpMap_eComp_incl, MarkedSSet.sharpMap_eComp_incl,
            tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
            toEnrichedFunctor_map_incl, toEnrichedFunctor_map_incl,
            MarkedSSet.sharpMapHomEquiv_symm_incl, MarkedSSet.sharpMapHomEquiv_symm_incl]
          apply uncurry_injective
          simp only [MonoidalClosed.comp_eq, uncurry_natural_left, uncurry_curry]
          have hg (z : B) : ((β_ (F.value z) (MarkedSSet.sharp.obj K)).hom ≫
              (sharpDiagramTensorValueIso K F z).inv ≫ component a z).hom =
            (β_ (F.value z).obj K).hom ≫ SimplicialPresheaf.Transformation.mapValue a.hom z := by
            rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, component_hom]
            exact congrArg ((β_ (F.value z).obj K).hom ≫ ·) (Category.id_comp _)
          rw [hg y.unop, hg x.unop]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, ⟨k, m⟩⟩
          have hact := sharpDiagramTensor_action_eq K F y.unop x.unop
          have hnat := SimplicialPresheaf.Transformation.action_naturality
            (F := (sharpDiagramTensor K F).diagram.presheaf) (G := G.diagram.presheaf)
            a.hom y.unop x.unop
          rw [hact] at hnat
          have hnatd := ConcreteCategory.congr_hom (NatTrans.congr_app hnat d)
            (show ((y.unop ⟶[SSet.{u}] x.unop) ⊗ K ⊗ (F.value x.unop).obj).obj d from (m, (k, v)))
          have heval {A C Y : SSet.{u}} (g : A ⊗ C ⟶ Y) (a' : A.obj d) (c' : C.obj d) :
              ((ihom.ev A).app Y).app d (a', (curry g).app d c') = g.app d (a', c') := by
            let p : (A ⊗ C).obj d := (a', c')
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y g) d) p
          let gL : (F.value y.unop).obj ⊗ K ⟶ (G.value y.unop).obj :=
            (β_ (F.value y.unop).obj K).hom ≫ SimplicialPresheaf.Transformation.mapValue a.hom y.unop
          let gR : (F.value x.unop).obj ⊗ K ⟶ (G.value x.unop).obj :=
            (β_ (F.value x.unop).obj K).hom ≫ SimplicialPresheaf.Transformation.mapValue a.hom x.unop
          change ((ihom.ev (F.value y.unop).obj).app (G.value y.unop).obj).app d
              (((ihom.ev (F.value x.unop).obj).app (F.value y.unop).obj).app d
                  (v, (F.diagram.presheaf.map x y).app d m),
                (curry gL).app d k) =
            ((ihom.ev (G.value x.unop).obj).app (G.value y.unop).obj).app d
              (((ihom.ev (F.value x.unop).obj).app (G.value x.unop).obj).app d
                  (v, (curry gR).app d k),
                (G.diagram.presheaf.map x y).app d m)
          rw [heval gL, heval gR]
          exact hnatd⟩
  left_inv f := by
    apply diagramSharpMap_hom_ext; intro x
    rw [diagramSharpMap_symm_proj]
    apply (MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K).injective
    rw [Equiv.apply_symm_apply]
    apply MarkedSSet.hom_ext
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, component_hom]
    simp only [SimplicialPresheafDiagram.component,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    change (β_ (F.value x).obj K).hom ≫ 𝟙 _ ≫ (β_ K (F.value x).obj).hom ≫ _ = _
    rw [Category.id_comp, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  right_inv a := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    change SimplicialPresheaf.Transformation.mapValue
        (SimplicialPresheaf.Transformation.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    dsimp only
    rw [diagramSharpMap_symm_proj,
      Equiv.apply_symm_apply, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp, MarkedSSet.comp_hom, component_hom]
    exact Category.id_comp _

theorem diagramSharpMapHomEquiv_component {F G : MarkedSimplicialPresheafDiagram B} {K : SSet.{u}}
    (f : K ⟶ diagramSharpMap F G) (x : B) :
    (component (diagramSharpMapHomEquiv F G K f) x).hom =
      (β_ K (F.value x).obj).hom ≫
        (MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K
          (f ≫ diagramSharpMapProj F G x)).hom := by
  rw [component_hom]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

theorem diagramSharpMapHomEquiv_symm_proj {F G : MarkedSimplicialPresheafDiagram B} {K : SSet.{u}}
    (a : sharpDiagramTensor K F ⟶ G) (x : B) :
    (diagramSharpMapHomEquiv F G K).symm a ≫ diagramSharpMapProj F G x =
      (MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K).symm
        ((β_ (F.value x) (MarkedSSet.sharp.obj K)).hom ≫
          (sharpDiagramTensorValueIso K F x).inv ≫ component a x) :=
  diagramSharpMap_symm_proj _ x

private def diagramSharpMapId (F : MarkedSimplicialPresheafDiagram B) :
    𝟙_ SSet.{u} ⟶ diagramSharpMap F F :=
  (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor F) (toEnrichedFunctor F)
    (𝟙_ SSet.{u})).symm
    ⟨fun x ↦ eId SSet.{u} (F.value x.unop), fun x y ↦ by
      have h1 : ((toEnrichedFunctor F).map x y ⊗ₘ eId SSet.{u} (F.value y.unop)) ≫
          eComp SSet.{u} (F.value x.unop) (F.value y.unop) (F.value y.unop) =
          (ρ_ _).hom ≫ (toEnrichedFunctor F).map x y := by
        rw [tensorHom_def, Category.assoc]
        have hc : (F.value x.unop ⟶[SSet.{u}] F.value y.unop) ◁ eId SSet.{u} (F.value y.unop) ≫
            eComp SSet.{u} (F.value x.unop) (F.value y.unop) (F.value y.unop) =
            (ρ_ (F.value x.unop ⟶[SSet.{u}] F.value y.unop)).hom := by
          have h := e_comp_id SSet.{u} (F.value x.unop) (F.value y.unop)
          exact ((Iso.inv_comp_eq _).1 h).trans (Category.comp_id _)
        change ((toEnrichedFunctor F).map x y ▷ _) ≫
            ((F.value x.unop ⟶[SSet.{u}] F.value y.unop) ◁ eId SSet.{u} (F.value y.unop) ≫
              eComp SSet.{u} (F.value x.unop) (F.value y.unop) (F.value y.unop)) = _
        rw [hc, rightUnitor_naturality]
      have h2 : (eId SSet.{u} (F.value x.unop) ⊗ₘ (toEnrichedFunctor F).map x y) ≫
          eComp SSet.{u} (F.value x.unop) (F.value x.unop) (F.value y.unop) =
          (λ_ _).hom ≫ (toEnrichedFunctor F).map x y := by
        rw [tensorHom_def', Category.assoc]
        have hc : eId SSet.{u} (F.value x.unop) ▷ (F.value x.unop ⟶[SSet.{u}] F.value y.unop) ≫
            eComp SSet.{u} (F.value x.unop) (F.value x.unop) (F.value y.unop) =
            (λ_ (F.value x.unop ⟶[SSet.{u}] F.value y.unop)).hom := by
          have h := e_id_comp SSet.{u} (F.value x.unop) (F.value y.unop)
          exact ((Iso.inv_comp_eq _).1 h).trans (Category.comp_id _)
        change (_ ◁ (toEnrichedFunctor F).map x y) ≫
            (eId SSet.{u} (F.value x.unop) ▷ (F.value x.unop ⟶[SSet.{u}] F.value y.unop) ≫
              eComp SSet.{u} (F.value x.unop) (F.value x.unop) (F.value y.unop)) = _
        rw [hc, leftUnitor_naturality]
      change (β_ (𝟙_ SSet.{u}) (x ⟶[SSet.{u}] y)).hom ≫
          ((toEnrichedFunctor F).map x y ⊗ₘ eId SSet.{u} (F.value y.unop)) ≫
            eComp SSet.{u} (F.value x.unop) (F.value y.unop) (F.value y.unop) =
        (eId SSet.{u} (F.value x.unop) ⊗ₘ (toEnrichedFunctor F).map x y) ≫
          eComp SSet.{u} (F.value x.unop) (F.value x.unop) (F.value y.unop)
      rw [h1, h2, ← Category.assoc]
      congr 1⟩

private theorem diagramSharpMapId_proj (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    diagramSharpMapId F ≫ diagramSharpMapProj F F x = eId SSet.{u} (F.value x) :=
  diagramSharpMap_symm_proj _ x

private theorem eComp_lift_assoc {P : SSet.{u}} {W X Y Z : MarkedSSet.{u}}
    (u : P ⟶ (W ⟶[SSet.{u}] X)) (v : P ⟶ (X ⟶[SSet.{u}] Y)) (w : P ⟶ (Y ⟶[SSet.{u}] Z)) :
    lift (lift u v ≫ eComp SSet.{u} W X Y) w ≫ eComp SSet.{u} W Y Z =
      lift u (lift v w ≫ eComp SSet.{u} X Y Z) ≫ eComp SSet.{u} W X Z := by
  have h1 : lift (lift u v ≫ eComp SSet.{u} W X Y) w =
      lift u (lift v w) ≫ (α_ _ _ _).inv ≫ eComp SSet.{u} W X Y ▷ _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, whiskerRight_fst]
      calc lift u v ≫ eComp SSet.{u} W X Y
          = (lift u (lift v w) ≫ (α_ _ _ _).inv ≫ fst _ _) ≫ eComp SSet.{u} W X Y := by
              congr 1
        _ = _ := Category.assoc _ _ _
    · simp
  have h2 : lift u (lift v w ≫ eComp SSet.{u} X Y Z) =
      lift u (lift v w) ≫ _ ◁ eComp SSet.{u} X Y Z := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h1, h2, Category.assoc, Category.assoc, Category.assoc, e_assoc SSet.{u} W X Y Z]

/-- Composition on diagram sharp mapping spaces. -/
def diagramSharpMapComp (F G H : MarkedSimplicialPresheafDiagram B) :
    diagramSharpMap F G ⊗ diagramSharpMap G H ⟶ diagramSharpMap F H :=
  (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor F) (toEnrichedFunctor H)
    (diagramSharpMap F G ⊗ diagramSharpMap G H)).symm
    ⟨fun x ↦ (diagramSharpMapProj F G x.unop ⊗ₘ diagramSharpMapProj G H x.unop) ≫
        eComp SSet.{u} (F.value x.unop) (G.value x.unop) (H.value x.unop),
      fun x y ↦ by
        let pFG (z : Bᵒᵖ) := diagramSharpMapProj F G z.unop
        let pGH (z : Bᵒᵖ) := diagramSharpMapProj G H z.unop
        have hpFG (z : Bᵒᵖ) : (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor F)
            (toEnrichedFunctor G) (diagramSharpMap F G) (𝟙 (diagramSharpMap F G))).app z = pFG z :=
          (EnrichedFunctorCategory.diagramEnrichedHomEquiv_app (toEnrichedFunctor F)
            (toEnrichedFunctor G) (𝟙 (diagramSharpMap F G)) z).trans (Category.id_comp _)
        have hpGH (z : Bᵒᵖ) : (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor G)
            (toEnrichedFunctor H) (diagramSharpMap G H) (𝟙 (diagramSharpMap G H))).app z = pGH z :=
          (EnrichedFunctorCategory.diagramEnrichedHomEquiv_app (toEnrichedFunctor G)
            (toEnrichedFunctor H) (𝟙 (diagramSharpMap G H)) z).trans (Category.id_comp _)
        have hFG := (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor F)
          (toEnrichedFunctor G) (diagramSharpMap F G) (𝟙 (diagramSharpMap F G))).naturality x y
        have hGH := (EnrichedFunctorCategory.diagramEnrichedHomEquiv (toEnrichedFunctor G)
          (toEnrichedFunctor H) (diagramSharpMap G H) (𝟙 (diagramSharpMap G H))).naturality x y
        rw [hpFG x, hpFG y] at hFG
        rw [hpGH x, hpGH y] at hGH
        let P := (diagramSharpMap F G ⊗ diagramSharpMap G H) ⊗ (x ⟶[SSet.{u}] y)
        let a : P ⟶ diagramSharpMap F G := fst _ _ ≫ fst _ _
        let b : P ⟶ diagramSharpMap G H := fst _ _ ≫ snd _ _
        let m : P ⟶ (x ⟶[SSet.{u}] y) := snd _ _
        have h1 : lift (m ≫ (toEnrichedFunctor F).map x y) (a ≫ pFG y) ≫
              eComp SSet.{u} (F.value x.unop) (F.value y.unop) (G.value y.unop) =
            lift (a ≫ pFG x) (m ≫ (toEnrichedFunctor G).map x y) ≫
              eComp SSet.{u} (F.value x.unop) (G.value x.unop) (G.value y.unop) := by
          have hc := congrArg (lift a m ≫ ·) hFG
          dsimp only [Center.ofBraided, Center.ofBraidedObj] at hc
          have hl : (lift a m ≫ (β_ (diagramSharpMap F G) (x ⟶[SSet.{u}] y)).hom) ≫
              ((toEnrichedFunctor F).map x y ⊗ₘ pFG y) =
              lift (m ≫ (toEnrichedFunctor F).map x y) (a ≫ pFG y) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          have hr : lift a m ≫ (pFG x ⊗ₘ (toEnrichedFunctor G).map x y) =
              lift (a ≫ pFG x) (m ≫ (toEnrichedFunctor G).map x y) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at hc
          rwa [hl, hr] at hc
        have h2 : lift (m ≫ (toEnrichedFunctor G).map x y) (b ≫ pGH y) ≫
              eComp SSet.{u} (G.value x.unop) (G.value y.unop) (H.value y.unop) =
            lift (b ≫ pGH x) (m ≫ (toEnrichedFunctor H).map x y) ≫
              eComp SSet.{u} (G.value x.unop) (H.value x.unop) (H.value y.unop) := by
          have hc := congrArg (lift b m ≫ ·) hGH
          dsimp only [Center.ofBraided, Center.ofBraidedObj] at hc
          have hl : (lift b m ≫ (β_ (diagramSharpMap G H) (x ⟶[SSet.{u}] y)).hom) ≫
              ((toEnrichedFunctor G).map x y ⊗ₘ pGH y) =
              lift (m ≫ (toEnrichedFunctor G).map x y) (b ≫ pGH y) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          have hr : lift b m ≫ (pGH x ⊗ₘ (toEnrichedFunctor H).map x y) =
              lift (b ≫ pGH x) (m ≫ (toEnrichedFunctor H).map x y) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc] at hc
          rwa [hl, hr] at hc
        have hL : (β_ (diagramSharpMap F G ⊗ diagramSharpMap G H) (x ⟶[SSet.{u}] y)).hom ≫
              ((toEnrichedFunctor F).map x y ⊗ₘ
                ((pFG y ⊗ₘ pGH y) ≫ eComp SSet.{u} (F.value y.unop) (G.value y.unop) (H.value y.unop))) =
            lift (m ≫ (toEnrichedFunctor F).map x y)
              (lift (a ≫ pFG y) (b ≫ pGH y) ≫
                eComp SSet.{u} (F.value y.unop) (G.value y.unop) (H.value y.unop)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [m]
          · simp only [Category.assoc, tensorHom_snd, braiding_hom_snd_assoc, lift_snd]
            rw [← Category.assoc]
            congr 1
        have hR : (((pFG x ⊗ₘ pGH x) ≫ eComp SSet.{u} (F.value x.unop) (G.value x.unop) (H.value x.unop)) ⊗ₘ
                (toEnrichedFunctor H).map x y) =
            lift (lift (a ≫ pFG x) (b ≫ pGH x) ≫
                eComp SSet.{u} (F.value x.unop) (G.value x.unop) (H.value x.unop))
              (m ≫ (toEnrichedFunctor H).map x y) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [tensorHom_fst, lift_fst, ← Category.assoc]
            congr 1
          · simp [m]
        dsimp only [Center.ofBraided, Center.ofBraidedObj, toEnrichedFunctor]
        rw [← Category.assoc]
        change ((β_ _ _).hom ≫ ((toEnrichedFunctor F).map x y ⊗ₘ _)) ≫ _ =
          (_ ⊗ₘ (toEnrichedFunctor H).map x y) ≫ _
        rw [hL, hR]
        change lift (m ≫ (toEnrichedFunctor F).map x y)
              (lift (a ≫ pFG y) (b ≫ pGH y) ≫
                eComp SSet.{u} (F.value y.unop) (G.value y.unop) (H.value y.unop)) ≫
              eComp SSet.{u} (F.value x.unop) (F.value y.unop) (H.value y.unop) =
            lift (lift (a ≫ pFG x) (b ≫ pGH x) ≫
                eComp SSet.{u} (F.value x.unop) (G.value x.unop) (H.value x.unop))
              (m ≫ (toEnrichedFunctor H).map x y) ≫
              eComp SSet.{u} (F.value x.unop) (H.value x.unop) (H.value y.unop)
        exact (eComp_lift_assoc (W := F.value x.unop) (X := F.value y.unop)
            (Y := G.value y.unop) (Z := H.value y.unop)
            (m ≫ (toEnrichedFunctor F).map x y) (a ≫ pFG y) (b ≫ pGH y)).symm.trans
          ((congrArg (fun k ↦ lift k (b ≫ pGH y) ≫
              eComp SSet.{u} (F.value x.unop) (G.value y.unop) (H.value y.unop)) h1).trans
            ((eComp_lift_assoc (W := F.value x.unop) (X := G.value x.unop)
                (Y := G.value y.unop) (Z := H.value y.unop)
                (a ≫ pFG x) (m ≫ (toEnrichedFunctor G).map x y) (b ≫ pGH y)).trans
              ((congrArg (fun k ↦ lift (a ≫ pFG x) k ≫
                  eComp SSet.{u} (F.value x.unop) (G.value x.unop) (H.value y.unop)) h2).trans
                (eComp_lift_assoc (W := F.value x.unop) (X := G.value x.unop)
                  (Y := H.value x.unop) (Z := H.value y.unop)
                  (a ≫ pFG x) (b ≫ pGH x) (m ≫ (toEnrichedFunctor H).map x y)).symm)))⟩

theorem diagramSharpMapComp_proj (F G H : MarkedSimplicialPresheafDiagram B) (x : B) :
    diagramSharpMapComp F G H ≫ diagramSharpMapProj F H x =
      (diagramSharpMapProj F G x ⊗ₘ diagramSharpMapProj G H x) ≫
        eComp SSet.{u} (F.value x) (G.value x) (H.value x) :=
  diagramSharpMap_symm_proj _ x

/-- Sharp simplicial enrichment on `MarkedSimplicialPresheafDiagram B`. -/
@[instance_reducible] def sharpDiagramEnrichedCategory (B : SmallSimplicialCategory.{u}) :
    EnrichedCategory SSet.{u} (MarkedSimplicialPresheafDiagram B) where
  Hom := diagramSharpMap
  id := diagramSharpMapId
  comp := diagramSharpMapComp
  id_comp F G := by
    apply diagramSharpMap_hom_ext; intro x
    rw [Category.assoc, Category.assoc, diagramSharpMapComp_proj, Category.id_comp,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, diagramSharpMapId_proj,
      Category.id_comp]
    have hc : eId SSet.{u} (F.value x) ▷ (F.value x ⟶[SSet.{u}] G.value x) ≫
        eComp SSet.{u} (F.value x) (F.value x) (G.value x) =
        (λ_ (F.value x ⟶[SSet.{u}] G.value x)).hom :=
      ((Iso.inv_comp_eq _).1 (e_id_comp SSet.{u} (F.value x) (G.value x))).trans (Category.comp_id _)
    rw [tensorHom_def', Category.assoc]
    change (λ_ (diagramSharpMap F G)).inv ≫ ((𝟙_ SSet.{u}) ◁ diagramSharpMapProj F G x) ≫
        (eId SSet.{u} (F.value x) ▷ (F.value x ⟶[SSet.{u}] G.value x) ≫
          eComp SSet.{u} (F.value x) (F.value x) (G.value x)) = _
    rw [hc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  comp_id F G := by
    apply diagramSharpMap_hom_ext; intro x
    rw [Category.assoc, Category.assoc, diagramSharpMapComp_proj, Category.id_comp,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, diagramSharpMapId_proj,
      Category.id_comp]
    have hc : (F.value x ⟶[SSet.{u}] G.value x) ◁ eId SSet.{u} (G.value x) ≫
        eComp SSet.{u} (F.value x) (G.value x) (G.value x) =
        (ρ_ (F.value x ⟶[SSet.{u}] G.value x)).hom :=
      ((Iso.inv_comp_eq _).1 (e_comp_id SSet.{u} (F.value x) (G.value x))).trans (Category.comp_id _)
    rw [tensorHom_def, Category.assoc]
    change (ρ_ (diagramSharpMap F G)).inv ≫ (diagramSharpMapProj F G x ▷ (𝟙_ SSet.{u})) ≫
        ((F.value x ⟶[SSet.{u}] G.value x) ◁ eId SSet.{u} (G.value x) ≫
          eComp SSet.{u} (F.value x) (G.value x) (G.value x)) = _
    rw [hc, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  assoc F G H L := by
    apply diagramSharpMap_hom_ext; intro x
    rw [Category.assoc, Category.assoc, diagramSharpMapComp_proj,
      Category.assoc, diagramSharpMapComp_proj]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, diagramSharpMapComp_proj,
      Category.id_comp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, diagramSharpMapComp_proj,
      Category.id_comp]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, ⟨b, c⟩⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (e_assoc SSet.{u} (F.value x) (G.value x) (H.value x) (L.value x)) d)
      (show ((F.value x ⟶[SSet.{u}] G.value x) ⊗ (G.value x ⟶[SSet.{u}] H.value x) ⊗
          (H.value x ⟶[SSet.{u}] L.value x)).obj d from
        ((diagramSharpMapProj F G x).app d a,
          ((diagramSharpMapProj G H x).app d b, (diagramSharpMapProj H L x).app d c)))

/-- Zero-simplices of `diagramSharpMap F G` correspond to morphisms `F ⟶ G`. -/
def diagramSharpMapUnitEquiv (F G : MarkedSimplicialPresheafDiagram B) :
    (F ⟶ G) ≃ (𝟙_ SSet.{u} ⟶ diagramSharpMap F G) where
  toFun a := (diagramSharpMapHomEquiv F G (𝟙_ SSet.{u})).symm
    ((sharpDiagramTensorUnitIso B).hom.app F ≫ a)
  invFun f := (sharpDiagramTensorUnitIso B).inv.app F ≫
    diagramSharpMapHomEquiv F G (𝟙_ SSet.{u}) f
  left_inv a := by
    dsimp only
    rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id_app]
    exact Category.id_comp a
  right_inv f := by
    dsimp only
    rw [← Category.assoc, Iso.hom_inv_id_app]
    change (diagramSharpMapHomEquiv F G (𝟙_ SSet.{u})).symm
      (𝟙 (sharpDiagramTensor (𝟙_ SSet.{u}) F) ≫ diagramSharpMapHomEquiv F G (𝟙_ SSet.{u}) f) = f
    rw [Category.id_comp, Equiv.symm_apply_apply]

theorem diagramSharpMapUnitEquiv_proj {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (x : B) :
    diagramSharpMapUnitEquiv F G a ≫ diagramSharpMapProj F G x =
      eHomEquiv SSet.{u} (component a x) := by
  change (diagramSharpMapHomEquiv F G (𝟙_ SSet.{u})).symm
    ((sharpDiagramTensorUnitIso B).hom.app F ≫ a) ≫ diagramSharpMapProj F G x = _
  rw [diagramSharpMapHomEquiv_symm_proj]
  apply (MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) (𝟙_ SSet.{u})).injective
  rw [Equiv.apply_symm_apply]
  change _ = MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) (𝟙_ SSet.{u})
    ((MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) (𝟙_ SSet.{u})).symm
      (fst (F.value x) _ ≫ component a x))
  rw [Equiv.apply_symm_apply]
  apply MarkedSSet.hom_ext
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom, component_hom, comp_hom_eq,
    SimplicialPresheafDiagram.component_comp]
  have hval : SimplicialPresheafDiagram.component ((sharpDiagramTensorUnitIso B).hom.app F).hom x =
      snd (𝟙_ SSet.{u}) (F.value x).obj :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x
  rw [hval]
  dsimp only [sharpDiagramTensorValueIso]
  change (β_ (F.value x).obj (𝟙_ SSet.{u})).hom ≫ 𝟙 _ ≫
      (snd (𝟙_ SSet.{u}) (F.value x).obj ≫ SimplicialPresheafDiagram.component a.hom x) =
    fst (F.value x).obj (𝟙_ SSet.{u}) ≫ (component a x).hom
  rw [Category.id_comp, ← Category.assoc, braiding_hom_snd, component_hom]

/-- The sharp simplicial ordinary enrichment on `MarkedSimplicialPresheafDiagram B`. -/
@[instance_reducible] def sharpDiagramOrdinaryEnrichment (B : SmallSimplicialCategory.{u}) :
    EnrichedOrdinaryCategory SSet.{u} (MarkedSimplicialPresheafDiagram B) where
  toEnrichedCategory := sharpDiagramEnrichedCategory B
  homEquiv := diagramSharpMapUnitEquiv _ _
  homEquiv_id F := by
    apply diagramSharpMap_hom_ext; intro x
    change diagramSharpMapUnitEquiv F F (𝟙 F) ≫ diagramSharpMapProj F F x =
      diagramSharpMapId F ≫ diagramSharpMapProj F F x
    rw [diagramSharpMapUnitEquiv_proj, diagramSharpMapId_proj]
    have h1 : component (𝟙 F) x = 𝟙 (F.value x) :=
      MarkedSSet.hom_ext (by rw [component_hom, id_hom_eq, SimplicialPresheafDiagram.component_id]; rfl)
    rw [h1, eHomEquiv_id]
  homEquiv_comp {F G H} a b := by
    apply diagramSharpMap_hom_ext; intro x
    change diagramSharpMapUnitEquiv F H (a ≫ b) ≫ diagramSharpMapProj F H x =
      ((λ_ (𝟙_ SSet.{u})).inv ≫
        (diagramSharpMapUnitEquiv F G a ⊗ₘ diagramSharpMapUnitEquiv G H b) ≫
          diagramSharpMapComp F G H) ≫ diagramSharpMapProj F H x
    rw [diagramSharpMapUnitEquiv_proj, Category.assoc, Category.assoc, diagramSharpMapComp_proj,
      tensorHom_comp_tensorHom_assoc, diagramSharpMapUnitEquiv_proj, diagramSharpMapUnitEquiv_proj]
    have h1 : component (a ≫ b) x = component a x ≫ component b x :=
      MarkedSSet.hom_ext (by
        rw [MarkedSSet.comp_hom, component_hom, component_hom, component_hom, comp_hom_eq,
          SimplicialPresheafDiagram.component_comp])
    rw [h1, eHomEquiv_comp]

end SharpDiagramEnrichment

section TensorHomAndCotensor

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment

/-- Sharp tensoring on `MarkedSimplicialPresheafDiagram B` is left adjoint to the
sharp enriched hom functor in the simplicial parameter variable. -/
def sharpDiagramTensorHomAdjunction (F : MarkedSimplicialPresheafDiagram B) :
    @Adjunction SSet.{u} _ (MarkedSimplicialPresheafDiagram B) _
      ((sharpDiagramTensorBifunctor B).obj F)
      (@enrichedHomFunctor SSet.{u} _ _ (MarkedSimplicialPresheafDiagram B) _
        (sharpDiagramOrdinaryEnrichment B) F) := by
  letI := sharpDiagramOrdinaryEnrichment B
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun K G ↦ (diagramSharpMapHomEquiv F G K).symm
      homEquiv_naturality_left_symm := fun {K L G} k f ↦ by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        simp only [Equiv.symm_symm]
        rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp,
          ← component_hom, ← component_hom, ← component_hom]
        change (component (diagramSharpMapHomEquiv F G K (k ≫ f)) x).hom =
          (component (sharpDiagramTensorMap k (𝟙 F)) x).hom ≫
            (component (diagramSharpMapHomEquiv F G L f) x).hom
        rw [diagramSharpMapHomEquiv_component, diagramSharpMapHomEquiv_component,
          sharpDiagramTensorMap_component, component_hom, id_hom_eq,
          SimplicialPresheafDiagram.component_id]
        change (β_ K (F.value x).obj).hom ≫
            (MarkedSSet.sharpMapHomEquiv _ _ _ (k ≫ (f ≫ diagramSharpMapProj F G x))).hom = _
        rw [MarkedSSet.sharpMapHomEquiv_comp, MarkedSSet.comp_hom, ← Category.assoc,
          ← Category.assoc]
        have hbraid : (β_ K (F.value x).obj).hom ≫ (F.value x ◁ MarkedSSet.sharp.map k).hom =
            (k ⊗ₘ 𝟙 (F.value x).obj) ≫ (β_ L (F.value x).obj).hom := by
          rw [tensorHom_id]
          exact (BraidedCategory.braiding_naturality_left k (F.value x).obj).symm
        exact congrArg (· ≫ _) hbraid
      homEquiv_naturality_right := fun {K G H} a b ↦ by
        apply diagramSharpMap_hom_ext; intro x
        change (diagramSharpMapHomEquiv F H K).symm (a ≫ b) ≫ diagramSharpMapProj F H x =
          ((diagramSharpMapHomEquiv F G K).symm a ≫
            ((ρ_ _).inv ≫ _ ◁ diagramSharpMapUnitEquiv G H b ≫ diagramSharpMapComp F G H)) ≫
            diagramSharpMapProj F H x
        rw [diagramSharpMapHomEquiv_symm_proj, Category.assoc, Category.assoc, Category.assoc,
          diagramSharpMapComp_proj, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          diagramSharpMapUnitEquiv_proj, Category.id_comp, tensorHom_def, Category.assoc,
          ← rightUnitor_inv_naturality_assoc, ← Category.assoc, ← Category.assoc,
          diagramSharpMapHomEquiv_symm_proj]
        apply (MarkedSSet.sharpMapHomEquiv (F.value x) (H.value x) K).injective
        rw [Equiv.apply_symm_apply]
        apply MarkedSSet.hom_ext
        rw [MarkedSSet.sharpMapHomEquiv_hom, Category.assoc]
        have he : (((MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K).symm
              ((β_ (F.value x) (MarkedSSet.sharp.obj K)).hom ≫
                (sharpDiagramTensorValueIso K F x).inv ≫ component a x) ≫
            eHomWhiskerLeft SSet.{u} (F.value x) (component b x))) ≫
              MarkedSSet.sharpMapIncl (F.value x) (H.value x) =
            (MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K).symm
              ((β_ (F.value x) (MarkedSSet.sharp.obj K)).hom ≫
                (sharpDiagramTensorValueIso K F x).inv ≫ component a x) ≫
              MarkedSSet.sharpMapIncl (F.value x) (G.value x) ≫
                (ihom (F.value x).obj).map (component b x).hom := by
          rw [Category.assoc, MarkedSSet.sharpMap_eHomWhiskerLeft_incl]
        change _ = uncurry (((MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K).symm _ ≫
            eHomWhiskerLeft SSet.{u} (F.value x) (component b x)) ≫
              MarkedSSet.sharpMapIncl (F.value x) (H.value x))
        rw [he]
        conv_rhs => rw [← Category.assoc, MonoidalClosed.uncurry_natural_right,
          MarkedSSet.sharpMapHomEquiv_symm_incl, uncurry_curry]
        simp only [MarkedSSet.comp_hom, component_hom, comp_hom_eq,
          SimplicialPresheafDiagram.component_comp, Category.assoc] }

/-- Sharp cotensoring action on `(ihom K♯).obj (G.value x)`. -/
def sharpDiagramCotensorAction (K : SSet.{u}) (G : MarkedSimplicialPresheafDiagram B) (x y : B) :
    MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ (ihom (MarkedSSet.sharp.obj K)).obj (G.value y) ⟶
      (ihom (MarkedSSet.sharp.obj K)).obj (G.value x) :=
  curry
    (lift (snd _ _ ≫ fst _ _)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) ≫
      G.action x y)

private theorem sharpDiagramCotensorAction_ev (K : SSet.{u})
    (G : MarkedSimplicialPresheafDiagram B) (x y : B) :
    MarkedSSet.sharp.obj K ◁ sharpDiagramCotensorAction K G x y ≫
        (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x) =
      lift (snd _ _ ≫ fst _ _)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) ≫
        G.action x y :=
  MonoidalClosed.whiskerLeft_curry_ihom_ev_app _ _ _

private theorem marked_ihom_ext {A X Y : MarkedSSet.{u}} {f g : X ⟶ (ihom A).obj Y}
    (h : (A ◁ f ≫ (ihom.ev A).app Y).hom = (A ◁ g ≫ (ihom.ev A).app Y).hom) : f = g :=
  uncurry_injective (MarkedSSet.hom_ext h)

/-- Underlying simplicial presheaf of `sharpDiagramCotensor K G`. -/
@[expose] def sharpDiagramCotensorPresheaf (K : SSet.{u}) (G : MarkedSimplicialPresheafDiagram B) :
    SimplicialPresheaf B :=
  SimplicialPresheaf.ofAction
    (fun x ↦ ((ihom (MarkedSSet.sharp.obj K)).obj (G.value x)).obj)
    (fun x y ↦ (sharpDiagramCotensorAction K G x y).hom)
    (fun x ↦ by
      let Y := (ihom (MarkedSSet.sharp.obj K)).obj (G.value x)
      suffices h : (λ_ Y).inv ≫ MarkedSSet.sharp.map (eId SSet.{u} x) ▷ Y ≫
          sharpDiagramCotensorAction K G x x = 𝟙 Y from congrArg MarkedSSet.Hom.hom h
      apply marked_ihom_ext
      rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        sharpDiagramCotensorAction_ev, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      have hfactor : MarkedSSet.sharp.obj K ◁ (λ_ Y).inv ≫
          MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.map (eId SSet.{u} x) ▷ Y) ≫
          lift (snd (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x) ⊗ Y) ≫
              fst (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x)) Y)
            (lift (fst (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x) ⊗ Y))
              (snd (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x) ⊗ Y) ≫
                snd (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x)) Y) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)) =
          (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x) ≫
            (λ_ (G.value x)).inv ≫ MarkedSSet.sharp.map (eId SSet.{u} x) ▷ G.value x := by
        apply MarkedSSet.hom_ext
        change (K ◁ (λ_ Y.obj).inv) ≫ (K ◁ (eId SSet.{u} x ▷ Y.obj)) ≫
            lift (snd K ((x ⟶[SSet.{u}] x) ⊗ Y.obj) ≫ fst (x ⟶[SSet.{u}] x) Y.obj)
              (lift (fst K ((x ⟶[SSet.{u}] x) ⊗ Y.obj))
                (snd K ((x ⟶[SSet.{u}] x) ⊗ Y.obj) ≫ snd (x ⟶[SSet.{u}] x) Y.obj) ≫
                ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)).hom) =
          ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)).hom ≫
            (λ_ (G.value x).obj).inv ≫ eId SSet.{u} x ▷ (G.value x).obj
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [Functor.id_obj]
          simp only [Category.assoc, lift_fst, whiskerLeft_snd_assoc, whiskerRight_fst]
          have hterm : snd K Y.obj ≫ (λ_ Y.obj).inv ≫ fst (𝟙_ SSet.{u}) Y.obj =
              (((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)).hom ≫
                (λ_ (G.value x).obj).inv) ≫ fst (𝟙_ SSet.{u}) (G.value x).obj :=
            isTerminalTensorUnit.hom_ext _ _
          simpa only [Category.assoc] using congrArg (· ≫ eId SSet.{u} x) hterm
        · dsimp only [Functor.id_obj]
          simp only [Category.assoc, lift_snd, whiskerRight_snd, leftUnitor_inv_snd, Category.comp_id]
          have h1 : (K ◁ (λ_ Y.obj).inv ≫ K ◁ (eId SSet.{u} x ▷ Y.obj)) ≫
              lift (fst K ((x ⟶[SSet.{u}] x) ⊗ Y.obj))
                (snd K ((x ⟶[SSet.{u}] x) ⊗ Y.obj) ≫ snd (x ⟶[SSet.{u}] x) Y.obj) =
              𝟙 (K ⊗ Y.obj) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          simpa only [Category.assoc, Category.id_comp] using
            congrArg (· ≫ ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)).hom) h1
      have hLHS : MarkedSSet.sharp.obj K ◁ (λ_ Y).inv ≫
          MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.map (eId SSet.{u} x) ▷ Y) ≫
          (lift (snd (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x) ⊗ Y) ≫
              fst (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x)) Y)
            (lift (fst (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x) ⊗ Y))
              (snd (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x) ⊗ Y) ≫
                snd (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] x)) Y) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)) ≫
            G.action x x) =
          (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x) ≫
            (λ_ (G.value x)).inv ≫ MarkedSSet.sharp.map (eId SSet.{u} x) ▷ G.value x ≫
              G.action x x := by
        calc _ = (MarkedSSet.sharp.obj K ◁ (λ_ Y).inv ≫
              MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.map (eId SSet.{u} x) ▷ Y) ≫
              lift _ _) ≫ G.action x x := by simp only [Category.assoc]
          _ = ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x) ≫
              (λ_ (G.value x)).inv ≫ MarkedSSet.sharp.map (eId SSet.{u} x) ▷ G.value x) ≫
              G.action x x := congrArg (· ≫ G.action x x) hfactor
          _ = _ := by simp only [Category.assoc]
      rw [hLHS]
      have hid : ((λ_ (G.value x)).inv ≫ MarkedSSet.sharp.map (eId SSet.{u} x) ▷ G.value x ≫
          G.action x x).hom = 𝟙 (G.value x).obj := G.diagram.presheaf.action_id x
      change ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)).hom ≫
          ((λ_ (G.value x)).inv ≫ MarkedSSet.sharp.map (eId SSet.{u} x) ▷ G.value x ≫
            G.action x x).hom = _
      rw [hid]
      exact Category.comp_id _)
    (fun x y z ↦ by
      let Yz := (ihom (MarkedSSet.sharp.obj K)).obj (G.value z)
      let sharpComp : MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗
          MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⟶ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] z) :=
        ⟨eComp SSet.{u} x y z, fun _ ↦ trivial⟩
      suffices h : (α_ _ _ _).inv ≫ sharpComp ▷ Yz ≫ sharpDiagramCotensorAction K G x z =
          (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y)) ◁ sharpDiagramCotensorAction K G y z ≫
            sharpDiagramCotensorAction K G x y from congrArg MarkedSSet.Hom.hom h
      apply marked_ihom_ext
      rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc,
        sharpDiagramCotensorAction_ev, sharpDiagramCotensorAction_ev]
      let E := MarkedSSet.sharp.obj K ⊗
        MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ Yz
      let p : E ⟶ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗
          MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ G.value z :=
        lift (snd _ _ ≫ fst _ _)
          (lift (snd _ _ ≫ snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)))
      have hL : MarkedSSet.sharp.obj K ◁ (α_ _ _ _).inv ≫
          MarkedSSet.sharp.obj K ◁ (sharpComp ▷ Yz) ≫
          lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)) =
          p ≫ (α_ _ _ _).inv ≫ sharpComp ▷ G.value z := by
        apply MarkedSSet.hom_ext
        let pS : K ⊗ (x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z) ⊗ Yz.obj ⟶
            (x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z) ⊗ (G.value z).obj :=
          lift (snd _ _ ≫ fst _ _)
            (lift (snd _ _ ≫ snd _ _ ≫ fst _ _)
              (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
                ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)).hom))
        change (K ◁ (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) Yz.obj).inv) ≫
            (K ◁ (eComp SSet.{u} x y z ▷ Yz.obj)) ≫
            lift (snd _ _ ≫ fst _ _)
              (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)).hom) =
          pS ≫ (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (G.value z).obj).inv ≫
            eComp SSet.{u} x y z ▷ (G.value z).obj
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [Functor.id_obj]
          simp only [pS, Category.assoc, lift_fst, whiskerLeft_snd_assoc, whiskerRight_fst]
          have h1 : snd K ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z) ⊗ Yz.obj) ≫
              (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) Yz.obj).inv ≫
                fst ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) Yz.obj =
            pS ≫ (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (G.value z).obj).inv ≫
                fst ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) (G.value z).obj := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [pS]
          simpa only [Category.assoc] using congrArg (· ≫ eComp SSet.{u} x y z) h1
        · dsimp only [Functor.id_obj]
          simp only [pS, Category.assoc, lift_snd, whiskerRight_snd, associator_inv_snd]
          have h2 : (K ◁ (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) Yz.obj).inv ≫
              K ◁ (eComp SSet.{u} x y z ▷ Yz.obj)) ≫
              lift (fst _ _) (snd _ _ ≫ snd _ _) =
            lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          simpa only [Category.assoc, lift_snd_assoc, lift_snd] using
            congrArg (· ≫ ((ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)).hom) h2
      have hR : MarkedSSet.sharp.obj K ◁
            (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ sharpDiagramCotensorAction K G y z) ≫
          lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) =
          p ≫ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ G.action y z := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [p]; rfl
        · simp only [p, Category.assoc, lift_snd, whiskerLeft_snd]
          let q : E ⟶ MarkedSSet.sharp.obj K ⊗ MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ Yz :=
            lift (fst _ _) (snd _ _ ≫ snd _ _)
          have h1 : MarkedSSet.sharp.obj K ◁
              (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ sharpDiagramCotensorAction K G y z) ≫
              lift (fst _ _) (snd _ _ ≫ snd _ _) =
            q ≫ MarkedSSet.sharp.obj K ◁ sharpDiagramCotensorAction K G y z := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [q, Yz]
          have h2 : q ≫
              lift (snd (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ Yz) ≫
                  fst (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z)) Yz)
                (lift (fst (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ Yz))
                  (snd (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ Yz) ≫
                    snd (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z)) Yz) ≫
                  (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)) =
            lift (snd _ _ ≫ snd _ _ ≫ fst _ _)
              (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) ≫
                (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [q, Yz]
            · simp only [q, Category.assoc, lift_snd]
              have hq : q ≫
                  lift (fst (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ Yz))
                    (snd (MarkedSSet.sharp.obj K) (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z) ⊗ Yz) ≫
                      snd (MarkedSSet.sharp.obj (y ⟶[SSet.{u}] z)) Yz) =
                  lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _) := by
                apply CartesianMonoidalCategory.hom_ext <;> simp [q, Yz]
              simpa only [q, Category.assoc] using
                congrArg (· ≫ (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)) hq
          calc _ = (MarkedSSet.sharp.obj K ◁
                (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ sharpDiagramCotensorAction K G y z) ≫
                lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
                (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y) := by simp only [Category.assoc]
            _ = q ≫ (MarkedSSet.sharp.obj K ◁ sharpDiagramCotensorAction K G y z ≫
                  (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) := by
                rw [h1, Category.assoc]
            _ = (q ≫ lift (snd _ _ ≫ fst _ _)
                  (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                    (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z))) ≫ G.action y z := by
                rw [sharpDiagramCotensorAction_ev, Category.assoc]
            _ = _ := congrArg (· ≫ G.action y z) h2
      have hLHS : MarkedSSet.sharp.obj K ◁ (α_ _ _ _).inv ≫
          MarkedSSet.sharp.obj K ◁ (sharpComp ▷ Yz) ≫
          (lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z)) ≫ G.action x z) =
          p ≫ ((α_ _ _ _).inv ≫ sharpComp ▷ G.value z ≫ G.action x z) := by
        calc _ = (MarkedSSet.sharp.obj K ◁ (α_ _ _ _).inv ≫
              MarkedSSet.sharp.obj K ◁ (sharpComp ▷ Yz) ≫ lift _ _) ≫ G.action x z := by
              simp only [Category.assoc]
          _ = (p ≫ (α_ _ _ _).inv ≫ sharpComp ▷ G.value z) ≫ G.action x z :=
              congrArg (· ≫ G.action x z) hL
          _ = _ := by simp only [Category.assoc]
      have hRHS : MarkedSSet.sharp.obj K ◁
            (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ sharpDiagramCotensorAction K G y z) ≫
          (lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) ≫ G.action x y) =
          p ≫ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ G.action y z ≫ G.action x y) := by
        calc _ = (MarkedSSet.sharp.obj K ◁
              (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ sharpDiagramCotensorAction K G y z) ≫
              lift _ _) ≫ G.action x y := by simp only [Category.assoc]
          _ = (p ≫ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ G.action y z) ≫ G.action x y :=
              congrArg (· ≫ G.action x y) hR
          _ = _ := by simp only [Category.assoc]
      rw [hLHS, hRHS]
      have hcomp : ((α_ _ _ _).inv ≫ sharpComp ▷ G.value z ≫ G.action x z).hom =
          (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ G.action y z ≫ G.action x y).hom :=
        G.diagram.presheaf.action_comp x y z
      change p.hom ≫ ((α_ _ _ _).inv ≫ sharpComp ▷ G.value z ≫ G.action x z).hom =
        p.hom ≫ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ G.action y z ≫ G.action x y).hom
      rw [hcomp])

private theorem sharpDiagramCotensorPresheaf_action (K : SSet.{u})
    (G : MarkedSimplicialPresheafDiagram B) (x y : B) :
    (sharpDiagramCotensorPresheaf K G).action x y =
      (sharpDiagramCotensorAction K G x y).hom :=
  SimplicialPresheaf.ofAction_action _ _ _ _ x y

/-- Sharp cotensoring of a marked diagram by a simplicial set `K`. -/
@[expose] def sharpDiagramCotensor (K : SSet.{u}) (G : MarkedSimplicialPresheafDiagram B) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨sharpDiagramCotensorPresheaf K G⟩
  marked x := ((ihom (MarkedSSet.sharp.obj K)).obj (G.value x)).marked
  const_mem x := ((ihom (MarkedSSet.sharp.obj K)).obj (G.value x)).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq, sharpDiagramCotensorPresheaf_action]
    exact (sharpDiagramCotensorAction K G x y).map_mem ⟨trivial, he⟩

/-- Functoriality of sharp diagram cotensoring in the diagram variable. -/
@[expose] def sharpDiagramCotensorFunctor (B : SmallSimplicialCategory.{u}) (K : SSet.{u}) :
    MarkedSimplicialPresheafDiagram B ⥤ MarkedSimplicialPresheafDiagram B where
  obj G := sharpDiagramCotensor K G
  map {G H} a :=
    { hom := SimplicialPresheaf.Transformation.ofAction
        (fun x ↦ ((ihom (MarkedSSet.sharp.obj K)).map (component a x)).hom)
        (fun x y ↦ by
          change (sharpDiagramCotensorPresheaf K G).action x y ≫ _ =
            _ ◁ _ ≫ (sharpDiagramCotensorPresheaf K H).action x y
          rw [sharpDiagramCotensorPresheaf_action, sharpDiagramCotensorPresheaf_action]
          suffices h : sharpDiagramCotensorAction K G x y ≫
              (ihom (MarkedSSet.sharp.obj K)).map (component a x) =
            MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
              (ihom (MarkedSSet.sharp.obj K)).map (component a y) ≫
              sharpDiagramCotensorAction K H x y from congrArg MarkedSSet.Hom.hom h
          apply marked_ihom_ext
          have hev_nat (z : B) : MarkedSSet.sharp.obj K ◁
              (ihom (MarkedSSet.sharp.obj K)).map (component a z) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (H.value z) =
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value z) ≫ component a z :=
            (ihom.ev (MarkedSSet.sharp.obj K)).naturality (component a z)
          rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
            hev_nat x, ← Category.assoc, sharpDiagramCotensorAction_ev,
            sharpDiagramCotensorAction_ev]
          let p := lift
            (snd (MarkedSSet.sharp.obj K)
                (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ (ihom (MarkedSSet.sharp.obj K)).obj (G.value y)) ≫
              fst (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y)) ((ihom (MarkedSSet.sharp.obj K)).obj (G.value y)))
            (lift
              (fst (MarkedSSet.sharp.obj K)
                (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ (ihom (MarkedSSet.sharp.obj K)).obj (G.value y)))
              (snd (MarkedSSet.sharp.obj K)
                  (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ (ihom (MarkedSSet.sharp.obj K)).obj (G.value y)) ≫
                snd (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y)) ((ihom (MarkedSSet.sharp.obj K)).obj (G.value y))) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y))
          have hR : MarkedSSet.sharp.obj K ◁
              (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
                (ihom (MarkedSSet.sharp.obj K)).map (component a y)) ≫
              lift (snd _ _ ≫ fst _ _)
                (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev (MarkedSSet.sharp.obj K)).app (H.value y)) =
              p ≫ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component a y := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [p]
            · dsimp only [p]
              simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
              have h1 : MarkedSSet.sharp.obj K ◁
                  (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
                    (ihom (MarkedSSet.sharp.obj K)).map (component a y)) ≫
                  lift (fst _ _) (snd _ _ ≫ snd _ _) =
                lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                  MarkedSSet.sharp.obj K ◁ (ihom (MarkedSSet.sharp.obj K)).map (component a y) := by
                apply CartesianMonoidalCategory.hom_ext <;> simp
              rw [← Category.assoc, h1, Category.assoc, hev_nat y, ← Category.assoc]
          have hRHS : (MarkedSSet.sharp.obj K ◁
              (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
                (ihom (MarkedSSet.sharp.obj K)).map (component a y)) ≫
              (lift (snd _ _ ≫ fst _ _)
                (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                  (ihom.ev (MarkedSSet.sharp.obj K)).app (H.value y)) ≫ H.action x y)) =
              p ≫ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component a y ≫ H.action x y := by
            calc _ = (MarkedSSet.sharp.obj K ◁
                  (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
                    (ihom (MarkedSSet.sharp.obj K)).map (component a y)) ≫
                  lift _ _) ≫ H.action x y := by simp only [Category.assoc]
              _ = (p ≫ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component a y) ≫ H.action x y :=
                  congrArg (· ≫ H.action x y) hR
              _ = _ := by simp only [Category.assoc]
          rw [hRHS, Category.assoc]
          have hnat : (G.action x y ≫ component a x).hom =
              (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component a y ≫ H.action x y).hom := by
            rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, action_hom, action_hom]
            change G.diagram.presheaf.action x y ≫ (component a x).hom =
              (x ⟶[SSet.{u}] y) ◁ (component a y).hom ≫ H.diagram.presheaf.action x y
            rw [component_hom, component_hom]
            exact SimplicialPresheaf.Transformation.action_naturality
              (F := G.diagram.presheaf) (G := H.diagram.presheaf) a.hom x y
          change p.hom ≫ (G.action x y ≫ component a x).hom =
            p.hom ≫ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component a y ≫ H.action x y).hom
          rw [hnat])
      map_mem := fun x e he ↦ by
        change e ≫ SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact ((ihom (MarkedSSet.sharp.obj K)).map (component a x)).map_mem he }
  map_id G := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    change SimplicialPresheaf.Transformation.mapValue
        (SimplicialPresheaf.Transformation.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, id_hom_eq,
      SimplicialPresheafDiagram.component_id]
    have h1 : component (𝟙 G) x = 𝟙 (G.value x) :=
      MarkedSSet.hom_ext (by rw [component_hom, id_hom_eq, SimplicialPresheafDiagram.component_id]; rfl)
    rw [h1, CategoryTheory.Functor.map_id]
    rfl
  map_comp {G H L} a b := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp]
    simp only [SimplicialPresheafDiagram.component,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    have h1 : component (a ≫ b) x = component a x ≫ component b x :=
      MarkedSSet.hom_ext (by
        rw [MarkedSSet.comp_hom, component_hom, component_hom, component_hom, comp_hom_eq,
          SimplicialPresheafDiagram.component_comp])
    rw [h1, CategoryTheory.Functor.map_comp]
    rfl

private theorem sharpDiagramCotensorFunctor_map_component {K : SSet.{u}}
    {G H : MarkedSimplicialPresheafDiagram B} (a : G ⟶ H) (x : B) :
    component ((sharpDiagramCotensorFunctor B K).map a) x =
      (ihom (MarkedSSet.sharp.obj K)).map (component a x) :=
  MarkedSSet.hom_ext (by
    rw [component_hom]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x)

private def sharpDiagramTensorCotensorToFun {K : SSet.{u}}
    {F G : MarkedSimplicialPresheafDiagram B}
    (a : sharpDiagramTensor K F ⟶ G) : F ⟶ sharpDiagramCotensor K G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ (curry ((sharpDiagramTensorValueIso K F x).inv ≫ component a x)).hom)
    (fun x y ↦ by
      change F.diagram.presheaf.action x y ≫ _ =
        _ ◁ _ ≫ (sharpDiagramCotensorPresheaf K G).action x y
      rw [sharpDiagramCotensorPresheaf_action]
      suffices h : F.action x y ≫
          curry ((sharpDiagramTensorValueIso K F x).inv ≫ component a x) =
        MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
          curry ((sharpDiagramTensorValueIso K F y).inv ≫ component a y) ≫
          sharpDiagramCotensorAction K G x y from congrArg MarkedSSet.Hom.hom h
      apply marked_ihom_ext
      rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalClosed.whiskerLeft_curry_ihom_ev_app, sharpDiagramCotensorAction_ev]
      let sw : K ⊗ (x ⟶[SSet.{u}] y) ⊗ F.diagram.presheaf.value y ⟶
          (x ⟶[SSet.{u}] y) ⊗ K ⊗ F.diagram.presheaf.value y :=
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
      have hnat := SimplicialPresheaf.Transformation.action_naturality
        (F := (sharpDiagramTensor K F).diagram.presheaf) (G := G.diagram.presheaf)
        a.hom x y
      rw [sharpDiagramTensor_action_eq] at hnat
      have hnat' := congrArg (sw ≫ ·) hnat
      have hL : (MarkedSSet.sharp.obj K ◁ F.action x y ≫
          (sharpDiagramTensorValueIso K F x).inv ≫ component a x).hom =
        sw ≫ (lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ F.diagram.presheaf.action x y) ≫
          SimplicialPresheaf.Transformation.mapValue a.hom x) := by
        rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, component_hom]
        change (K ◁ F.diagram.presheaf.action x y) ≫ 𝟙 _ ≫ _ = _
        rw [Category.id_comp, ← Category.assoc]
        exact congrArg (· ≫ SimplicialPresheaf.Transformation.mapValue a.hom x) (by
          apply CartesianMonoidalCategory.hom_ext
          · simp [sw]
          · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
            rw [← Category.assoc]
            exact congrArg (· ≫ F.diagram.presheaf.action x y)
              (by apply CartesianMonoidalCategory.hom_ext <;> simp [sw]))
      have hR : (MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
            curry ((sharpDiagramTensorValueIso K F y).inv ≫ component a y)) ≫
          lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) ≫
          G.action x y).hom =
        sw ≫ ((x ⟶[SSet.{u}] y) ◁ SimplicialPresheaf.Transformation.mapValue a.hom y ≫
          G.diagram.presheaf.action x y) := by
        have h1 : MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
              curry ((sharpDiagramTensorValueIso K F y).inv ≫ component a y)) ≫
            lift (snd _ _ ≫ fst _ _)
              (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) =
          lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
              (sharpDiagramTensorValueIso K F y).inv ≫ component a y) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, lift_snd]
            have h2 : MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
                  curry ((sharpDiagramTensorValueIso K F y).inv ≫ component a y)) ≫
                lift (fst _ _) (snd _ _ ≫ snd _ _) =
              lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                MarkedSSet.sharp.obj K ◁
                  curry ((sharpDiagramTensorValueIso K F y).inv ≫ component a y) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [← Category.assoc, h2, Category.assoc,
              MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
        rw [← Category.assoc, h1, MarkedSSet.comp_hom, action_hom,
          ← Category.assoc sw]
        change lift (snd K ((x ⟶[SSet.{u}] y) ⊗ F.diagram.presheaf.value y) ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (𝟙 _ ≫ (component a y).hom)) ≫
            G.diagram.presheaf.action x y = _
        rw [Category.id_comp, component_hom]
        exact congrArg (· ≫ G.diagram.presheaf.action x y) (by
          apply CartesianMonoidalCategory.hom_ext (X := x ⟶[SSet.{u}] y)
            (Y := G.diagram.presheaf.value y)
          · exact lift_fst _ _
          · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
            rw [← Category.assoc]
            exact congrArg (· ≫ SimplicialPresheaf.Transformation.mapValue a.hom y)
              (by apply CartesianMonoidalCategory.hom_ext <;> simp [sw]))
      rw [hL, hR]
      exact hnat')
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact (curry ((sharpDiagramTensorValueIso K F x).inv ≫ component a x)).map_mem he

private theorem sharpDiagramTensorCotensorToFun_component {K : SSet.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (a : sharpDiagramTensor K F ⟶ G) (x : B) :
    component (sharpDiagramTensorCotensorToFun a) x =
      curry ((sharpDiagramTensorValueIso K F x).inv ≫ component a x) :=
  MarkedSSet.hom_ext (by
    rw [component_hom]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x)

private def sharpDiagramTensorCotensorInvFun {K : SSet.{u}}
    {F G : MarkedSimplicialPresheafDiagram B}
    (b : F ⟶ sharpDiagramCotensor K G) : sharpDiagramTensor K F ⟶ G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ ((sharpDiagramTensorValueIso K F x).hom ≫ uncurry (component b x)).hom)
    (fun x y ↦ by
      have hnat : F.action x y ≫ component b x =
          MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component b y ≫
            sharpDiagramCotensorAction K G x y := by
        apply MarkedSSet.hom_ext
        rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, action_hom]
        change F.diagram.presheaf.action x y ≫ (component b x).hom =
          (x ⟶[SSet.{u}] y) ◁ (component b y).hom ≫ (sharpDiagramCotensorAction K G x y).hom
        rw [component_hom, component_hom]
        have hnat0 := SimplicialPresheaf.Transformation.action_naturality
          (F := F.diagram.presheaf) (G := (sharpDiagramCotensor K G).diagram.presheaf)
          b.hom x y
        change F.diagram.presheaf.action x y ≫ SimplicialPresheaf.Transformation.mapValue b.hom x =
          (x ⟶[SSet.{u}] y) ◁ SimplicialPresheaf.Transformation.mapValue b.hom y ≫
            (sharpDiagramCotensorPresheaf K G).action x y at hnat0
        rw [sharpDiagramCotensorPresheaf_action] at hnat0
        exact hnat0
      have hu0 := congrArg (fun u ↦ MarkedSSet.sharp.obj K ◁ u ≫
        (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)) hnat
      rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        sharpDiagramCotensorAction_ev] at hu0
      have hu := congrArg MarkedSSet.Hom.hom hu0
      change (sharpDiagramTensor K F).diagram.presheaf.action x y ≫ _ = _
      rw [sharpDiagramTensor_action_eq]
      let sw : (x ⟶[SSet.{u}] y) ⊗ K ⊗ F.diagram.presheaf.value y ⟶
          K ⊗ (x ⟶[SSet.{u}] y) ⊗ F.diagram.presheaf.value y :=
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
      have hu' := congrArg (sw ≫ ·) hu
      have hL : lift (snd _ _ ≫ fst _ _)
          (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ F.diagram.presheaf.action x y) ≫
          ((sharpDiagramTensorValueIso K F x).hom ≫ uncurry (component b x)).hom =
        sw ≫ (MarkedSSet.sharp.obj K ◁ F.action x y ≫
          MarkedSSet.sharp.obj K ◁ component b x ≫
          (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value x)).hom := by
        rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
          ← Category.assoc sw]
        change _ ≫ (𝟙 _ ≫ (uncurry (component b x)).hom) =
          (sw ≫ (K ◁ F.diagram.presheaf.action x y)) ≫ (uncurry (component b x)).hom
        rw [Category.id_comp]
        exact congrArg (· ≫ (uncurry (component b x)).hom) (by
          apply CartesianMonoidalCategory.hom_ext
          · simp [sw]
          · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
            rw [← Category.assoc]
            exact congrArg (· ≫ F.diagram.presheaf.action x y)
              (by apply CartesianMonoidalCategory.hom_ext <;> simp [sw]))
      have hR : (x ⟶[SSet.{u}] y) ◁
          ((sharpDiagramTensorValueIso K F y).hom ≫ uncurry (component b y)).hom ≫
          G.diagram.presheaf.action x y =
        sw ≫ (MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component b y) ≫
          lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
              (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) ≫
          G.action x y).hom := by
        have h1 : MarkedSSet.sharp.obj K ◁ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component b y) ≫
            lift (snd _ _ ≫ fst _ _)
              (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                (ihom.ev (MarkedSSet.sharp.obj K)).app (G.value y)) =
          lift (snd _ _ ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ uncurry (component b y)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [Category.assoc, lift_snd]
            have h2 : MarkedSSet.sharp.obj K ◁
                (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁ component b y) ≫
                lift (fst _ _) (snd _ _ ≫ snd _ _) =
              lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
                MarkedSSet.sharp.obj K ◁ component b y := by
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [← Category.assoc, h2, Category.assoc]
            rfl
        rw [← Category.assoc (MarkedSSet.sharp.obj K ◁ _), h1,
          MarkedSSet.comp_hom _ (G.action x y), action_hom, ← Category.assoc sw]
        change ((x ⟶[SSet.{u}] y) ◁ (𝟙 _ ≫ (uncurry (component b y)).hom)) ≫
            G.diagram.presheaf.action x y =
          (sw ≫ lift (snd K ((x ⟶[SSet.{u}] y) ⊗ F.diagram.presheaf.value y) ≫ fst _ _)
            (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (uncurry (component b y)).hom)) ≫
            G.diagram.presheaf.action x y
        rw [Category.id_comp]
        exact congrArg (· ≫ G.diagram.presheaf.action x y) (by
          apply CartesianMonoidalCategory.hom_ext
          · simp [sw]; rfl
          · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
            rw [← Category.assoc]
            exact congrArg (· ≫ (uncurry (component b y)).hom)
              (by apply CartesianMonoidalCategory.hom_ext <;> (simp [sw]; rfl)))
      exact hL.trans (hu'.trans hR.symm))
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact ((sharpDiagramTensorValueIso K F x).hom ≫ uncurry (component b x)).map_mem he

private theorem sharpDiagramTensorCotensorInvFun_component {K : SSet.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (b : F ⟶ sharpDiagramCotensor K G) (x : B) :
    component (sharpDiagramTensorCotensorInvFun b) x =
      (sharpDiagramTensorValueIso K F x).hom ≫ uncurry (component b x) :=
  MarkedSSet.hom_ext (by
    rw [component_hom]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x)

/-- Sharp tensoring by `K` is left adjoint to sharp cotensoring by `K`. -/
def sharpDiagramTensorCotensorAdjunction (B : SmallSimplicialCategory.{u}) (K : SSet.{u}) :
    (sharpDiagramTensorBifunctor B).flip.obj K ⊣ sharpDiagramCotensorFunctor B K :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G ↦
        { toFun := sharpDiagramTensorCotensorToFun
          invFun := sharpDiagramTensorCotensorInvFun
          left_inv := fun a ↦ by
            apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
            rw [← component_hom, sharpDiagramTensorCotensorInvFun_component,
              sharpDiagramTensorCotensorToFun_component, uncurry_curry,
              ← Category.assoc, Iso.hom_inv_id, Category.id_comp, component_hom]
          right_inv := fun b ↦ by
            apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
            rw [← component_hom, sharpDiagramTensorCotensorToFun_component,
              sharpDiagramTensorCotensorInvFun_component,
              ← Category.assoc, Iso.inv_hom_id, Category.id_comp, curry_uncurry, component_hom] }
      homEquiv_naturality_left_symm := fun {F' F G} f b ↦ by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        change SimplicialPresheafDiagram.component (sharpDiagramTensorCotensorInvFun (f ≫ b)).hom x =
          SimplicialPresheafDiagram.component
            ((((sharpDiagramTensorBifunctor B).flip.obj K).map f) ≫
              sharpDiagramTensorCotensorInvFun b).hom x
        rw [← component_hom, sharpDiagramTensorCotensorInvFun_component,
          comp_hom_eq, SimplicialPresheafDiagram.component_comp,
          ← component_hom, ← component_hom, sharpDiagramTensorCotensorInvFun_component]
        have hcomp : component (f ≫ b) x = component f x ≫ component b x :=
          MarkedSSet.hom_ext (by
            rw [MarkedSSet.comp_hom, component_hom, component_hom, component_hom, comp_hom_eq,
              SimplicialPresheafDiagram.component_comp])
        have ht : component (((sharpDiagramTensorBifunctor B).flip.obj K).map f) x =
            (sharpDiagramTensorValueIso K F' x).hom ≫
              (MarkedSSet.sharp.obj K ◁ component f x) ≫
              (sharpDiagramTensorValueIso K F x).inv :=
          MarkedSSet.hom_ext (by
            rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom]
            change (component (sharpDiagramTensorMap (𝟙 K) f) x).hom = _
            rw [sharpDiagramTensorMap_component]
            change 𝟙 K ⊗ₘ (component f x).hom = 𝟙 _ ≫ (K ◁ (component f x).hom) ≫ 𝟙 _
            simp [id_tensorHom])
        rw [hcomp, ht, MonoidalClosed.uncurry_natural_left]
        simp only [MarkedSSet.comp_hom, Category.assoc]
        rfl
      homEquiv_naturality_right := fun {F G H} a g ↦ by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        change SimplicialPresheafDiagram.component (sharpDiagramTensorCotensorToFun (a ≫ g)).hom x =
          SimplicialPresheafDiagram.component
            (sharpDiagramTensorCotensorToFun a ≫ (sharpDiagramCotensorFunctor B K).map g).hom x
        rw [← component_hom, sharpDiagramTensorCotensorToFun_component,
          comp_hom_eq, SimplicialPresheafDiagram.component_comp,
          ← component_hom, ← component_hom, sharpDiagramTensorCotensorToFun_component,
          sharpDiagramCotensorFunctor_map_component]
        have hcomp : component (a ≫ g) x = component a x ≫ component g x :=
          MarkedSSet.hom_ext (by
            rw [MarkedSSet.comp_hom, component_hom, component_hom, component_hom, comp_hom_eq,
              SimplicialPresheafDiagram.component_comp])
        rw [hcomp, ← Category.assoc, MonoidalClosed.curry_natural_right, MarkedSSet.comp_hom] }

/-- Restriction of sharp diagram cotensors along a simplicial map `j : K ⟶ L`. -/
def sharpDiagramCotensorRestriction {K L : SSet.{u}} (j : K ⟶ L)
    (Y : MarkedSimplicialPresheafDiagram B) :
    sharpDiagramCotensor L Y ⟶ sharpDiagramCotensor K Y where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ ((MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x)).hom)
    (fun x y ↦ by
      change (sharpDiagramCotensorPresheaf L Y).action x y ≫ _ =
        _ ◁ _ ≫ (sharpDiagramCotensorPresheaf K Y).action x y
      rw [sharpDiagramCotensorPresheaf_action, sharpDiagramCotensorPresheaf_action]
      suffices h : sharpDiagramCotensorAction L Y x y ≫
          (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x) =
        MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ◁
          (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value y) ≫
          sharpDiagramCotensorAction K Y x y from congrArg MarkedSSet.Hom.hom h
      apply marked_ihom_ext
      rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        sharpDiagramCotensorAction_ev]
      have hpre (z : B) : (MarkedSSet.sharp.obj K ◁
          (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value z)) ≫
            (ihom.ev (MarkedSSet.sharp.obj K)).app (Y.value z) =
          (MarkedSSet.sharp.map j ▷ _) ≫ (ihom.ev (MarkedSSet.sharp.obj L)).app (Y.value z) :=
        MonoidalClosed.id_tensor_pre_app_comp_ev (MarkedSSet.sharp.map j) (Y.value z)
      have hexch : MarkedSSet.sharp.obj K ◁ sharpDiagramCotensorAction L Y x y ≫
          (MarkedSSet.sharp.map j ▷ ((ihom (MarkedSSet.sharp.obj L)).obj (Y.value x))) =
          (MarkedSSet.sharp.map j ▷ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗
              (ihom (MarkedSSet.sharp.obj L)).obj (Y.value y))) ≫
            MarkedSSet.sharp.obj L ◁ sharpDiagramCotensorAction L Y x y :=
        whisker_exchange (MarkedSSet.sharp.map j) (sharpDiagramCotensorAction L Y x y)
      rw [hpre x, ← Category.assoc, hexch, Category.assoc,
        sharpDiagramCotensorAction_ev L Y x y, ← Category.assoc, ← Category.assoc]
      refine congrArg (fun f ↦ (f ≫ Y.action x y).hom) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, lift_snd]
        let M := MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y)
        let N := (ihom (MarkedSSet.sharp.obj L)).obj (Y.value y)
        have h1 : (MarkedSSet.sharp.map j ▷ (M ⊗ N)) ≫
            lift (fst (MarkedSSet.sharp.obj L) (M ⊗ N))
              (snd (MarkedSSet.sharp.obj L) (M ⊗ N) ≫ snd M N) =
            lift (fst (MarkedSSet.sharp.obj K) (M ⊗ N))
              (snd (MarkedSSet.sharp.obj K) (M ⊗ N) ≫ snd M N) ≫
            (MarkedSSet.sharp.map j ▷ N) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        have h2 : MarkedSSet.sharp.obj K ◁
            (M ◁ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value y)) ≫
            lift (fst (MarkedSSet.sharp.obj K) (M ⊗ (ihom (MarkedSSet.sharp.obj K)).obj (Y.value y)))
              (snd (MarkedSSet.sharp.obj K) (M ⊗ (ihom (MarkedSSet.sharp.obj K)).obj (Y.value y)) ≫
                snd M ((ihom (MarkedSSet.sharp.obj K)).obj (Y.value y))) =
          lift (fst (MarkedSSet.sharp.obj K) (M ⊗ N))
            (snd (MarkedSSet.sharp.obj K) (M ⊗ N) ≫ snd M N) ≫
            MarkedSSet.sharp.obj K ◁ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value y) := by
          apply CartesianMonoidalCategory.hom_ext <;> (simp; rfl)
        rw [← Category.assoc, h1, Category.assoc, ← hpre y, ← Category.assoc, ← h2,
          Category.assoc])
  map_mem := fun x e he ↦ by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact ((MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x)).map_mem he

private theorem sharpDiagramCotensorRestriction_component {K L : SSet.{u}} (j : K ⟶ L)
    (Y : MarkedSimplicialPresheafDiagram B) (x : B) :
    component (sharpDiagramCotensorRestriction j Y) x =
      (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x) :=
  MarkedSSet.hom_ext (by
    rw [component_hom]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x)

private theorem cotensorRestriction_naturality {K L : SSet.{u}} (j : K ⟶ L)
    {X Y : MarkedSimplicialPresheafDiagram B} (p : X ⟶ Y) :
    (sharpDiagramCotensorFunctor B L).map p ≫ sharpDiagramCotensorRestriction j Y =
      sharpDiagramCotensorRestriction j X ≫ (sharpDiagramCotensorFunctor B K).map p := by
  apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro z
  rw [comp_hom_eq, comp_hom_eq, SimplicialPresheafDiagram.component_comp,
    SimplicialPresheafDiagram.component_comp, ← component_hom, ← component_hom,
    ← component_hom, ← component_hom, sharpDiagramCotensorFunctor_map_component,
    sharpDiagramCotensorFunctor_map_component, sharpDiagramCotensorRestriction_component,
    sharpDiagramCotensorRestriction_component]
  exact congrArg MarkedSSet.Hom.hom
    ((MonoidalClosed.pre (MarkedSSet.sharp.map j)).naturality (component p z)).symm

private theorem cotensorComparison_component_rlp
    {K L : SSet.{u}} (j : K ⟶ L) (hj : Mono j)
    {X Y : MarkedSimplicialPresheafDiagram B} (p : X ⟶ Y)
    (hp : ∀ x : B, (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp
      (component p x))
    (htriv : (∀ x : B, MarkedSSet.cofibrations.rlp (component p x)) ∨
      simplicialGeometricWeakEquivalences j) :
    ∀ x : B, MarkedSSet.cofibrations.rlp
      (component (pullback.lift ((sharpDiagramCotensorFunctor B L).map p)
        (sharpDiagramCotensorRestriction j X) (cotensorRestriction_naturality j p)) x) := by
  obtain ⟨A, hC, hW, hF, _, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := A
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  have hT := MarkedSSet.sharpEnrichedTensors_isModelCompatible hC hW
  unfold EnrichedTensors.IsModelCompatible at hT
  intro x U V i hi
  let q := pullback.lift ((sharpDiagramCotensorFunctor B L).map p)
    (sharpDiagramCotensorRestriction j X) (cotensorRestriction_naturality j p)
  let E := evaluateAt (B := B) x
  let pb := isLimitOfPreserves E (pullbackIsPullback (sharpDiagramCotensorRestriction j Y)
    ((sharpDiagramCotensorFunctor B K).map p))
  refine ⟨fun {a b} sq ↦ ?_⟩
  let b₁ : V ⟶ (ihom (MarkedSSet.sharp.obj L)).obj (Y.value x) :=
    b ≫ E.map (pullback.fst (sharpDiagramCotensorRestriction j Y)
      ((sharpDiagramCotensorFunctor B K).map p))
  let b₂ : V ⟶ (ihom (MarkedSSet.sharp.obj K)).obj (X.value x) :=
    b ≫ E.map (pullback.snd (sharpDiagramCotensorRestriction j Y)
      ((sharpDiagramCotensorFunctor B K).map p))
  have hcomp_a₁ : i ≫ b₁ = a ≫ (ihom (MarkedSSet.sharp.obj L)).map (component p x) := by
    rw [← Category.assoc, ← sq.w, Category.assoc]
    change a ≫ E.map q ≫ E.map (pullback.fst _ _) = _
    rw [← E.map_comp, pullback.lift_fst]
    exact congrArg (a ≫ ·) (sharpDiagramCotensorFunctor_map_component p x)
  have hcomp_a₂ : i ≫ b₂ = a ≫ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (X.value x) := by
    rw [← Category.assoc, ← sq.w, Category.assoc]
    change a ≫ E.map q ≫ E.map (pullback.snd _ _) = _
    rw [← E.map_comp, pullback.lift_snd]
    exact congrArg (a ≫ ·) (sharpDiagramCotensorRestriction_component j X x)
  have hcompat : b₁ ≫ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x) =
      b₂ ≫ (ihom (MarkedSSet.sharp.obj K)).map (component p x) := by
    have hc := congrArg (fun m ↦ b ≫ E.map m)
      (pullback.condition (f := sharpDiagramCotensorRestriction j Y)
        (g := (sharpDiagramCotensorFunctor B K).map p))
    rw [E.map_comp, E.map_comp, ← Category.assoc, ← Category.assoc] at hc
    change b₁ ≫ component (sharpDiagramCotensorRestriction j Y) x =
      b₂ ≫ component ((sharpDiagramCotensorFunctor B K).map p) x at hc
    rw [sharpDiagramCotensorRestriction_component, sharpDiagramCotensorFunctor_map_component] at hc
    exact hc
  let P := Functor.PushoutObjObj.ofHasPushout MarkedSSet.sharpEnrichedTensors.tensorBifunctor i j
  have hP_cof : HomotopicalAlgebra.cofibrations MarkedSSet.{u} P.ι :=
    (hT i j P (hC.symm ▸ hi) ((cofibration_iff j).1 ((SSet.modelCategoryQuillen.cofibration_iff j).2 hj))).1
  have htop : (MarkedSSet.sharpEnrichedTensors.tensorBifunctor.map i).app K =
      i ▷ MarkedSSet.sharp.obj K := MarkedSSet.sharpEnrichedTensors_coefficientMap i K
  have hleft : (MarkedSSet.sharpEnrichedTensors.tensorBifunctor.obj U).map j =
      U ◁ MarkedSSet.sharp.map j := MarkedSSet.sharpEnrichedTensors_tensorParameter_map U j
  have hbot : (MarkedSSet.sharpEnrichedTensors.tensorBifunctor.map i).app L =
      i ▷ MarkedSSet.sharp.obj L := MarkedSSet.sharpEnrichedTensors_coefficientMap i L
  have hright : (MarkedSSet.sharpEnrichedTensors.tensorBifunctor.obj V).map j =
      V ◁ MarkedSSet.sharp.map j := MarkedSSet.sharpEnrichedTensors_tensorParameter_map V j
  let u₁ : V ⊗ MarkedSSet.sharp.obj K ⟶ X.value x := (β_ _ _).hom ≫ uncurry b₂
  let u₂ : U ⊗ MarkedSSet.sharp.obj L ⟶ X.value x := (β_ _ _).hom ≫ uncurry a
  have hdesc : (i ▷ MarkedSSet.sharp.obj K) ≫ u₁ = (U ◁ MarkedSSet.sharp.map j) ≫ u₂ := by
    dsimp only [u₁, u₂]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← MonoidalClosed.uncurry_natural_left, hcomp_a₂]
    rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc]
    exact congrArg ((β_ _ _).hom ≫ ·) (by
      have hpre : (MarkedSSet.sharp.obj K ◁ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (X.value x)) ≫
          (ihom.ev (MarkedSSet.sharp.obj K)).app (X.value x) =
        (MarkedSSet.sharp.map j ▷ _) ≫ (ihom.ev (MarkedSSet.sharp.obj L)).app (X.value x) :=
        MonoidalClosed.id_tensor_pre_app_comp_ev (MarkedSSet.sharp.map j) (X.value x)
      let a0 : U ⟶ (ihom (MarkedSSet.sharp.obj L)).obj (X.value x) := a
      change (MarkedSSet.sharp.obj K ◁ (a0 ≫ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (X.value x))) ≫
          (ihom.ev (MarkedSSet.sharp.obj K)).app (X.value x) =
        (MarkedSSet.sharp.map j ▷ U) ≫ (MarkedSSet.sharp.obj L ◁ a0) ≫
          (ihom.ev (MarkedSSet.sharp.obj L)).app (X.value x)
      rw [MonoidalCategory.whiskerLeft_comp_assoc, hpre, ← Category.assoc,
        whisker_exchange (MarkedSSet.sharp.map j) a0, Category.assoc])
  let top : P.pt ⟶ X.value x := P.isPushout.desc u₁ u₂ (by rw [htop, hleft]; exact hdesc)
  let bot : V ⊗ MarkedSSet.sharp.obj L ⟶ Y.value x := (β_ _ _).hom ≫ uncurry b₁
  have hsq : CommSq top P.ι (component p x) bot := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, ← Category.assoc, P.inl_ι, hright]
      dsimp only [u₁, bot]
      rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
        ← MonoidalClosed.uncurry_natural_right, ← hcompat]
      exact congrArg ((β_ _ _).hom ≫ ·) (by
        have hpre : (MarkedSSet.sharp.obj K ◁ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x)) ≫
            (ihom.ev (MarkedSSet.sharp.obj K)).app (Y.value x) =
          (MarkedSSet.sharp.map j ▷ _) ≫ (ihom.ev (MarkedSSet.sharp.obj L)).app (Y.value x) :=
          MonoidalClosed.id_tensor_pre_app_comp_ev (MarkedSSet.sharp.map j) (Y.value x)
        change (MarkedSSet.sharp.obj K ◁ (b₁ ≫ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x))) ≫
            (ihom.ev (MarkedSSet.sharp.obj K)).app (Y.value x) =
          (MarkedSSet.sharp.map j ▷ V) ≫ (MarkedSSet.sharp.obj L ◁ b₁) ≫
            (ihom.ev (MarkedSSet.sharp.obj L)).app (Y.value x)
        rw [MonoidalCategory.whiskerLeft_comp_assoc, hpre, ← Category.assoc,
          whisker_exchange (MarkedSSet.sharp.map j) b₁, Category.assoc])
    · rw [← Category.assoc, P.isPushout.inr_desc, ← Category.assoc, P.inr_ι, hbot]
      dsimp only [u₂, bot]
      rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
        Category.assoc, ← MonoidalClosed.uncurry_natural_left,
        ← MonoidalClosed.uncurry_natural_right, hcomp_a₁]⟩
  have hlift : HasLiftingProperty P.ι (component p x) := by
    rcases htriv with htf | hjw
    · exact htf x P.ι (hC ▸ hP_cof)
    · have hPw : weakEquivalences MarkedSSet.{u} P.ι :=
        (hT i j P (hC.symm ▸ hi)
          ((cofibration_iff j).1 ((SSet.modelCategoryQuillen.cofibration_iff j).2 hj))).2
          (Or.inr hjw)
      exact hp x P.ι ⟨hC ▸ hP_cof, hW ▸ hPw⟩
  obtain ⟨l⟩ := (hlift.sq_hasLift hsq).exists_lift
  let liftV : V ⟶ (ihom (MarkedSSet.sharp.obj L)).obj (X.value x) :=
    curry ((β_ (MarkedSSet.sharp.obj L) V).hom ≫ l.l)
  refine ⟨⟨liftV, ?_, ?_⟩⟩
  · apply uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, uncurry_curry]
    have hfac := congrArg (P.inr ≫ ·) l.fac_left
    rw [← Category.assoc, P.inr_ι, hbot, P.isPushout.inr_desc] at hfac
    have h1 := congrArg ((β_ (MarkedSSet.sharp.obj L) U).hom ≫ ·) hfac
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc] at h1
    dsimp only [u₂] at h1
    rw [SymmetricCategory.symmetry_assoc] at h1
    exact h1
  · have hl₁ : liftV ≫ E.map (q ≫ pullback.fst _ _) = b₁ := by
      rw [pullback.lift_fst]
      change liftV ≫ component ((sharpDiagramCotensorFunctor B L).map p) x = b₁
      rw [sharpDiagramCotensorFunctor_map_component]
      apply uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, uncurry_curry, Category.assoc, l.fac_right]
      dsimp only [bot]
      rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    have hl₂ : liftV ≫ E.map (q ≫ pullback.snd _ _) = b₂ := by
      rw [pullback.lift_snd]
      change liftV ≫ component (sharpDiagramCotensorRestriction j X) x = b₂
      rw [sharpDiagramCotensorRestriction_component]
      apply uncurry_injective
      have hfac := congrArg (P.inl ≫ ·) l.fac_left
      rw [← Category.assoc, P.inl_ι, hright, P.isPushout.inl_desc] at hfac
      have hpre : (MarkedSSet.sharp.obj K ◁ (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (X.value x)) ≫
          (ihom.ev (MarkedSSet.sharp.obj K)).app (X.value x) =
        (MarkedSSet.sharp.map j ▷ _) ≫ (ihom.ev (MarkedSSet.sharp.obj L)).app (X.value x) :=
        MonoidalClosed.id_tensor_pre_app_comp_ev (MarkedSSet.sharp.map j) (X.value x)
      change (MarkedSSet.sharp.obj K ◁ (liftV ≫
          (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (X.value x))) ≫
            (ihom.ev (MarkedSSet.sharp.obj K)).app (X.value x) = _
      rw [MonoidalCategory.whiskerLeft_comp_assoc, hpre, ← Category.assoc,
        whisker_exchange (MarkedSSet.sharp.map j) liftV, Category.assoc]
      have hev := MonoidalClosed.whiskerLeft_curry_ihom_ev_app (MarkedSSet.sharp.obj L)
        (X.value x) ((β_ (MarkedSSet.sharp.obj L) V).hom ≫ l.l)
      change (MarkedSSet.sharp.map j ▷ V) ≫ ((MarkedSSet.sharp.obj L ◁ liftV) ≫
          (ihom.ev (MarkedSSet.sharp.obj L)).app (X.value x)) = _
      rw [hev, ← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, hfac]
      dsimp only [u₁]
      rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    apply pb.hom_ext
    rintro (_ | (_ | _))
    · simp only [Functor.mapCone_π_app, PullbackCone.mk_π_app_one, E.map_comp, ← Category.assoc]
      have h1 : (liftV ≫ E.map q) ≫ E.map (pullback.fst _ _) = b ≫ E.map (pullback.fst _ _) := by
        rw [Category.assoc, ← E.map_comp]
        exact hl₁
      exact congrArg (· ≫ E.map (sharpDiagramCotensorRestriction j Y)) h1
    · simp only [Functor.mapCone_π_app, PullbackCone.mk_π_app_left]
      change (liftV ≫ E.map q) ≫ E.map (pullback.fst _ _) = b₁
      rw [Category.assoc, ← E.map_comp]
      exact hl₁
    · simp only [Functor.mapCone_π_app, PullbackCone.mk_π_app_right]
      change (liftV ≫ E.map q) ≫ E.map (pullback.snd _ _) = b₂
      rw [Category.assoc, ← E.map_comp]
      exact hl₂

private theorem tensorParameter_hasLiftingProperty
    (F : MarkedSimplicialPresheafDiagram B) (hFcof : projectiveCofibrations B (initial.to F))
    {K L : SSet.{u}} (j : K ⟶ L) (hj : Mono j)
    {X Y : MarkedSimplicialPresheafDiagram B} (p : X ⟶ Y)
    (hp : ∀ x : B, (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp
      (component p x))
    (htriv : (∀ x : B, MarkedSSet.cofibrations.rlp (component p x)) ∨
      simplicialGeometricWeakEquivalences j) :
    HasLiftingProperty (sharpDiagramTensorMap j (𝟙 F)) p := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let adjK := sharpDiagramTensorCotensorAdjunction B K
  let adjL := sharpDiagramTensorCotensorAdjunction B L
  let a' : F ⟶ sharpDiagramCotensor K X := adjK.homEquiv F X a
  let b' : F ⟶ sharpDiagramCotensor L Y := adjL.homEquiv F Y b
  let q := pullback.lift ((sharpDiagramCotensorFunctor B L).map p)
    (sharpDiagramCotensorRestriction j X) (cotensorRestriction_naturality j p)
  have hcompat : b' ≫ sharpDiagramCotensorRestriction j Y =
      a' ≫ (sharpDiagramCotensorFunctor B K).map p := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom_eq, comp_hom_eq, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.component_comp, ← component_hom, ← component_hom,
      ← component_hom, ← component_hom, sharpDiagramCotensorRestriction_component,
      sharpDiagramCotensorFunctor_map_component]
    have h1 : component b' x = curry ((sharpDiagramTensorValueIso L F x).inv ≫ component b x) := by
      dsimp only [b', adjL, sharpDiagramTensorCotensorAdjunction]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      exact sharpDiagramTensorCotensorToFun_component b x
    have h2 : component a' x = curry ((sharpDiagramTensorValueIso K F x).inv ≫ component a x) := by
      dsimp only [a', adjK, sharpDiagramTensorCotensorAdjunction]
      rw [Adjunction.mkOfHomEquiv_homEquiv]
      exact sharpDiagramTensorCotensorToFun_component a x
    rw [h1, h2, ← MarkedSSet.comp_hom, ← MarkedSSet.comp_hom]
    apply congrArg MarkedSSet.Hom.hom
    apply uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, uncurry_curry]
    have hpre : (MarkedSSet.sharp.obj K ◁
        (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x)) ≫
          (ihom.ev (MarkedSSet.sharp.obj K)).app (Y.value x) =
      (MarkedSSet.sharp.map j ▷ _) ≫ (ihom.ev (MarkedSSet.sharp.obj L)).app (Y.value x) :=
      MonoidalClosed.id_tensor_pre_app_comp_ev (MarkedSSet.sharp.map j) (Y.value x)
    change (MarkedSSet.sharp.obj K ◁ (curry ((sharpDiagramTensorValueIso L F x).inv ≫ component b x) ≫
        (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (Y.value x))) ≫
          (ihom.ev (MarkedSSet.sharp.obj K)).app (Y.value x) = _
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hpre, ← Category.assoc,
      whisker_exchange (MarkedSSet.sharp.map j)
        (curry ((sharpDiagramTensorValueIso L F x).inv ≫ component b x)),
      Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    have hsqx : component (sharpDiagramTensorMap j (𝟙 F)) x ≫ component b x =
        component a x ≫ component p x :=
      MarkedSSet.hom_ext (by
        rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, component_hom, component_hom,
          component_hom, component_hom, ← SimplicialPresheafDiagram.component_comp,
          ← SimplicialPresheafDiagram.component_comp, ← comp_hom_eq, ← comp_hom_eq, sq.w.symm])
    apply MarkedSSet.hom_ext
    have hsqh := congrArg MarkedSSet.Hom.hom hsqx
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, sharpDiagramTensorMap_component,
      component_hom, id_hom_eq, SimplicialPresheafDiagram.component_id] at hsqh
    change (j ▷ (F.value x).obj) ≫ (𝟙 _ ≫ (component b x).hom) =
      (𝟙 _ ≫ (component a x).hom) ≫ (component p x).hom
    rw [Category.id_comp, Category.id_comp, ← tensorHom_id]
    exact hsqh
  let bot : F ⟶ pullback (sharpDiagramCotensorRestriction j Y)
      ((sharpDiagramCotensorFunctor B K).map p) :=
    pullback.lift b' a' hcompat
  have hq : projectiveTrivialFibrations B q := cotensorComparison_component_rlp j hj p hp htriv
  let sq' : CommSq (initial.to _) (initial.to F) q bot := ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hFcof q hq).sq_hasLift sq').exists_lift
  let liftM : sharpDiagramTensor L F ⟶ X := (adjL.homEquiv F X).symm l.l
  refine ⟨⟨liftM, ?_, ?_⟩⟩
  · apply (adjK.homEquiv F X).injective
    have h1 : adjK.homEquiv F X (sharpDiagramTensorMap j (𝟙 F) ≫ liftM) =
        l.l ≫ sharpDiagramCotensorRestriction j X := by
      apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
      rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp,
        ← component_hom (sharpDiagramCotensorRestriction j X), ← component_hom l.l,
        sharpDiagramCotensorRestriction_component]
      have hL : component liftM x = (sharpDiagramTensorValueIso L F x).hom ≫ uncurry (component l.l x) := by
        dsimp only [liftM, adjL, sharpDiagramTensorCotensorAdjunction]
        rw [Adjunction.mkOfHomEquiv_homEquiv]
        exact sharpDiagramTensorCotensorInvFun_component l.l x
      have hcomp : component (sharpDiagramTensorMap j (𝟙 F) ≫ liftM) x =
          component (sharpDiagramTensorMap j (𝟙 F)) x ≫ component liftM x :=
        MarkedSSet.hom_ext (by
          rw [MarkedSSet.comp_hom, component_hom, component_hom, component_hom, comp_hom_eq,
            SimplicialPresheafDiagram.component_comp])
      have hLHS : component (adjK.homEquiv F X (sharpDiagramTensorMap j (𝟙 F) ≫ liftM)) x =
          curry ((sharpDiagramTensorValueIso K F x).inv ≫
            component (sharpDiagramTensorMap j (𝟙 F) ≫ liftM) x) := by
        dsimp only [adjK, sharpDiagramTensorCotensorAdjunction]
        rw [Adjunction.mkOfHomEquiv_homEquiv]
        exact sharpDiagramTensorCotensorToFun_component (sharpDiagramTensorMap j (𝟙 F) ≫ liftM) x
      rw [← component_hom, hLHS, hcomp, hL, ← MarkedSSet.comp_hom]
      apply congrArg MarkedSSet.Hom.hom
      apply uncurry_injective
      rw [uncurry_curry]
      have hpre : (MarkedSSet.sharp.obj K ◁
          (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (X.value x)) ≫
            (ihom.ev (MarkedSSet.sharp.obj K)).app (X.value x) =
        (MarkedSSet.sharp.map j ▷ _) ≫ (ihom.ev (MarkedSSet.sharp.obj L)).app (X.value x) :=
        MonoidalClosed.id_tensor_pre_app_comp_ev (MarkedSSet.sharp.map j) (X.value x)
      let l0 : F.value x ⟶ (ihom (MarkedSSet.sharp.obj L)).obj (X.value x) := component l.l x
      change _ = (MarkedSSet.sharp.obj K ◁ (l0 ≫
          (MonoidalClosed.pre (MarkedSSet.sharp.map j)).app (X.value x))) ≫
            (ihom.ev (MarkedSSet.sharp.obj K)).app (X.value x)
      rw [MonoidalCategory.whiskerLeft_comp_assoc, hpre,
        ← Category.assoc (MarkedSSet.sharp.obj K ◁ l0),
        whisker_exchange (MarkedSSet.sharp.map j) l0, Category.assoc]
      apply MarkedSSet.hom_ext
      rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.comp_hom,
        MarkedSSet.comp_hom, sharpDiagramTensorMap_component,
        component_hom, id_hom_eq, SimplicialPresheafDiagram.component_id]
      change 𝟙 _ ≫ (j ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (uncurry l0).hom =
        (j ▷ (F.value x).obj) ≫ (uncurry l0).hom
      rw [Category.id_comp, Category.id_comp, tensorHom_id]
    rw [h1]
    have h2 := congrArg (· ≫ pullback.snd (sharpDiagramCotensorRestriction j Y)
      ((sharpDiagramCotensorFunctor B K).map p)) l.fac_right
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd] at h2
    exact h2
  · apply (adjL.homEquiv F Y).injective
    rw [adjL.homEquiv_naturality_right, Equiv.apply_symm_apply]
    have h2 := congrArg (· ≫ pullback.fst (sharpDiagramCotensorRestriction j Y)
      ((sharpDiagramCotensorFunctor B K).map p)) l.fac_right
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at h2
    exact h2

/-- The sharp Quillen tensors (`EnrichedModelTensors`) on `MarkedSimplicialPresheafDiagram B`
for its projective model structure and the Kan–Quillen model on `SSet.{u}`. -/
def sharpDiagramEnrichedModelTensors
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hC : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B) =
      projectiveCofibrations B)
    (hW : weakEquivalences (MarkedSimplicialPresheafDiagram B) = objectwiseCartesianEquivalences B)
    (hF : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B) :
    @EnrichedModelTensors SSet.{u} _ _ kanQuillenModelCategory
      (MarkedSimplicialPresheafDiagram B) _ _ (sharpDiagramOrdinaryEnrichment B) := by
  letI : ModelCategory SSet.{u} := kanQuillenModelCategory
  letI := sharpDiagramOrdinaryEnrichment B
  refine
    { tensor := (sharpDiagramTensorBifunctor B).flip
      tensorHom := sharpDiagramTensorHomAdjunction
      tensorHomQuillen := fun F _ ↦ ?_
      hom_naturality := fun {F F' G K} f a ↦ ?_
      cotensorQuillen := fun K _ ↦ ?_
      unitIso := sharpDiagramTensorUnitIso B
      unit_homEquiv := fun {F G} a ↦ by
        rw [sharpDiagramTensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
        rfl }
  · have hFcof : projectiveCofibrations B (initial.to F) :=
      hC ▸ (cofibration_iff (initial.to F)).1 inferInstance
    constructor
    · intro K L j hj
      have hj' : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1 ((cofibration_iff j).2 hj)
      rw [hC]
      intro X Y p hp
      exact tensorParameter_hasLiftingProperty F hFcof j hj' p
        (fun x _ _ f hf ↦ hp x f hf.1) (Or.inl hp)
    · intro K L j hj
      have hj' : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1
        ((mem_trivialCofibrations_iff j).1 hj).1
      have hjw : simplicialGeometricWeakEquivalences j :=
        (weakEquivalence_iff j).1 ((mem_trivialCofibrations_iff j).1 hj).2
      rw [← fibrations_llp, hF]
      intro X Y p hp
      exact tensorParameter_hasLiftingProperty F hFcof j hj' p
        (fun x ↦ (inf_comm (a := MarkedSSet.cofibrations)
          (b := MarkedSSet.absoluteCartesianEquivalences)) ▸ hp x) (Or.inr hjw)
  · apply diagramSharpMap_hom_ext; intro x
    rw [sharpDiagramTensorHomAdjunction, sharpDiagramTensorHomAdjunction,
      Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
    change (diagramSharpMapHomEquiv F G K).symm (sharpDiagramTensorMap (𝟙 K) f ≫ a) ≫
        diagramSharpMapProj F G x =
      ((diagramSharpMapHomEquiv F' G K).symm a ≫
        ((λ_ _).inv ≫ diagramSharpMapUnitEquiv F F' f ▷ _ ≫ diagramSharpMapComp F F' G)) ≫
          diagramSharpMapProj F G x
    rw [diagramSharpMapHomEquiv_symm_proj, Category.assoc, Category.assoc, Category.assoc,
      diagramSharpMapComp_proj, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      diagramSharpMapUnitEquiv_proj, Category.id_comp, tensorHom_def', Category.assoc,
      ← leftUnitor_inv_naturality_assoc, ← Category.assoc, ← Category.assoc,
      diagramSharpMapHomEquiv_symm_proj]
    apply (MarkedSSet.sharpMapHomEquiv (F.value x) (G.value x) K).injective
    rw [Equiv.apply_symm_apply]
    apply MarkedSSet.hom_ext
    rw [MarkedSSet.sharpMapHomEquiv_hom, Category.assoc]
    have he : ((MarkedSSet.sharpMapHomEquiv (F'.value x) (G.value x) K).symm
          ((β_ (F'.value x) (MarkedSSet.sharp.obj K)).hom ≫
            (sharpDiagramTensorValueIso K F' x).inv ≫ component a x) ≫
        eHomWhiskerRight SSet.{u} (component f x) (G.value x)) ≫
          MarkedSSet.sharpMapIncl (F.value x) (G.value x) =
        (MarkedSSet.sharpMapHomEquiv (F'.value x) (G.value x) K).symm
          ((β_ (F'.value x) (MarkedSSet.sharp.obj K)).hom ≫
            (sharpDiagramTensorValueIso K F' x).inv ≫ component a x) ≫
          MarkedSSet.sharpMapIncl (F'.value x) (G.value x) ≫
            (MonoidalClosed.pre (component f x).hom).app (G.value x).obj := by
      rw [Category.assoc, MarkedSSet.sharpMap_eHomWhiskerRight_incl]
    change _ = uncurry (((MarkedSSet.sharpMapHomEquiv (F'.value x) (G.value x) K).symm _ ≫
        eHomWhiskerRight SSet.{u} (component f x) (G.value x)) ≫
          MarkedSSet.sharpMapIncl (F.value x) (G.value x))
    rw [he]
    conv_rhs => rw [← Category.assoc, MarkedSSet.sharpMapHomEquiv_symm_incl]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨v, k⟩
    have hev {A' K' Y' : SSet.{u}} (f' : A' ⊗ K' ⟶ Y') (a' : A'.obj d) (k' : K'.obj d) :
        ((ihom.ev A').app Y').app d (a', (curry f').app d k') = f'.app d (a', k') := by
      let pt : (A' ⊗ K').obj d := (a', k')
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A' Y' f') d) pt
    have hpre : (MonoidalClosed.pre (component f x).hom).app (G.value x).obj =
        curry (((component f x).hom ▷ _) ≫ (ihom.ev (F'.value x).obj).app (G.value x).obj) := rfl
    change (component (sharpDiagramTensorMap (𝟙 K) f ≫ a) x).hom.app d (k, v) =
      ((ihom.ev (F.value x).obj).app (G.value x).obj).app d
        (v, ((MonoidalClosed.pre (component f x).hom).app (G.value x).obj).app d
          ((curry ((β_ (F'.value x).obj K).hom ≫
            (sharpDiagramTensorValueIso K F' x).inv.hom ≫ (component a x).hom)).app d k))
    rw [hpre, hev]
    change _ = ((ihom.ev (F'.value x).obj).app (G.value x).obj).app d
      ((component f x).hom.app d v,
        (curry ((β_ (F'.value x).obj K).hom ≫
          (sharpDiagramTensorValueIso K F' x).inv.hom ≫ (component a x).hom)).app d k)
    rw [hev]
    have hcomp : (component (sharpDiagramTensorMap (𝟙 K) f ≫ a) x).hom =
        (𝟙 K ⊗ₘ (component f x).hom) ≫ (component a x).hom := by
      rw [component_hom, comp_hom_eq, SimplicialPresheafDiagram.component_comp,
        ← component_hom, ← component_hom, sharpDiagramTensorMap_component]
    rw [hcomp]
    rfl
  · refine ⟨sharpDiagramCotensorFunctor B K, sharpDiagramTensorCotensorAdjunction B K, ?_⟩
    obtain ⟨A, hCA, hWA, hFA, _, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
    let : ModelCategory MarkedSSet.{u} := A
    have hT := MarkedSSet.sharpEnrichedTensors_isModelCompatible hCA hWA
    have hK_cof : IsCofibrant K := by
      rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
      infer_instance
    have hcot (X Y : MarkedSSet.{u}) (p : X ⟶ Y) :
        (trivialFibrations MarkedSSet.{u} p →
          trivialFibrations MarkedSSet.{u} ((ihom (MarkedSSet.sharp.obj K)).map p)) ∧
        (fibrations MarkedSSet.{u} p →
          fibrations MarkedSSet.{u} ((ihom (MarkedSSet.sharp.obj K)).map p)) := by
      constructor
      · intro hp
        rw [← cofibrations_rlp] at hp ⊢
        intro U V i hi
        have hti := (MarkedSSet.sharpEnrichedTensors.tensorCoefficient_model hT K i hi).1
        change HomotopicalAlgebra.cofibrations MarkedSSet.{u}
          (MarkedSSet.sharpEnrichedTensors.coefficientMap i K) at hti
        rw [MarkedSSet.sharpEnrichedTensors_coefficientMap] at hti
        have hleft : HomotopicalAlgebra.cofibrations MarkedSSet.{u} (MarkedSSet.sharp.obj K ◁ i) := by
          have heq : MarkedSSet.sharp.obj K ◁ i =
              (β_ (MarkedSSet.sharp.obj K) U).hom ≫ (i ▷ MarkedSSet.sharp.obj K) ≫
                (β_ V (MarkedSSet.sharp.obj K)).hom := by
            rw [BraidedCategory.braiding_naturality_left, ← Category.assoc,
              SymmetricCategory.symmetry, Category.id_comp]
          rw [heq]
          exact (HomotopicalAlgebra.cofibrations MarkedSSet.{u}).comp_mem _ _
            ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).of_isIso _)
            ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).comp_mem _ _ hti
              ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).of_isIso _))
        exact ((ihom.adjunction (MarkedSSet.sharp.obj K)).hasLiftingProperty_iff i p).1
          (hp _ hleft)
      · intro hp
        rw [← trivialCofibrations_rlp] at hp ⊢
        intro U V i hi
        have hti := MarkedSSet.sharpEnrichedTensors.tensorCoefficient_model hT K i hi.1
        change HomotopicalAlgebra.cofibrations MarkedSSet.{u}
            (MarkedSSet.sharpEnrichedTensors.coefficientMap i K) ∧
          (weakEquivalences MarkedSSet.{u} i →
            weakEquivalences MarkedSSet.{u} (MarkedSSet.sharpEnrichedTensors.coefficientMap i K)) at hti
        rw [MarkedSSet.sharpEnrichedTensors_coefficientMap] at hti
        have hleft : trivialCofibrations MarkedSSet.{u} (MarkedSSet.sharp.obj K ◁ i) := by
          have heq : MarkedSSet.sharp.obj K ◁ i =
              (β_ (MarkedSSet.sharp.obj K) U).hom ≫ (i ▷ MarkedSSet.sharp.obj K) ≫
                (β_ V (MarkedSSet.sharp.obj K)).hom := by
            rw [BraidedCategory.braiding_naturality_left, ← Category.assoc,
              SymmetricCategory.symmetry, Category.id_comp]
          rw [heq]
          exact ⟨(HomotopicalAlgebra.cofibrations MarkedSSet.{u}).comp_mem _ _
              ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).of_isIso _)
              ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).comp_mem _ _ hti.1
                ((HomotopicalAlgebra.cofibrations MarkedSSet.{u}).of_isIso _)),
            (weakEquivalences MarkedSSet.{u}).comp_mem _ _
              ((weakEquivalences MarkedSSet.{u}).of_isIso _)
              ((weakEquivalences MarkedSSet.{u}).comp_mem _ _ (hti.2 hi.2)
                ((weakEquivalences MarkedSSet.{u}).of_isIso _))⟩
        exact ((ihom.adjunction (MarkedSSet.sharp.obj K)).hasLiftingProperty_iff i p).1
          (hp _ hleft)
    constructor
    · intro F G i hi
      rw [← trivialFibrations_llp]
      intro X Y p hp
      apply ((sharpDiagramTensorCotensorAdjunction B K).hasLiftingProperty_iff i p).2
      have hp' : trivialFibrations (MarkedSimplicialPresheafDiagram B)
          ((sharpDiagramCotensorFunctor B K).map p) := by
        refine ⟨?_, ?_⟩
        · rw [hF]; intro x
          rw [sharpDiagramCotensorFunctor_map_component]
          have hpx : trivialFibrations MarkedSSet.{u} (component p x) :=
            ⟨by rw [hFA, inf_comm]; exact (hF ▸ hp.1) x, by rw [hWA]; exact (hW ▸ hp.2) x⟩
          have hres := ((hcot _ _ (component p x)).1 hpx).1
          rw [hFA, inf_comm] at hres
          exact hres
        · rw [hW]; intro x
          rw [sharpDiagramCotensorFunctor_map_component]
          have hpx : trivialFibrations MarkedSSet.{u} (component p x) :=
            ⟨by rw [hFA, inf_comm]; exact (hF ▸ hp.1) x, by rw [hWA]; exact (hW ▸ hp.2) x⟩
          have hres := ((hcot _ _ (component p x)).1 hpx).2
          rw [hWA] at hres
          exact hres
      rw [← trivialFibrations_llp] at hi
      exact hi _ hp'
    · intro F G i hi
      rw [← fibrations_llp]
      intro X Y p hp
      apply ((sharpDiagramTensorCotensorAdjunction B K).hasLiftingProperty_iff i p).2
      have hp' : fibrations (MarkedSimplicialPresheafDiagram B)
          ((sharpDiagramCotensorFunctor B K).map p) := by
        rw [hF]; intro x
        rw [sharpDiagramCotensorFunctor_map_component]
        have hpx : fibrations MarkedSSet.{u} (component p x) := by
          rw [hFA, inf_comm]; exact (hF ▸ hp) x
        have hres := (hcot _ _ (component p x)).2 hpx
        rw [hFA, inf_comm] at hres
        exact hres
      rw [← fibrations_llp] at hi
      exact hi _ hp'

end TensorHomAndCotensor

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
