module

public import HigherToposTheory.Chapter3.MarkedSharpEnrichment
public import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ProjectiveLifting
public import HigherToposTheory.Chapter1.EnrichedDiagramHomObjects
public import HigherToposTheory.Chapter3.MarkedProjectiveEnrichedModel
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.MarkedPresentability
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import HigherToposTheory.Chapter1.EnrichedDiagramLimits

/-!
# Sharp enriched-functor description of marked enriched diagrams

For any small simplicial category `B`, the category `MarkedSimplicialPresheafDiagram B`
is equivalent to `EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}` with the sharp
enrichment of `MarkedSSet.{u}` (`enrichedFunctorEquivalence`). We record the resulting
limits and colimits, and the preservation of limits by `evaluateAt`.
The projective model structure itself, with weak equivalences
`objectwiseCartesianEquivalences B`, is `exists_projectiveModelCategory` from
`MarkedProjectiveEnrichedModel`.

Moreover, tensoring objectwise by `sharp.obj K` defines the sharp diagram tensor
`sharpDiagramTensor K F` and its bifunctor.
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

private theorem self_eId (X : SSet.{u}) : eId SSet.{u} X = MonoidalClosed.id X := rfl
private theorem self_eComp (X Y Z : SSet.{u}) :
    eComp SSet.{u} X Y Z = MonoidalClosed.comp X Y Z := rfl
private theorem id_hom_eq (F : MarkedSimplicialPresheafDiagram B) :
    Hom.hom (𝟙 F) = 𝟙 F.diagram := rfl
private theorem comp_hom_eq {F G H : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (b : G ⟶ H) :
    Hom.hom (a ≫ b) = a.hom ≫ b.hom := rfl

section Equivalence

attribute [local instance] MarkedSSet.sharpOrdinaryEnrichment

private theorem eval_curry {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (a : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app Y).app d ⟨a, (curry f).app d k⟩ = f.app d ⟨a, k⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y f) d) ⟨a, k⟩

private theorem toEnrichedFunctor_map_incl_aux (F : MarkedSimplicialPresheafDiagram B) (x y : Bᵒᵖ) :
    (MarkedSSet.sharpMapHomEquiv (F.value x.unop) (F.value y.unop)
      (y.unop ⟶[SSet.{u}] x.unop)).symm ((β_ _ _).hom ≫ F.action y.unop x.unop) ≫
        MarkedSSet.sharpMapIncl (F.value x.unop) (F.value y.unop) =
      F.diagram.presheaf.map x y := by
  rw [MarkedSSet.sharpMapHomEquiv_symm_incl]
  apply uncurry_injective
  rw [uncurry_curry]
  change (β_ (F.value x.unop).obj (y.unop ⟶[SSet.{u}] x.unop)).hom ≫
      (β_ (y.unop ⟶[SSet.{u}] x.unop) (F.value x.unop).obj).hom ≫
        uncurry (F.diagram.presheaf.map x y) = uncurry (F.diagram.presheaf.map x y)
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- View a `MarkedSimplicialPresheafDiagram B` as a sharply enriched functor `Bᵒᵖ ⟶ MarkedSSet`. -/
@[expose] def toEnrichedFunctor (F : MarkedSimplicialPresheafDiagram B) :
    EnrichedFunctor SSet.{u} Bᵒᵖ MarkedSSet.{u} where
  obj x := F.value x.unop
  map x y := (MarkedSSet.sharpMapHomEquiv (F.value x.unop) (F.value y.unop)
    (y.unop ⟶[SSet.{u}] x.unop)).symm ((β_ _ _).hom ≫ F.action y.unop x.unop)
  map_id x := by
    have : Mono (MarkedSSet.sharpMapIncl (F.value x.unop) (F.value x.unop)) := inferInstance
    apply (cancel_mono (MarkedSSet.sharpMapIncl (F.value x.unop) (F.value x.unop))).1
    rw [Category.assoc, toEnrichedFunctor_map_incl_aux F x x]
    have hid := F.diagram.presheaf.map_id x
    have hM := MarkedSSet.sharpMapUnitEquiv_incl (𝟙 (F.value x.unop))
    have hUnit : eId SSet.{u} (F.value x.unop) =
        MarkedSSet.sharpMapUnitEquiv _ _ (𝟙 (F.value x.unop)) :=
      (EnrichedOrdinaryCategory.homEquiv_id (V := SSet.{u}) (F.value x.unop)).symm
    rw [hUnit, hM]
    refine hid.trans ?_
    rw [self_eId]
    apply uncurry_injective
    simp only [MonoidalClosed.id_eq, uncurry_curry, MarkedSSet.id_hom, Category.comp_id]
    cases x
    rfl
  map_comp x y z := by
    have : Mono (MarkedSSet.sharpMapIncl (F.value x.unop) (F.value z.unop)) := inferInstance
    apply (cancel_mono (MarkedSSet.sharpMapIncl (F.value x.unop) (F.value z.unop))).1
    rw [Category.assoc, toEnrichedFunctor_map_incl_aux F x z, Category.assoc,
      MarkedSSet.sharpMap_eComp_incl, tensorHom_comp_tensorHom_assoc,
      toEnrichedFunctor_map_incl_aux F x y, toEnrichedFunctor_map_incl_aux F y z]
    exact F.diagram.presheaf.map_comp x y z

theorem toEnrichedFunctor_map_incl (F : MarkedSimplicialPresheafDiagram B) (x y : Bᵒᵖ) :
    (toEnrichedFunctor F).map x y ≫ MarkedSSet.sharpMapIncl (F.value x.unop) (F.value y.unop) =
      F.diagram.presheaf.map x y :=
  toEnrichedFunctor_map_incl_aux F x y

/-- Underlying simplicial presheaf of a sharply enriched functor `Bᵒᵖ ⟶ MarkedSSet`. -/
@[expose] def ofEnrichedFunctorPresheaf (G : EnrichedFunctor SSet.{u} Bᵒᵖ MarkedSSet.{u}) :
    SimplicialPresheaf B where
  obj x := (G.obj x).obj
  map x y := G.map x y ≫ MarkedSSet.sharpMapIncl (G.obj x) (G.obj y)
  map_id x := by
    rw [← Category.assoc, G.map_id x]
    have hUnit : eId SSet.{u} (G.obj x) = MarkedSSet.sharpMapUnitEquiv _ _ (𝟙 (G.obj x)) :=
      (EnrichedOrdinaryCategory.homEquiv_id (V := SSet.{u}) (G.obj x)).symm
    rw [hUnit, MarkedSSet.sharpMapUnitEquiv_incl, self_eId]
    apply uncurry_injective
    simp [MonoidalClosed.id_eq]
  map_comp x y z := by
    rw [← Category.assoc, G.map_comp x y z, Category.assoc, MarkedSSet.sharpMap_eComp_incl,
      tensorHom_comp_tensorHom_assoc, self_eComp]

/-- Recover a `MarkedSimplicialPresheafDiagram B` from a sharply enriched functor `Bᵒᵖ ⟶ MarkedSSet`. -/
@[expose] def ofEnrichedFunctor (G : EnrichedFunctor SSet.{u} Bᵒᵖ MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨ofEnrichedFunctorPresheaf G⟩
  marked x := (G.obj (op x)).marked
  const_mem x := (G.obj (op x)).const_mem
  action_mem {x y} g {e} he := by
    let m : G.obj (op y) ⊗ MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⟶ G.obj (op x) :=
      MarkedSSet.sharpMapHomEquiv (G.obj (op y)) (G.obj (op x)) (x ⟶[SSet.{u}] y)
        (G.map (op y) (op x))
    have hm : lift e g ≫ m.hom ∈ (G.obj (op x)).marked :=
      m.map_mem ⟨by simpa only [lift_fst] using he, trivial⟩
    have heq : lift e g ≫ m.hom = (ofEnrichedFunctorPresheaf G).translateSimplex g e := by
      rw [SimplicialPresheaf.translateSimplex_eq]
      have hswap : lift g e ≫ (β_ (x ⟶[SSet.{u}] y) (G.obj (op y)).obj).hom = lift e g := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, braiding_hom_fst]
          exact (lift_snd g e).trans (lift_fst e g).symm
        · rw [Category.assoc, braiding_hom_snd]
          exact (lift_fst g e).trans (lift_snd e g).symm
      change lift e g ≫ uncurry (G.map (op y) (op x) ≫ MarkedSSet.sharpMapIncl _ _) =
        lift g e ≫ (β_ (x ⟶[SSet.{u}] y) (G.obj (op y)).obj).hom ≫
          uncurry (G.map (op y) (op x) ≫ MarkedSSet.sharpMapIncl _ _)
      rw [← Category.assoc (lift g e), hswap]
    exact heq ▸ hm

/-- Functor from `MarkedSimplicialPresheafDiagram B` to
`EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}`. -/
@[expose] def toEnrichedFunctorDiagram (B : SmallSimplicialCategory.{u}) :
    MarkedSimplicialPresheafDiagram B ⥤ EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u} where
  obj F := EnrichedFunctorCategory.of (toEnrichedFunctor F)
  map {F G} a := EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ component a x.unop) (by
    intro x y
    have : Mono (MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop)) := inferInstance
    apply (cancel_mono (MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop))).1
    change ((toEnrichedFunctor F).map x y ≫
        eHomWhiskerLeft SSet.{u} (F.value x.unop) (component a y.unop)) ≫
          MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop) =
      ((toEnrichedFunctor G).map x y ≫
        eHomWhiskerRight SSet.{u} (component a x.unop) (G.value y.unop)) ≫
          MarkedSSet.sharpMapIncl (F.value x.unop) (G.value y.unop)
    rw [Category.assoc, Category.assoc, MarkedSSet.sharpMap_eHomWhiskerLeft_incl,
      MarkedSSet.sharpMap_eHomWhiskerRight_incl]
    change ((toEnrichedFunctor F).map x y ≫
        MarkedSSet.sharpMapIncl (F.value x.unop) (F.value y.unop)) ≫
          (ihom (F.value x.unop).obj).map (component a y.unop).hom =
      ((toEnrichedFunctor G).map x y ≫
        MarkedSSet.sharpMapIncl (G.value x.unop) (G.value y.unop)) ≫
          (MonoidalClosed.pre (component a x.unop).hom).app (G.value y.unop).obj
    rw [toEnrichedFunctor_map_incl, toEnrichedFunctor_map_incl]
    apply uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, h⟩
    have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
      (SimplicialPresheaf.Transformation.action_naturality (F := F.diagram.presheaf)
        (G := G.diagram.presheaf) a.hom y.unop x.unop) d) ⟨h, v⟩
    rw [component_hom]
    refine hnat.trans ?_
    change (G.diagram.presheaf.action y.unop x.unop).app d
        ⟨h, (SimplicialPresheafDiagram.component a.hom x.unop).app d v⟩ =
      ((ihom.ev (F.value x.unop).obj).app (G.value y.unop).obj).app d
        ⟨v, ((MonoidalClosed.pre (component a x.unop).hom).app (G.value y.unop).obj).app d
          ((G.diagram.presheaf.map x y).app d h)⟩
    have hpre : (MonoidalClosed.pre (component a x.unop).hom).app (G.value y.unop).obj =
        curry (((component a x.unop).hom ▷ _) ≫
          (ihom.ev (G.value x.unop).obj).app (G.value y.unop).obj) := rfl
    rw [hpre, eval_curry]
    rw [component_hom]
    rfl)
  map_id F := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    rw [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_id]
    exact MarkedSSet.hom_ext (by
      rw [component_hom]; exact SimplicialPresheafDiagram.component_id F.diagram x.unop))
  map_comp a b := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    simp only [EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_comp]
    exact MarkedSSet.hom_ext (by
      rw [MarkedSSet.comp_hom, component_hom, component_hom, component_hom]
      exact SimplicialPresheafDiagram.component_comp a.hom b.hom x.unop))

@[simp] theorem toEnrichedFunctorDiagram_map_component
    {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (x : Bᵒᵖ) :
    EnrichedFunctorCategory.component ((toEnrichedFunctorDiagram B).map a) x =
      component a x.unop := by
  dsimp only [toEnrichedFunctorDiagram]
  exact EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x

/-- Inverse functor from `EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}` to
`MarkedSimplicialPresheafDiagram B`. -/
@[expose] def ofEnrichedFunctorDiagram (B : SmallSimplicialCategory.{u}) :
    EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram B where
  obj F := ofEnrichedFunctor F.toEnrichedFunctor
  map {F G} a :=
    { hom := SimplicialPresheaf.Transformation.ofAction
        (fun x ↦ (EnrichedFunctorCategory.component a (op x)).hom) (fun x y ↦ by
          have hnat := EnrichedFunctorCategory.component_naturality a (op y) (op x)
          have h := congrArg (· ≫ MarkedSSet.sharpMapIncl (F.toEnrichedFunctor.obj (op y))
            (G.toEnrichedFunctor.obj (op x))) hnat
          rw [Category.assoc, Category.assoc, MarkedSSet.sharpMap_eHomWhiskerLeft_incl,
            MarkedSSet.sharpMap_eHomWhiskerRight_incl] at h
          have hu := congrArg uncurry h
          rw [← Category.assoc (F.toEnrichedFunctor.map _ _), MonoidalClosed.uncurry_natural_right,
            ← Category.assoc (G.toEnrichedFunctor.map _ _)] at hu
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          rintro ⟨m, v⟩
          have hd := ConcreteCategory.congr_hom (NatTrans.congr_app hu d) ⟨v, m⟩
          change ((EnrichedFunctorCategory.component a (op x)).hom.app d
              (((uncurry (F.toEnrichedFunctor.map (op y) (op x) ≫
                MarkedSSet.sharpMapIncl _ _))).app d ⟨v, m⟩)) = _
          refine hd.trans ?_
          have hpre : (MonoidalClosed.pre (EnrichedFunctorCategory.component a (op y)).hom).app
              (G.toEnrichedFunctor.obj (op x)).obj =
            curry (((EnrichedFunctorCategory.component a (op y)).hom ▷ _) ≫
              (ihom.ev (G.toEnrichedFunctor.obj (op y)).obj).app
                (G.toEnrichedFunctor.obj (op x)).obj) := rfl
          change ((ihom.ev (F.toEnrichedFunctor.obj (op y)).obj).app
              (G.toEnrichedFunctor.obj (op x)).obj).app d
            ⟨v, ((MonoidalClosed.pre (EnrichedFunctorCategory.component a (op y)).hom).app
              (G.toEnrichedFunctor.obj (op x)).obj).app d
              (((G.toEnrichedFunctor.map (op y) (op x) ≫
                MarkedSSet.sharpMapIncl _ _)).app d m)⟩ = _
          rw [hpre, eval_curry]
          rfl)
      map_mem := fun x e he ↦ by
        change e ≫ SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact (EnrichedFunctorCategory.component a (op x)).map_mem he }
  map_id F := by
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, EnrichedFunctorCategory.component_id,
      id_hom_eq, SimplicialPresheafDiagram.component_id]
    rfl
  map_comp a b := by
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [comp_hom_eq, SimplicialPresheafDiagram.component_comp]
    simp only [SimplicialPresheafDiagram.component,
      SimplicialPresheaf.Transformation.mapValue_ofAction,
      EnrichedFunctorCategory.component_comp]
    rfl

private def toOfIso (F : MarkedSimplicialPresheafDiagram B) :
    F ≅ (ofEnrichedFunctorDiagram B).obj ((toEnrichedFunctorDiagram B).obj F) where
  hom :=
    { hom := SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (F.value x).obj) (fun x y ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, v⟩
        change (F.diagram.presheaf.action x y).app d ⟨m, v⟩ =
          (uncurry ((toEnrichedFunctor F).map (op y) (op x) ≫
            MarkedSSet.sharpMapIncl (F.value y) (F.value x))).app d ⟨v, m⟩
        rw [toEnrichedFunctor_map_incl]
        rfl)
      map_mem := fun x e he ↦ by
        change e ≫ SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact (Category.comp_id e).symm ▸ he }
  inv :=
    { hom := SimplicialPresheaf.Transformation.ofAction (fun x ↦ 𝟙 (F.value x).obj) (fun x y ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, v⟩
        change (uncurry ((toEnrichedFunctor F).map (op y) (op x) ≫
            MarkedSSet.sharpMapIncl (F.value y) (F.value x))).app d ⟨v, m⟩ =
          (F.diagram.presheaf.action x y).app d ⟨m, v⟩
        rw [toEnrichedFunctor_map_incl]
        rfl)
      map_mem := fun x e he ↦ by
        change e ≫ SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
        rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact (Category.comp_id e).symm ▸ he }
  hom_inv_id := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom_eq, id_hom_eq, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue
        (SimplicialPresheaf.Transformation.ofAction _ _) x ≫
      SimplicialPresheaf.Transformation.mapValue
        (SimplicialPresheaf.Transformation.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact Category.comp_id (𝟙 (F.value x).obj)
  inv_hom_id := by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    rw [comp_hom_eq, id_hom_eq, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue
        (SimplicialPresheaf.Transformation.ofAction _ _) x ≫
      SimplicialPresheaf.Transformation.mapValue
        (SimplicialPresheaf.Transformation.ofAction _ _) x = _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact Category.comp_id (𝟙 (F.value x).obj)

private def ofToIso (G : EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) :
    (toEnrichedFunctorDiagram B).obj ((ofEnrichedFunctorDiagram B).obj G) ≅ G where
  hom := EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ 𝟙 (G.toEnrichedFunctor.obj x)) (by
    intro x y
    have hmap : (toEnrichedFunctor (ofEnrichedFunctor G.toEnrichedFunctor)).map x y =
        G.toEnrichedFunctor.map x y := by
      have : Mono (MarkedSSet.sharpMapIncl (G.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj y)) :=
        inferInstance
      apply (cancel_mono (MarkedSSet.sharpMapIncl (G.toEnrichedFunctor.obj x)
        (G.toEnrichedFunctor.obj y))).1
      exact toEnrichedFunctor_map_incl (ofEnrichedFunctor G.toEnrichedFunctor) x y
    change (toEnrichedFunctor (ofEnrichedFunctor G.toEnrichedFunctor)).map x y ≫
        eHomWhiskerLeft SSet.{u} _ (𝟙 (G.toEnrichedFunctor.obj y)) =
      G.toEnrichedFunctor.map x y ≫
        eHomWhiskerRight SSet.{u} (𝟙 (G.toEnrichedFunctor.obj x)) _
    rw [hmap]
    exact (congrArg (G.toEnrichedFunctor.map x y ≫ ·)
        (eHomWhiskerLeft_id SSet.{u} (G.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj y))).trans
      ((Category.comp_id _).trans ((Category.comp_id _).symm.trans
        (congrArg (G.toEnrichedFunctor.map x y ≫ ·)
          (eHomWhiskerRight_id SSet.{u} (G.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj y)).symm))))
  inv := EnrichedFunctorCategory.homOfOrdinaryComponents (fun x ↦ 𝟙 (G.toEnrichedFunctor.obj x)) (by
    intro x y
    have hmap : (toEnrichedFunctor (ofEnrichedFunctor G.toEnrichedFunctor)).map x y =
        G.toEnrichedFunctor.map x y := by
      have : Mono (MarkedSSet.sharpMapIncl (G.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj y)) :=
        inferInstance
      apply (cancel_mono (MarkedSSet.sharpMapIncl (G.toEnrichedFunctor.obj x)
        (G.toEnrichedFunctor.obj y))).1
      exact toEnrichedFunctor_map_incl (ofEnrichedFunctor G.toEnrichedFunctor) x y
    change G.toEnrichedFunctor.map x y ≫
        eHomWhiskerLeft SSet.{u} _ (𝟙 (G.toEnrichedFunctor.obj y)) =
      (toEnrichedFunctor (ofEnrichedFunctor G.toEnrichedFunctor)).map x y ≫
        eHomWhiskerRight SSet.{u} (𝟙 (G.toEnrichedFunctor.obj x)) _
    rw [hmap]
    exact (congrArg (G.toEnrichedFunctor.map x y ≫ ·)
        (eHomWhiskerLeft_id SSet.{u} (G.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj y))).trans
      ((Category.comp_id _).trans ((Category.comp_id _).symm.trans
        (congrArg (G.toEnrichedFunctor.map x y ≫ ·)
          (eHomWhiskerRight_id SSet.{u} (G.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj y)).symm))))
  hom_inv_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    simp only [EnrichedFunctorCategory.component_comp,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_id]
    exact Category.comp_id (𝟙 (G.toEnrichedFunctor.obj x)))
  inv_hom_id := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    simp only [EnrichedFunctorCategory.component_comp,
      EnrichedFunctorCategory.component_homOfOrdinaryComponents,
      EnrichedFunctorCategory.component_id]
    exact Category.comp_id (𝟙 (G.toEnrichedFunctor.obj x)))

/-- Equivalence between `MarkedSimplicialPresheafDiagram B` and sharply enriched functors
`Bᵒᵖ ⟶ MarkedSSet`. -/
def enrichedFunctorEquivalence (B : SmallSimplicialCategory.{u}) :
    MarkedSimplicialPresheafDiagram B ≌ EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u} where
  functor := toEnrichedFunctorDiagram B
  inverse := ofEnrichedFunctorDiagram B
  unitIso := NatIso.ofComponents toOfIso (fun {F G} a ↦ by
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    change SimplicialPresheafDiagram.component (a.hom ≫ (toOfIso G).hom.hom) x =
      SimplicialPresheafDiagram.component ((toOfIso F).hom.hom ≫
        ((ofEnrichedFunctorDiagram B).map ((toEnrichedFunctorDiagram B).map a)).hom) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
    change SimplicialPresheafDiagram.component a.hom x ≫
        SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x =
      SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x ≫
        SimplicialPresheaf.Transformation.mapValue
          (SimplicialPresheaf.Transformation.ofAction _ _) x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    dsimp only [value]
    rw [Category.comp_id, Category.id_comp, toEnrichedFunctorDiagram_map_component, component_hom])
  counitIso := NatIso.ofComponents ofToIso (fun {F G} a ↦
    EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
      rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_comp]
      change EnrichedFunctorCategory.component
          ((toEnrichedFunctorDiagram B).map ((ofEnrichedFunctorDiagram B).map a)) x ≫
            EnrichedFunctorCategory.component (ofToIso G).hom x =
        EnrichedFunctorCategory.component (ofToIso F).hom x ≫
          EnrichedFunctorCategory.component a x
      have h1 : EnrichedFunctorCategory.component (ofToIso G).hom x =
          𝟙 (G.toEnrichedFunctor.obj x) := by
        dsimp only [ofToIso]
        exact EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x
      have h2 : EnrichedFunctorCategory.component (ofToIso F).hom x =
          𝟙 (F.toEnrichedFunctor.obj x) := by
        dsimp only [ofToIso]
        exact EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x
      rw [toEnrichedFunctorDiagram_map_component, h1, h2]
      apply MarkedSSet.hom_ext
      rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSSet.id_hom, MarkedSSet.id_hom,
        component_hom]
      have hval : SimplicialPresheafDiagram.component ((ofEnrichedFunctorDiagram B).map a).hom x.unop =
          (EnrichedFunctorCategory.component a x).hom := by
        cases x
        exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
      rw [hval]
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp F := EnrichedFunctorCategory.ordinaryComponent_ext (fun x ↦ by
    rw [EnrichedFunctorCategory.component_comp, EnrichedFunctorCategory.component_id]
    change EnrichedFunctorCategory.component ((toEnrichedFunctorDiagram B).map (toOfIso F).hom) x ≫
      EnrichedFunctorCategory.component (ofToIso ((toEnrichedFunctorDiagram B).obj F)).hom x =
      𝟙 (F.value x.unop)
    have h1 : EnrichedFunctorCategory.component
        (ofToIso ((toEnrichedFunctorDiagram B).obj F)).hom x = 𝟙 (F.value x.unop) := by
      dsimp only [ofToIso]
      exact EnrichedFunctorCategory.component_homOfOrdinaryComponents _ _ x
    rw [toEnrichedFunctorDiagram_map_component, h1]
    apply MarkedSSet.hom_ext
    rw [MarkedSSet.comp_hom, MarkedSSet.id_hom, component_hom]
    have hval : SimplicialPresheafDiagram.component (toOfIso F).hom.hom x.unop =
        𝟙 (F.value x.unop).obj :=
      SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x.unop
    rw [hval]
    exact Category.comp_id _)

instance (B : SmallSimplicialCategory.{u}) : (toEnrichedFunctorDiagram B).IsEquivalence :=
  (enrichedFunctorEquivalence B).isEquivalence_functor

instance hasLimitsOfSize (B : SmallSimplicialCategory.{u}) :
    HasLimitsOfSize.{u, u} (MarkedSimplicialPresheafDiagram B) where
  has_limits_of_shape J _ := by
    let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
    let (M : MarkedSSet.{u}) : (eCoyoneda SSet.{u} M).IsRightAdjoint :=
      (MarkedSSet.sharpEnrichedTensors.tensorParameterAdjunction M).isRightAdjoint
    let : Enriched.HasConicalLimitsOfShape J SSet.{u} MarkedSSet.{u} := ⟨fun _ ↦ {}⟩
    let : HasLimitsOfShape J (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) :=
      EnrichedFunctorCategory.hasLimitsOfShape_of_hasConicalLimits
    exact Adjunction.hasLimitsOfShape_of_equivalence (enrichedFunctorEquivalence B).functor

instance hasColimitsOfSize (B : SmallSimplicialCategory.{u}) :
    HasColimitsOfSize.{u, u} (MarkedSimplicialPresheafDiagram B) := by
  let : IsLocallyPresentable.{u} MarkedSSet.{u} := MarkedSSet.isLocallyPresentable
  let : IsLocallyPresentable.{u} (EnrichedFunctorCategory SSet.{u} Bᵒᵖ MarkedSSet.{u}) :=
    EnrichedFunctorCategory.isLocallyPresentable Bᵒᵖ
      MarkedSSet.sharpEnrichedTensors MarkedSSet.sharpEnrichedCotensors
  exact ⟨fun J _ ↦ Adjunction.hasColimitsOfShape_of_equivalence (enrichedFunctorEquivalence B).functor⟩

/-- Evaluation at an object of `B` (`evaluateAt`) preserves all small limits. -/
instance evaluateAt_preservesLimits (B : SmallSimplicialCategory.{u}) (x : B) :
    PreservesLimitsOfSize.{u, u} (evaluateAt (B := B) x) := by
  let : PreservesLimitsOfSize.{u, u}
      (EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := MarkedSSet.{u}) (op x)) :=
    (MarkedSSet.sharpEnrichedTensors.freeEvaluationAdjunction (C := Bᵒᵖ) (op x)).rightAdjoint_preservesLimits
  have heq : evaluateAt (B := B) x = toEnrichedFunctorDiagram B ⋙
      EnrichedFunctorCategory.evaluation (V := SSet.{u}) (C := Bᵒᵖ) (A := MarkedSSet.{u}) (op x) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {F G} a ↦ ?_)
    simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]
    change component a x =
      EnrichedFunctorCategory.component ((toEnrichedFunctorDiagram B).map a) (op x)
    rw [toEnrichedFunctorDiagram_map_component]
  rw [heq]
  infer_instance

end Equivalence

section SharpSimplicialStructure

/-- Underlying simplicial presheaf of `sharpDiagramTensor K F`. -/
@[expose] def sharpDiagramTensorPresheaf (K : SSet.{u}) (F : MarkedSimplicialPresheafDiagram B) :
    SimplicialPresheaf B where
  obj x := K ⊗ (F.value x.unop).obj
  map x y := curry
    (lift (fst _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ uncurry (F.diagram.presheaf.map x y)))
  map_id x := by
    rw [self_eId]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, MonoidalClosed.id_eq]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨k, v⟩, ⟨⟩⟩
    apply Prod.ext
    · rfl
    · have hid := F.diagram.presheaf.action_id x.unop
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hid d) v
  map_comp x y z := by
    rw [self_eComp]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, MonoidalClosed.comp_eq]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨⟨k, v⟩, a, b⟩
    let X := K ⊗ (F.value x.unop).obj
    let Y := K ⊗ (F.value y.unop).obj
    let Z := K ⊗ (F.value z.unop).obj
    let f₁ : X ⊗ (x ⟶[SSet.{u}] y) ⟶ Y :=
      lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ uncurry (F.diagram.presheaf.map x y))
    let f₂ : Y ⊗ (y ⟶[SSet.{u}] z) ⟶ Z :=
      lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ uncurry (F.diagram.presheaf.map y z))
    change (k, ((F.diagram.presheaf.action z.unop x.unop).app d)
        ⟨(eComp SSet.{u} x y z).app d ⟨a, b⟩, v⟩) =
      ((ihom.ev Y).app Z).app d
        ⟨((ihom.ev X).app Y).app d ⟨⟨k, v⟩, (curry f₁).app d a⟩, (curry f₂).app d b⟩
    rw [eval_curry f₁, eval_curry f₂]
    apply Prod.ext
    · rfl
    · have hcomp := F.diagram.presheaf.action_comp z.unop y.unop x.unop
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp d) ⟨b, a, v⟩

/-- Sharp tensoring of a marked diagram by a simplicial set `K`, computed objectwise as `K♯ ⊗ F(x)`. -/
@[expose] def sharpDiagramTensor (K : SSet.{u}) (F : MarkedSimplicialPresheafDiagram B) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨sharpDiagramTensorPresheaf K F⟩
  marked x := { e | e ≫ snd K (F.value x).obj ∈ F.marked x }
  const_mem x v := by
    change SSet.const v ≫ snd K (F.value x).obj ∈ F.marked x
    rw [SSet.const_comp]
    exact F.const_mem x v.2
  action_mem {x y} g {e} he := by
    change (sharpDiagramTensorPresheaf K F).translateSimplex g e ≫ snd K (F.value x).obj ∈ F.marked x
    have h : (sharpDiagramTensorPresheaf K F).translateSimplex g e ≫ snd K (F.value x).obj =
        F.diagram.presheaf.translateSimplex g (e ≫ snd K (F.value y).obj) := by
      rw [SimplicialPresheaf.translateSimplex_eq, SimplicialPresheaf.translateSimplex_eq]
      change (lift g e ≫ (β_ _ _).hom ≫ uncurry (curry _)) ≫ snd K (F.value x).obj = _
      rw [uncurry_curry, Category.assoc, Category.assoc, lift_snd]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
      rfl
    rw [h]
    exact F.action_mem g he

/-- Objectwise identification `(sharpDiagramTensor K F).value x ≅ sharp.obj K ⊗ F.value x`. -/
@[expose] def sharpDiagramTensorValueIso (K : SSet.{u}) (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    (sharpDiagramTensor K F).value x ≅ MarkedSSet.sharp.obj K ⊗ F.value x where
  hom := ⟨𝟙 (K ⊗ (F.value x).obj), fun he ↦ ⟨trivial, he⟩⟩
  inv := ⟨𝟙 (K ⊗ (F.value x).obj), fun he ↦ he.2⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
  inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _)

/-- Map of sharp diagram tensors induced by maps of parameters and diagrams. -/
def sharpDiagramTensorMap {K L : SSet.{u}} (k : K ⟶ L)
    {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) :
    sharpDiagramTensor K F ⟶ sharpDiagramTensor L G where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ k ⊗ₘ (component a x).hom) (fun x y ↦ by
      have hact (J : SSet.{u}) (H : MarkedSimplicialPresheafDiagram B) :
          (sharpDiagramTensor J H).diagram.presheaf.action x y =
            lift (snd _ _ ≫ fst J (H.value y).obj)
              (lift (fst _ _) (snd _ _ ≫ snd J (H.value y).obj) ≫ H.diagram.presheaf.action x y) := by
        change (β_ _ _).hom ≫ uncurry (curry _) = _
        rw [uncurry_curry]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, ⟨j, v⟩⟩
        rfl
      rw [hact K F, hact L G]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨m, ⟨j, v⟩⟩
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app
        (SimplicialPresheaf.Transformation.action_naturality
          (F := F.diagram.presheaf) (G := G.diagram.presheaf) a.hom x y) d) ⟨m, v⟩
      rw [component_hom, component_hom]
      exact Prod.ext rfl hnat)
  map_mem x e he := by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction _ _) x ∈ _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    change (e ≫ (k ⊗ₘ (component a x).hom)) ≫ snd L (G.value x).obj ∈ G.marked x
    rw [Category.assoc, tensorHom_snd, ← Category.assoc, component_hom]
    exact a.map_mem x he

@[simp]
theorem sharpDiagramTensorMap_component {K L : SSet.{u}} (k : K ⟶ L)
    {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (x : B) :
    (component (sharpDiagramTensorMap k a) x).hom = k ⊗ₘ (component a x).hom := by
  rw [component_hom]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ x

/-- The sharp tensor bifunctor `MarkedSimplicialPresheafDiagram B ⥤ SSet ⥤ MarkedSimplicialPresheafDiagram B`. -/
@[expose] def sharpDiagramTensorBifunctor (B : SmallSimplicialCategory.{u}) :
    MarkedSimplicialPresheafDiagram B ⥤ SSet.{u} ⥤ MarkedSimplicialPresheafDiagram B where
  obj F :=
    { obj K := sharpDiagramTensor K F
      map k := sharpDiagramTensorMap k (𝟙 F)
      map_id K := by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        rw [← component_hom, sharpDiagramTensorMap_component, component_hom, id_hom_eq,
          id_hom_eq, SimplicialPresheafDiagram.component_id, SimplicialPresheafDiagram.component_id]
        exact id_tensorHom_id K (F.value x).obj
      map_comp k₁ k₂ := by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        rw [← component_hom, sharpDiagramTensorMap_component, comp_hom_eq,
          SimplicialPresheafDiagram.component_comp,
          ← component_hom, ← component_hom, sharpDiagramTensorMap_component,
          sharpDiagramTensorMap_component, component_hom, id_hom_eq,
          SimplicialPresheafDiagram.component_id, tensorHom_comp_tensorHom]
        dsimp only [value]
        rw [Category.comp_id] }
  map a :=
    { app K := sharpDiagramTensorMap (𝟙 K) a
      naturality {K L} k := by
        apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
        rw [comp_hom_eq, comp_hom_eq,
          SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
        simp only [← component_hom, sharpDiagramTensorMap_component, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id]
        rw [component_hom, component_hom, component_hom, id_hom_eq, id_hom_eq,
          SimplicialPresheafDiagram.component_id, SimplicialPresheafDiagram.component_id]
        dsimp only [value]
        rw [Category.id_comp, Category.comp_id] }
  map_id F := by
    apply NatTrans.ext; funext K
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    dsimp only [NatTrans.id_app]
    rw [← component_hom, sharpDiagramTensorMap_component, component_hom, id_hom_eq, id_hom_eq,
      SimplicialPresheafDiagram.component_id, SimplicialPresheafDiagram.component_id]
    exact id_tensorHom_id K (F.value x).obj
  map_comp a b := by
    apply NatTrans.ext; funext K
    apply Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro x
    dsimp only [NatTrans.comp_app]
    rw [← component_hom, sharpDiagramTensorMap_component, comp_hom_eq,
      SimplicialPresheafDiagram.component_comp,
      ← component_hom, ← component_hom, sharpDiagramTensorMap_component,
      sharpDiagramTensorMap_component, tensorHom_comp_tensorHom, Category.comp_id,
      component_hom, component_hom, component_hom, comp_hom_eq,
      SimplicialPresheafDiagram.component_comp]

end SharpSimplicialStructure

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
