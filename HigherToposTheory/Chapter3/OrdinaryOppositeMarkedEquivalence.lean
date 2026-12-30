module

public import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf

/-!
# Marked diagrams and marked presheaves on the discrete opposite category

For a small category `C`, the objectwise opposite `F ↦ F^{op}` of Notation 3.2.5.9 in
[HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215) is an equivalence from the
diagrams `C ⥤ MarkedSSet` to the enriched marked presheaves on the discrete simplicial category
`Cᵒᵖ`. The functor is `ordinaryOppositeMarkedPresheafFunctor`. An enriched presheaf on a discrete
simplicial category is determined by its values and by the action of the arrows of `C`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

variable {C : Type u} [SmallCategory C]

/-- The action of an arrow of `C` on an enriched marked presheaf. -/
private def arrowAction (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C)) {b a : C}
    (f : b ⟶ a) : D.value (op b) ⟶ D.value (op a) :=
  lift ((MarkedSSet.sharpHomEquiv (D.value (op b)) _).symm
      (SSet.const (show (@EnrichedCategory.Hom SSet.{u} _ _ (OrdinaryOppositeBase C) _
        (op a) (op b)) _⦋0⦌ from f.op))) (𝟙 _) ≫ D.action (op a) (op b)

set_option backward.isDefEq.respectTransparency false in
private theorem arrowAction_app (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C))
    {b a : C} (f : b ⟶ a) (d : SimplexCategoryᵒᵖ) (z : (D.value (op b)).obj.obj d) :
    (arrowAction D f).hom.app d z =
      (D.diagram.presheaf.action (op a) (op b)).app d ⟨f.op, z⟩ := by
  change (D.diagram.presheaf.action (op a) (op b)).app d ⟨_, z⟩ = _
  congr 2
  exact discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ) (x := op a) (y := op b) _ f.op

set_option backward.isDefEq.respectTransparency false in
/-- The marked diagram on `C` whose objectwise opposite is a given enriched presheaf. -/
private def oppositeDiagram (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C)) :
    C ⥤ MarkedSSet.{u} where
  obj c := (D.value (op c)).op
  map f := MarkedSSet.opMap (arrowAction D f)
  map_id c := by
    have h : arrowAction D (𝟙 c) = 𝟙 _ := by
      apply MarkedSSet.hom_ext
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      exact (arrowAction_app D (𝟙 c) d z).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (D.diagram.presheaf.action_id (op c)) d) z)
    rw [h]
    exact MarkedSSet.oppositeFunctor.map_id _
  map_comp {a b c} f g := by
    have h : arrowAction D (f ≫ g) = arrowAction D f ≫ arrowAction D g := by
      apply MarkedSSet.hom_ext
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      refine (arrowAction_app D (f ≫ g) d z).trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (D.diagram.presheaf.action_comp (op c) (op b) (op a)) d)
          ⟨g.op, f.op, z⟩).trans ?_)
      refine Eq.trans ?_ (arrowAction_app D g d _).symm
      exact congrArg (fun t ↦ (D.diagram.presheaf.action (op c) (op b)).app d ⟨g.op, t⟩)
        (arrowAction_app D f d z).symm
    rw [h]
    exact MarkedSSet.oppositeFunctor.map_comp _ _

set_option backward.isDefEq.respectTransparency false in
private theorem opOpHom_action (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C))
    (x y : OrdinaryOppositeBase C) :
    (ordinaryOppositePresheaf (oppositeDiagram D ⋙ MarkedSSet.forget)).action x y ≫
        (MarkedSSet.opOpHom (D.value x)).hom =
      (x ⟶[SSet.{u}] y) ◁ (MarkedSSet.opOpHom (D.value y)).hom ≫
        D.diagram.presheaf.action x y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, z⟩
  let f : (show Cᵒᵖ from y).unop ⟶ (show Cᵒᵖ from x).unop :=
    (show (show Cᵒᵖ from x) ⟶ (show Cᵒᵖ from y) from k).unop
  have hl := ordinaryOppositePresheaf_action_app (oppositeDiagram D ⋙ MarkedSSet.forget) _ _ f z
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.opFunctorCompOpFunctorIso.hom.naturality (arrowAction D f).hom) d) z
  exact (congrArg ((MarkedSSet.opOpHom (D.value x)).hom.app d) hl).trans
    (hn.trans (arrowAction_app D f d _))

set_option backward.isDefEq.respectTransparency false in
private theorem opOpInv_action (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C))
    (x y : OrdinaryOppositeBase C) :
    D.diagram.presheaf.action x y ≫ (MarkedSSet.opOpInv (D.value x)).hom =
      (x ⟶[SSet.{u}] y) ◁ (MarkedSSet.opOpInv (D.value y)).hom ≫
        (ordinaryOppositePresheaf (oppositeDiagram D ⋙ MarkedSSet.forget)).action x y := by
  have hx : (MarkedSSet.opOpHom (D.value x)).hom ≫ (MarkedSSet.opOpInv (D.value x)).hom = 𝟙 _ :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.opOpIso (D.value x)).hom_inv_id
  have hy : (MarkedSSet.opOpInv (D.value y)).hom ≫ (MarkedSSet.opOpHom (D.value y)).hom = 𝟙 _ :=
    congrArg MarkedSSet.Hom.hom (MarkedSSet.opOpIso (D.value y)).inv_hom_id
  have h := congrArg (fun k ↦ (x ⟶[SSet.{u}] y) ◁ (MarkedSSet.opOpInv (D.value y)).hom ≫ k ≫
    (MarkedSSet.opOpInv (D.value x)).hom) (opOpHom_action D x y)
  simp only [Category.assoc] at h
  erw [hx, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp_assoc, hy,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h.symm

private def oppositeDiagramHom (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C)) :
    (ordinaryOppositePresheaf (oppositeDiagram D ⋙ MarkedSSet.forget)).Transformation
      D.diagram.presheaf :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ (MarkedSSet.opOpHom (D.value x)).hom)
    (opOpHom_action D)

private def oppositeDiagramInv (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C)) :
    D.diagram.presheaf.Transformation
      (ordinaryOppositePresheaf (oppositeDiagram D ⋙ MarkedSSet.forget)) :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ (MarkedSSet.opOpInv (D.value x)).hom)
    (opOpInv_action D)

private theorem oppositeDiagramHom_mapValue
    (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C)) (x : OrdinaryOppositeBase C) :
    (oppositeDiagramHom D).mapValue x = (MarkedSSet.opOpHom (D.value x)).hom :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ (opOpHom_action D) x

private theorem oppositeDiagramInv_mapValue
    (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C)) (x : OrdinaryOppositeBase C) :
    (oppositeDiagramInv D).mapValue x = (MarkedSSet.opOpInv (D.value x)).hom :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ (opOpInv_action D) x

set_option backward.isDefEq.respectTransparency false in
private def oppositeDiagramIso (D : MarkedSimplicialPresheafDiagram (OrdinaryOppositeBase C)) :
    ordinaryOppositeMarkedPresheaf (oppositeDiagram D) ≅ D where
  hom := ⟨oppositeDiagramHom D, fun x e he ↦
    (congrArg (fun k ↦ e ≫ k ∈ D.marked x) (oppositeDiagramHom_mapValue D x)).mpr
      ((MarkedSSet.opOpHom (D.value x)).map_mem he)⟩
  inv := ⟨oppositeDiagramInv D, fun x e he ↦
    (congrArg (fun k ↦ e ≫ k ∈ (D.value x).op.op.marked) (oppositeDiagramInv_mapValue D x)).mpr
      ((MarkedSSet.opOpInv (D.value x)).map_mem he)⟩
  hom_inv_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
      (Eq.trans ?_ (SimplicialPresheafDiagram.component_id _ x).symm)
    exact (congrArg₂ (· ≫ ·) (oppositeDiagramHom_mapValue D x)
      (oppositeDiagramInv_mapValue D x)).trans
        (congrArg MarkedSSet.Hom.hom (MarkedSSet.opOpIso (D.value x)).hom_inv_id)
  inv_hom_id := by
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    refine (SimplicialPresheafDiagram.component_comp _ _ x).trans
      (Eq.trans ?_ (SimplicialPresheafDiagram.component_id _ x).symm)
    exact (congrArg₂ (· ≫ ·) (oppositeDiagramInv_mapValue D x)
      (oppositeDiagramHom_mapValue D x)).trans
        (congrArg MarkedSSet.Hom.hom (MarkedSSet.opOpIso (D.value x)).inv_hom_id)

private instance : MarkedSSet.oppositeFunctor.{u}.IsEquivalence :=
  MarkedSSet.oppositeEquivalence.isEquivalence_functor

/-- The component at `c` of a map induced by a natural transformation is its opposite. -/
theorem component_ordinaryOppositeMarkedPresheafFunctor_map {F G : C ⥤ MarkedSSet.{u}}
    (η : F ⟶ G) (c : C) :
    MarkedSimplicialPresheafDiagram.component
      ((ordinaryOppositeMarkedPresheafFunctor C).map η) (op c) =
        MarkedSSet.oppositeFunctor.map (η.app c) :=
  MarkedSSet.hom_ext (ordinaryOppositeMarkedPresheafMap_component η c)

set_option backward.isDefEq.respectTransparency false in
/-- The components of an enriched map between objectwise opposites commute with the arrows. -/
private theorem opMap_comp_component {F G : C ⥤ MarkedSSet.{u}}
    (a : ordinaryOppositeMarkedPresheaf F ⟶ ordinaryOppositeMarkedPresheaf G)
    {b c : C} (f : b ⟶ c) :
    MarkedSSet.opMap (F.map f) ≫ MarkedSimplicialPresheafDiagram.component a (op c) =
      MarkedSimplicialPresheafDiagram.component a (op b) ≫ MarkedSSet.opMap (G.map f) := by
  apply MarkedSSet.hom_ext
  rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.component_hom]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (SimplicialPresheaf.Transformation.action_naturality a.hom (op c) (op b)) d) ⟨f.op, z⟩
  have hl := ordinaryOppositePresheaf_action_app (F ⋙ MarkedSSet.forget) c b f z
  have hr := ordinaryOppositePresheaf_action_app (G ⋙ MarkedSSet.forget) c b f
    ((SimplicialPresheafDiagram.component a.hom (op b)).app d z)
  exact (congrArg ((SimplicialPresheafDiagram.component a.hom (op c)).app d) hl).symm.trans
    (h.trans hr)

/-- Taking objectwise opposites identifies the marked diagrams on `C` with the enriched marked
presheaves on the discrete simplicial category `Cᵒᵖ`. -/
instance ordinaryOppositeMarkedPresheafFunctor_isEquivalence :
    (ordinaryOppositeMarkedPresheafFunctor C).IsEquivalence where
  faithful :=
    { map_injective := fun {F G η θ} h ↦ by
        ext c : 2
        apply MarkedSSet.oppositeFunctor.map_injective
        rw [← component_ordinaryOppositeMarkedPresheafFunctor_map, h,
          component_ordinaryOppositeMarkedPresheafFunctor_map] }
  full :=
    { map_surjective := fun {F G} a ↦ by
        let k (c : C) : MarkedSSet.oppositeFunctor.obj (F.obj c) ⟶
            MarkedSSet.oppositeFunctor.obj (G.obj c) :=
          MarkedSimplicialPresheafDiagram.component a (op c)
        let η : F ⟶ G :=
          { app := fun c ↦ MarkedSSet.oppositeFunctor.preimage (k c)
            naturality := fun b c f ↦ by
              apply MarkedSSet.oppositeFunctor.map_injective
              rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
              exact opMap_comp_component a f }
        refine ⟨η, ?_⟩
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        apply SimplicialPresheafDiagram.hom_ext
        intro x
        have h := (component_ordinaryOppositeMarkedPresheafFunctor_map η
          (show Cᵒᵖ from x).unop).trans (MarkedSSet.oppositeFunctor.map_preimage (k _))
        exact ((MarkedSimplicialPresheafDiagram.component_hom _ x).symm.trans
          (congrArg MarkedSSet.Hom.hom h)).trans
            (MarkedSimplicialPresheafDiagram.component_hom a x) }
  essSurj := ⟨fun D ↦ ⟨oppositeDiagram D, ⟨oppositeDiagramIso D⟩⟩⟩

end

end HigherToposTheory.RelativeNerve
