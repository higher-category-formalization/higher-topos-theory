module

public import HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

private theorem action_id_marked (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    (λ_ (F.value x)).inv ≫ sharpId x ▷ F.value x ≫ F.action x x = 𝟙 _ :=
  MarkedSSet.hom_ext (F.diagram.presheaf.action_id x)

private theorem action_comp_marked (F : MarkedSimplicialPresheafDiagram B) (x y z : B) :
    (α_ (sharpHom x y) (sharpHom y z) (F.value z)).inv ≫
      sharpComp x y z ▷ F.value z ≫ F.action x z =
    sharpHom x y ◁ F.action y z ≫ F.action x y :=
  MarkedSSet.hom_ext (F.diagram.presheaf.action_comp x y z)

private abbrev presheafOfMarkedActions (V : B → MarkedSSet.{u})
    (a : ∀ x y, sharpHom x y ⊗ V y ⟶ V x)
    (ha : ∀ x, (λ_ (V x)).inv ≫ sharpId x ▷ V x ≫ a x x = 𝟙 _)
    (hc : ∀ x y z, (α_ (sharpHom x y) (sharpHom y z) (V z)).inv ≫
      sharpComp x y z ▷ V z ≫ a x z = sharpHom x y ◁ a y z ≫ a x y) :
    SimplicialPresheaf B :=
  SimplicialPresheaf.ofAction (fun x ↦ (V x).obj) (fun x y ↦ (a x y).hom)
    (fun x ↦ congrArg MarkedSSet.Hom.hom (ha x)) (fun x y z ↦ congrArg MarkedSSet.Hom.hom (hc x y z))

private def diagramOfMarkedActions (V : B → MarkedSSet.{u})
    (a : ∀ x y, sharpHom x y ⊗ V y ⟶ V x)
    (ha : ∀ x, (λ_ (V x)).inv ≫ sharpId x ▷ V x ≫ a x x = 𝟙 _)
    (hc : ∀ x y z, (α_ (sharpHom x y) (sharpHom y z) (V z)).inv ≫
      sharpComp x y z ▷ V z ≫ a x z = sharpHom x y ◁ a y z ≫ a x y) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨presheafOfMarkedActions V a ha hc⟩
  marked x := (V x).marked
  const_mem x := (V x).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq]
    change lift g e ≫ (presheafOfMarkedActions V a ha hc).action x y ∈ (V x).marked
    rw [SimplicialPresheaf.ofAction_action]
    have hm : lift g e ∈ (sharpHom x y ⊗ V y).marked := by
      change (lift g e ≫ fst _ _ ∈ Set.univ) ∧ (lift g e ≫ snd _ _ ∈ (V y).marked)
      exact ⟨trivial, by rwa [lift_snd]⟩
    exact (a x y).map_mem hm

private theorem diagramOfMarkedActions_action (V : B → MarkedSSet.{u})
    (a : ∀ x y, sharpHom x y ⊗ V y ⟶ V x)
    (ha : ∀ x, (λ_ (V x)).inv ≫ sharpId x ▷ V x ≫ a x x = 𝟙 _)
    (hc : ∀ x y z, (α_ (sharpHom x y) (sharpHom y z) (V z)).inv ≫
      sharpComp x y z ▷ V z ≫ a x z = sharpHom x y ◁ a y z ≫ a x y) (x y : B) :
    (diagramOfMarkedActions V a ha hc).action x y = a x y := by
  apply MarkedSSet.hom_ext
  change (presheafOfMarkedActions V a ha hc).action x y = (a x y).hom
  exact SimplicialPresheaf.ofAction_action (fun z ↦ (V z).obj) (fun z t ↦ (a z t).hom) _ _ x y

section Limits

variable {J : Type v} [Category.{w} J] [HasLimitsOfShape J MarkedSSet.{u}]
  (D : J ⥤ MarkedSimplicialPresheafDiagram B)

private abbrev limVal (x : B) := limit (D ⋙ evaluate x)

private abbrev limπ (x : B) (j : J) := limit.π (D ⋙ evaluate x) j

private def limActionCone (x y : B) : Cone (D ⋙ evaluate x) where
    pt := sharpHom x y ⊗ limVal D y
    π := {
      app j := sharpHom x y ◁ limπ D y j ≫ (D.obj j).action x y
      naturality j k f := by
        change 𝟙 _ ≫ _ = (sharpHom x y ◁ limπ D y j ≫ (D.obj j).action x y) ≫
          component (D.map f) x
        rw [Category.id_comp, Category.assoc, marked_component_action, ← whiskerLeft_comp_assoc]
        exact congrArg (fun v ↦ sharpHom x y ◁ v ≫ (D.obj k).action x y)
          (limit.w (D ⋙ evaluate y) f).symm }

private def limAction (x y : B) : sharpHom x y ⊗ limVal D y ⟶ limVal D x :=
  limit.lift _ (limActionCone D x y)

private theorem limAction_π (x y : B) (j : J) :
    limAction D x y ≫ limπ D x j = sharpHom x y ◁ limπ D y j ≫ (D.obj j).action x y :=
  limit.lift_π (limActionCone D x y) j

private theorem limAction_id (x : B) :
    (λ_ (limVal D x)).inv ≫ sharpId x ▷ limVal D x ≫ limAction D x x = 𝟙 _ := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, limAction_π, Category.id_comp,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  exact congrArg (limπ D x j ≫ ·) (action_id_marked (D.obj j) x) |>.trans (Category.comp_id _)

private theorem limAction_comp (x y z : B) :
    (α_ (sharpHom x y) (sharpHom y z) (limVal D z)).inv ≫
      sharpComp x y z ▷ limVal D z ≫ limAction D x z =
    sharpHom x y ◁ limAction D y z ≫ limAction D x y := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, limAction_π, ← whiskerLeft_comp_assoc]
  rw [whiskerLeft_comp_assoc, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  exact congrArg (sharpHom x y ◁ sharpHom y z ◁ limπ D z j ≫ ·) (action_comp_marked (D.obj j) x y z)

private abbrev limDiagram :=
  diagramOfMarkedActions (limVal D) (limAction D) (limAction_id D) (limAction_comp D)

private def limDiagramLeg (j : J) : limDiagram D ⟶ D.obj j :=
  ofMarkedComponents (F := limDiagram D) (G := D.obj j) (fun x ↦ limπ D x j)
    (fun x y ↦ by rw [diagramOfMarkedActions_action, limAction_π])

private theorem limDiagramLeg_component (j : J) (x : B) :
    component (limDiagramLeg D j) x = limπ D x j :=
  component_ofMarkedComponents (F := limDiagram D) (G := D.obj j) _ _ x

private def limDiagramCone : Cone D where
  pt := limDiagram D
  π := {
    app := limDiagramLeg D
    naturality j k f := by
      change 𝟙 _ ≫ limDiagramLeg D k = limDiagramLeg D j ≫ D.map f
      rw [Category.id_comp]
      apply marked_component_ext
      intro x
      change component (limDiagramLeg D k) x = (evaluate x).map (limDiagramLeg D j ≫ D.map f)
      rw [Functor.map_comp]
      change component (limDiagramLeg D k) x = component (limDiagramLeg D j) x ≫
        (D ⋙ evaluate x).map f
      rw [limDiagramLeg_component, limDiagramLeg_component]
      exact (limit.w (D ⋙ evaluate x) f).symm }

private theorem limDiagramCone_π (j : J) (x : B) :
    component ((limDiagramCone D).π.app j) x = limπ D x j :=
  limDiagramLeg_component D j x

private def limDiagramMap (c : Cone D) : c.pt ⟶ (limDiagramCone D).pt :=
  ofMarkedComponents (F := c.pt) (G := limDiagram D)
    (fun x ↦ limit.lift (D ⋙ evaluate x) ((evaluate x).mapCone c)) (fun x y ↦ by
      rw [diagramOfMarkedActions_action]
      apply limit.hom_ext
      intro j
      rw [Category.assoc, limit.lift_π, Category.assoc, limAction_π, ← whiskerLeft_comp_assoc,
        limit.lift_π]
      exact marked_component_action (c.π.app j) x y)

private def limDiagramIsLimit : IsLimit (limDiagramCone D) where
  lift := limDiagramMap D
  fac c j := by
    apply marked_component_ext
    intro x
    change (evaluate x).map (_ ≫ _) = _
    rw [Functor.map_comp, show (evaluate x).map ((limDiagramCone D).π.app j) = limπ D x j from
      limDiagramCone_π D j x]
    change component (limDiagramMap D c) x ≫ _ = _
    rw [limDiagramMap, component_ofMarkedComponents]
    exact limit.lift_π _ _
  uniq c m hm := by
    apply marked_component_ext
    intro x
    apply limit.hom_ext
    intro j
    rw [limDiagramMap, component_ofMarkedComponents, limit.lift_π]
    change component m x ≫ limπ D x j = _
    rw [← limDiagramCone_π D j x]
    change (evaluate x).map m ≫ (evaluate x).map ((limDiagramCone D).π.app j) =
      (evaluate x).map (c.π.app j)
    rw [← Functor.map_comp, hm]

/-- Limits in the original marked diagram category are given by the marked
limits of their values. -/
theorem hasLimitsOfShape_of_markedValues :
    HasLimitsOfShape J (MarkedSimplicialPresheafDiagram B) where
  has_limit D := ⟨⟨limDiagramCone D, limDiagramIsLimit D⟩⟩

end Limits

section Colimits

variable {J : Type v} [Category.{w} J] [HasColimitsOfShape J MarkedSSet.{u}]
  (D : J ⥤ MarkedSimplicialPresheafDiagram B)

private abbrev colimVal (x : B) := colimit (D ⋙ evaluate x)

private abbrev colimι (x : B) (j : J) := colimit.ι (D ⋙ evaluate x) j

private def colimActionCocone (x y : B) :
    Cocone ((D ⋙ evaluate y) ⋙ tensorLeft (sharpHom x y)) where
  pt := colimVal D x
  ι := {
    app j := (D.obj j).action x y ≫ colimι D x j
    naturality j k f := by
      change (sharpHom x y ◁ component (D.map f) y) ≫
        ((D.obj k).action x y ≫ colimι D x k) = (D.obj j).action x y ≫ colimι D x j ≫ 𝟙 _
      rw [Category.comp_id, ← Category.assoc, ← marked_component_action, Category.assoc]
      exact congrArg ((D.obj j).action x y ≫ ·) (colimit.w (D ⋙ evaluate x) f) }

private def colimAction (x y : B) : sharpHom x y ⊗ colimVal D y ⟶ colimVal D x :=
  (isColimitOfPreserves (tensorLeft (sharpHom x y)) (colimit.isColimit (D ⋙ evaluate y))).desc
    (colimActionCocone D x y)

private theorem colimAction_ι (x y : B) (j : J) :
    sharpHom x y ◁ colimι D y j ≫ colimAction D x y =
      (D.obj j).action x y ≫ colimι D x j :=
  (isColimitOfPreserves (tensorLeft (sharpHom x y)) (colimit.isColimit (D ⋙ evaluate y))).fac
    (colimActionCocone D x y) j

private theorem colimAction_id (x : B) :
    (λ_ (colimVal D x)).inv ≫ sharpId x ▷ colimVal D x ≫ colimAction D x x = 𝟙 _ := by
  apply colimit.hom_ext
  intro j
  rw [Category.comp_id, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, colimAction_ι]
  exact (action_id_marked (D.obj j) x =≫ colimι D x j).trans (Category.id_comp _)

private theorem colimAction_comp (x y z : B) :
    (α_ (sharpHom x y) (sharpHom y z) (colimVal D z)).inv ≫
      sharpComp x y z ▷ colimVal D z ≫ colimAction D x z =
    sharpHom x y ◁ colimAction D y z ≫ colimAction D x y := by
  let E := tensorLeft (sharpHom y z) ⋙ tensorLeft (sharpHom x y)
  apply (isColimitOfPreserves E (colimit.isColimit (D ⋙ evaluate z))).hom_ext
  intro j
  change (sharpHom x y ◁ sharpHom y z ◁ colimι D z j) ≫ _ =
    (sharpHom x y ◁ sharpHom y z ◁ colimι D z j) ≫ _
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, colimAction_ι,
    ← whiskerLeft_comp_assoc, colimAction_ι, whiskerLeft_comp_assoc, colimAction_ι]
  exact action_comp_marked (D.obj j) x y z =≫ colimι D x j

private abbrev colimDiagram :=
  diagramOfMarkedActions (colimVal D) (colimAction D) (colimAction_id D) (colimAction_comp D)

private def colimDiagramLeg (j : J) : D.obj j ⟶ colimDiagram D :=
  ofMarkedComponents (F := D.obj j) (G := colimDiagram D) (fun x ↦ colimι D x j)
    (fun x y ↦ by rw [diagramOfMarkedActions_action, colimAction_ι])

private theorem colimDiagramLeg_component (j : J) (x : B) :
    component (colimDiagramLeg D j) x = colimι D x j :=
  component_ofMarkedComponents (F := D.obj j) (G := colimDiagram D) _ _ x

private def colimDiagramCocone : Cocone D where
  pt := colimDiagram D
  ι := {
    app := colimDiagramLeg D
    naturality j k f := by
      change D.map f ≫ colimDiagramLeg D k = colimDiagramLeg D j ≫ 𝟙 _
      rw [Category.comp_id]
      apply marked_component_ext
      intro x
      change (evaluate x).map (D.map f ≫ colimDiagramLeg D k) = component (colimDiagramLeg D j) x
      rw [Functor.map_comp]
      change (D ⋙ evaluate x).map f ≫ component (colimDiagramLeg D k) x =
        component (colimDiagramLeg D j) x
      rw [colimDiagramLeg_component, colimDiagramLeg_component]
      exact colimit.w (D ⋙ evaluate x) f }

private theorem colimDiagramCocone_ι (j : J) (x : B) :
    component ((colimDiagramCocone D).ι.app j) x = colimι D x j :=
  colimDiagramLeg_component D j x

private def colimDiagramMap (c : Cocone D) : (colimDiagramCocone D).pt ⟶ c.pt :=
  ofMarkedComponents (F := colimDiagram D) (G := c.pt)
    (fun x ↦ colimit.desc (D ⋙ evaluate x) ((evaluate x).mapCocone c)) (fun x y ↦ by
      rw [diagramOfMarkedActions_action]
      apply (isColimitOfPreserves (tensorLeft (sharpHom x y)) (colimit.isColimit (D ⋙ evaluate y))).hom_ext
      intro j
      change (sharpHom x y ◁ colimι D y j) ≫ _ = (sharpHom x y ◁ colimι D y j) ≫ _
      rw [← Category.assoc, colimAction_ι, Category.assoc, colimit.ι_desc, ← whiskerLeft_comp_assoc,
        colimit.ι_desc]
      exact marked_component_action (c.ι.app j) x y)

private def colimDiagramIsColimit : IsColimit (colimDiagramCocone D) where
  desc := colimDiagramMap D
  fac c j := by
    apply marked_component_ext
    intro x
    change (evaluate x).map (_ ≫ _) = _
    rw [Functor.map_comp, show (evaluate x).map ((colimDiagramCocone D).ι.app j) = colimι D x j from
      colimDiagramCocone_ι D j x]
    change _ ≫ component (colimDiagramMap D c) x = _
    rw [colimDiagramMap, component_ofMarkedComponents]
    exact colimit.ι_desc _ _
  uniq c m hm := by
    apply marked_component_ext
    intro x
    apply colimit.hom_ext
    intro j
    rw [colimDiagramMap, component_ofMarkedComponents, colimit.ι_desc]
    change colimι D x j ≫ component m x = _
    rw [← colimDiagramCocone_ι D j x]
    change (evaluate x).map ((colimDiagramCocone D).ι.app j) ≫ (evaluate x).map m =
      (evaluate x).map (c.ι.app j)
    rw [← Functor.map_comp, hm]

/-- Colimits in the original marked diagram category are given by the marked
colimits of their values. -/
theorem hasColimitsOfShape_of_markedValues :
    HasColimitsOfShape J (MarkedSimplicialPresheafDiagram B) where
  has_colimit D := ⟨⟨colimDiagramCocone D, colimDiagramIsColimit D⟩⟩

end Colimits


end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
