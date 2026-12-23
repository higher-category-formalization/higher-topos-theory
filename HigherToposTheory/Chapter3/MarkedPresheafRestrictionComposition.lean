module

public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel

public section

open CategoryTheory CategoryTheory.EnrichedCategory MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)

private def restrictionCompositionHom (F : MarkedSimplicialPresheafDiagram D) :
    (restrict (j ≫ i)).obj F ⟶ (restrict j).obj ((restrict i).obj F) :=
  ofMarkedComponents (fun x ↦ 𝟙 (F.value (i.obj (j.obj x)))) (fun x y ↦ by
    let H := sharpHom x y
    let U := F.value (i.obj (j.obj y))
    let V := F.value (i.obj (j.obj x))
    change ((restrict (j ≫ i)).obj F).action x y ≫ 𝟙 V =
      H ◁ 𝟙 U ≫ ((restrict j).obj ((restrict i).obj F)).action x y
    rw [markedAction_restrict (j ≫ i), markedAction_restrict j, markedAction_restrict i]
    let f := j.map x y
    let g := i.map (j.obj x) (j.obj y)
    let a := F.action (i.obj (j.obj x)) (i.obj (j.obj y))
    change (sharp.map (f ≫ g) ▷ U ≫ a) ≫ 𝟙 V =
      H ◁ 𝟙 U ≫ sharp.map f ▷ U ≫ sharp.map g ▷ U ≫ a
    rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Functor.map_comp, MonoidalCategory.comp_whiskerRight, Category.assoc])

private theorem restrictionCompositionHom_component (F : MarkedSimplicialPresheafDiagram D) (x : A) :
    component (restrictionCompositionHom i j F) x = 𝟙 (F.value (i.obj (j.obj x))) :=
  component_ofMarkedComponents _ _ x

/-- Composition of the original marked restrictions is identified by
the identity at every original coefficient. -/
def markedRestrictionCompositionIso : restrict (j ≫ i) ≅ restrict i ⋙ restrict j :=
  NatIso.ofComponents (fun F ↦ by
    let f := restrictionCompositionHom i j F
    have : IsIso f := isIso_of_markedComponents f (fun x ↦
      (restrictionCompositionHom_component i j F x).symm ▸ inferInstanceAs (IsIso (𝟙 (F.value (i.obj (j.obj x))))))
    exact asIso f) (fun {F G} f ↦ by
    apply marked_component_ext
    intro x
    let E := evaluate x
    change E.map (_ ≫ _) = E.map (_ ≫ _)
    rw [E.map_comp, E.map_comp]
    change component ((restrict (j ≫ i)).map f) x ≫ component (restrictionCompositionHom i j G) x =
      component (restrictionCompositionHom i j F) x ≫ component ((restrict j).map ((restrict i).map f)) x
    rw [restrictionCompositionHom_component, restrictionCompositionHom_component, markedRestrict_component,
      markedRestrict_component, markedRestrict_component]
    change component f (i.obj (j.obj x)) ≫ 𝟙 _ = 𝟙 _ ≫ component f (i.obj (j.obj x))
    rw [Category.comp_id, Category.id_comp])

/-- The relabeling comparison uses the unchanged original marked
coefficient at each point. -/
private theorem markedRestrictionCompositionIso_component (F : MarkedSimplicialPresheafDiagram D) (x : A) :
    component ((markedRestrictionCompositionIso i j).hom.app F) x = 𝟙 (F.value (i.obj (j.obj x))) :=
  restrictionCompositionHom_component i j F x

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
