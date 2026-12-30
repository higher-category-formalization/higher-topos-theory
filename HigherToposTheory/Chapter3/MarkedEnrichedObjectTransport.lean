module

public import HigherToposTheory.Chapter3.MarkedSmallSharpImage
import all HigherToposTheory.Chapter3.MarkedSmallSharpImage

public section

open CategoryTheory SSet

universe u v w t

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Type u} {Y : Type v}
  [EnrichedCategory SSet.{u} X] [EnrichedCategory SSet.{u} Y]

/-- Present an enriched functor with a chosen propositionally equal
object function and transport all of its original Hom maps. -/
def transportEnrichedObjects (F : EnrichedFunctor SSet.{u} X Y) (g : X → Y)
    (h : ∀ x, F.obj x = g x) : EnrichedFunctor SSet.{u} X Y where
  obj := g
  map x y := F.map x y ≫ eqToHom (by rw [h, h])
  map_id x := transportEnrichedId F x (g x) (h x)
  map_comp x y z := transportEnrichedComp F x y z (g x) (g y) (g z) (h x) (h y) (h z)

@[simp] theorem transportEnrichedObjects_eq (F : EnrichedFunctor SSet.{u} X Y)
    (g : X → Y) (h : ∀ x, F.obj x = g x) :
    transportEnrichedObjects F g h = F := by
  refine EnrichedFunctor.ext _ (fun x ↦ (h x).symm) (fun x y ↦ ?_)
  change (F.map x y ≫ eqToHom (by rw [h, h])) ≫
    eqToHom (congrArg₂ (fun a b : Y ↦ a ⟶[SSet.{u}] b) (h x).symm (h y).symm) = F.map x y
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem comp_enrichedFunctor_assoc {Z : Type w} {W : Type t}
    [EnrichedCategory SSet.{u} Z] [EnrichedCategory SSet.{u} W]
    (f : EnrichedFunctor SSet.{u} X Y) (g : EnrichedFunctor SSet.{u} Y Z)
    (k : EnrichedFunctor SSet.{u} Z W) :
    (f.comp SSet.{u} g).comp SSet.{u} k = f.comp SSet.{u} (g.comp SSet.{u} k) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  exact Category.assoc _ _ _

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
