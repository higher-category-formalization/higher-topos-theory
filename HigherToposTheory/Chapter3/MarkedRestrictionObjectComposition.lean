module

public import HigherToposTheory.Chapter3.MarkedEnrichedObjectTransport
public import HigherToposTheory.Chapter3.MarkedSharpEnrichedReconstruction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory Limits SSet
open HigherToposTheory.NativeCoherentOpposite

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

/-- The composition of restrictions agrees on the original marked diagrams,
including their sharp enriched action. -/
theorem restrict_obj_comp_eq {A B C : SmallSimplicialCategory.{u}}
    (i : A ⟶ B) (j : B ⟶ C) (F : MarkedSimplicialPresheafDiagram C) :
    (restrict i).obj ((restrict j).obj F) = (restrict (i ≫ j)).obj F := by
  apply toSharpEnrichedFunctor_injective
  rw [toSharpEnrichedFunctor_restrict, toSharpEnrichedFunctor_restrict, toSharpEnrichedFunctor_restrict]
  have hi : opHom (i ≫ j) = opHom i ≫ opHom j := enrichedOp.map_comp i j
  rw [hi]
  exact (comp_enrichedFunctor_assoc (opHom i) (opHom j) (toSharpEnrichedFunctor F)).symm

/-- Restriction along the identity keeps the exact diagram. -/
theorem restrict_obj_id_eq {A : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram A) : (restrict (𝟙 A)).obj F = F := by
  apply toSharpEnrichedFunctor_injective
  rw [toSharpEnrichedFunctor_restrict]
  have he : opHom (𝟙 A) = 𝟙 (O A) := enrichedOp.map_id A
  rw [he]
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (𝟙 _ ≫ (toSharpEnrichedFunctor F).map x y) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The two literal restrictions to the overlap of the original span. -/
theorem restrict_obj_pushout_overlap {A B C P : SmallSimplicialCategory.{u}}
    {i : A ⟶ B} {j : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    (s : IsPushout i j l r) (H : MarkedSimplicialPresheafDiagram P) :
    (restrict i).obj ((restrict l).obj H) = (restrict j).obj ((restrict r).obj H) :=
  (restrict_obj_comp_eq i l H).trans ((congrArg (fun k ↦ (restrict k).obj H) s.w).trans
    (restrict_obj_comp_eq j r H).symm)

end HigherToposTheory.MarkedSimplicialPresheafDiagram
