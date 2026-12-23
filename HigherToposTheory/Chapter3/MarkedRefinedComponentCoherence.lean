module

public import HigherToposTheory.Chapter3.MarkedRelativeRefinedValues
public import HigherToposTheory.Chapter3.MarkedSharpEnrichedReconstruction
import all HigherToposTheory.Chapter3.MarkedRelativeRefinedValues
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

private theorem component_eqToHom {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (h : F = G) (b : B) :
    component (eqToHom h) b = eqToHom (congrArg (fun J ↦ J.value b) h) := by
  subst G
  rw [eqToHom_refl, eqToHom_refl]
  exact (evaluate b).map_id F

private theorem component_restrict_eq {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
    {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (a : A) :
    component ((restrict i).map f) a = component f (i.obj a) := by
  apply MarkedSSet.hom_ext
  exact SimplicialPresheafDiagram.restrict_component i f.hom a

private theorem transport_sigma_hom {Y X : MarkedSSet.{u}}
    (d : Σ Z : MarkedSSet.{u}, Z ⟶ Y) (q : X ⟶ Y) (h : d = ⟨X, q⟩) :
    eqToHom (congrArg Sigma.fst h).symm ≫ d.2 = q := by
  subst d
  rw [eqToHom_refl, Category.id_comp]

variable {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
  (G : MarkedSimplicialPresheafDiagram B) (F : MarkedSimplicialPresheafDiagram A)
  (p : F ⟶ (restrict i).obj G)

private theorem relativeRefinement_restrictMap
    (hi : Function.Injective i.obj)
    {H : MarkedSimplicialPresheafDiagram B} (q : H ⟶ G) (e : (restrict i).obj H = F)
    (hObj : ∀ b, H.value b = (relativeRefinedValue i G F p b).1)
    (hMap : ∀ b, component q b = eqToHom (hObj b) ≫ (relativeRefinedValue i G F p b).2) :
    eqToHom e.symm ≫ (restrict i).map q = p := by
  apply marked_component_ext
  intro a
  change (evaluate a).map (eqToHom e.symm ≫ (restrict i).map q) = _
  rw [Functor.map_comp]
  change component (eqToHom e.symm) a ≫ component ((restrict i).map q) a = _
  rw [component_eqToHom, component_restrict_eq, hMap, ← Category.assoc, eqToHom_trans]
  exact transport_sigma_hom (relativeRefinedValue i G F p (i.obj a)) (component p a)
    (relativeRefinedValue_at_image i G F p hi a)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
