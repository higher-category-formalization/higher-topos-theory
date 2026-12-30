module

public import HigherToposTheory.Chapter3.MarkedRelativeLabelCategory
public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter3.MarkedDiagramHomLiftingObject
import all HigherToposTheory.Chapter3.RelativeSimplicialCategoryAction
import all HigherToposTheory.Chapter3.SharpRightAnodyne
import all HigherToposTheory.Chapter3.MarkedInternalHom
import all Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite

public section

open CategoryTheory CategoryTheory.EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}}

private theorem sharpFamily_sharpAction {K : SSet.{u}} {X Y : MarkedSSet.{u}}
    (a : MarkedSSet.sharp.obj K ⊗ X ⟶ Y) : sharpFamily K X Y (sharpAction a) = a := by
  rw [sharpFamily_apply, sharpCoreAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change (β_ (MarkedSSet.sharp.obj K) X).hom ≫ uncurry
    ((sharpHomEquivMarkedCore _ _).symm ((sharpHomEquivMarkedCore _ _) (curryHom
      ((β_ X (MarkedSSet.sharp.obj K)).hom ≫ a)))) = a
  rw [Equiv.symm_apply_apply]
  let β := (β_ (MarkedSSet.sharp.obj K) X).hom
  let γ := (β_ X (MarkedSSet.sharp.obj K)).hom
  change β ≫ uncurryHom (curryHom (γ ≫ a)) = a
  calc
    β ≫ uncurryHom (curryHom (γ ≫ a)) = β ≫ (γ ≫ a) :=
      congrArg (β ≫ ·) ((ihomEquiv _).symm_apply_apply (γ ≫ a))
    _ = a := by rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- Sharp action families are the original marked actions. -/
theorem sharpFamily_toSharpEnrichedAction (F : MarkedSimplicialPresheafDiagram B) (x y : B) :
    sharpFamily (x ⟶[SSet.{u}] y) (F.value y) (F.value x) (toSharpEnrichedAction F x y) =
      F.action x y :=
  sharpFamily_sharpAction (F.action x y)

/-- The sharp action commutation equation is precisely the original naturality
equation of a family of marked component maps. -/
theorem sharpAction_commutes_iff {K : SSet.{u}} {X Y Z W : SharpEnrichment.{u}}
    (f : X ⟶ Y) (g : Z ⟶ W)
    (a : K ⟶ (X ⟶[SSet.{u}] Z)) (b : K ⟶ (Y ⟶[SSet.{u}] W)) :
    b ≫ enrichedPrecomposePoint (eHomEquiv SSet.{u} f) =
      a ≫ enrichedPostcomposePoint (eHomEquiv SSet.{u} g) ↔
    sharpFamily K X Z a ≫ g = MarkedSSet.sharp.obj K ◁ f ≫ sharpFamily K Y W b := by
  have h₁ := sharpEnrichment_eHomWhiskerRight f W
  have h₂ := sharpEnrichment_eHomWhiskerLeft X g
  change enrichedPrecomposePoint (eHomEquiv SSet.{u} f) = precomp f W at h₁
  change enrichedPostcomposePoint (eHomEquiv SSet.{u} g) = post X g at h₂
  rw [h₁, h₂]
  constructor
  · intro h
    have k := congrArg (sharpFamily K X W) h
    rw [sharpFamily_pre, sharpFamily_post] at k
    exact k.symm
  · intro h
    apply (sharpFamily K X W).injective
    rw [sharpFamily_pre, sharpFamily_post, h]

/-- The marked point-set components of an original transformation commute
with the complete sharp actions of its two diagrams. -/
theorem toSharpEnrichedAction_naturality {F G : MarkedSimplicialPresheafDiagram B}
    (a : F ⟶ G) (x y : B) :
    toSharpEnrichedAction G x y ≫ enrichedPrecomposePoint (eHomEquiv SSet.{u}
      (X := (show SharpEnrichment.{u} from F.value y)) (Y := G.value y) (component a y)) =
    toSharpEnrichedAction F x y ≫ enrichedPostcomposePoint (eHomEquiv SSet.{u}
      (X := (show SharpEnrichment.{u} from F.value x)) (Y := G.value x) (component a x)) := by
  apply (sharpAction_commutes_iff (component a y) (component a x) _ _).2
  rw [sharpFamily_toSharpEnrichedAction, sharpFamily_toSharpEnrichedAction]
  exact marked_component_action a x y

private theorem toSharpEnrichedAction_restrict (i : B ⟶ D) (G : MarkedSimplicialPresheafDiagram D)
    (x y : B) :
    toSharpEnrichedAction ((restrict i).obj G) x y =
      i.map x y ≫ toSharpEnrichedAction G (i.obj x) (i.obj y) := by
  let K := x ⟶[SSet.{u}] y
  let X := G.value (i.obj y)
  let Y := G.value (i.obj x)
  apply (sharpFamily K X Y).injective
  rw [sharpFamily_parameter, sharpFamily_toSharpEnrichedAction]
  refine (sharpFamily_toSharpEnrichedAction ((restrict i).obj G) x y).trans ?_
  apply MarkedSSet.hom_ext
  rw [action_hom, MarkedSSet.comp_hom, MarkedSSet.whiskerRight_hom, action_hom]
  change ((SimplicialPresheafDiagram.restrict i).obj G.diagram).presheaf.action x y =
    i.map x y ▷ (G.diagram.presheaf.value (i.obj y)) ≫ G.diagram.presheaf.action (i.obj x) (i.obj y)
  exact SimplicialPresheafDiagram.restrict_action i G.diagram x y

/-- Restricting the original diagram and then taking its sharp action is
literally composition with the opposite of the original label functor. -/
theorem toSharpEnrichedFunctor_restrict (i : B ⟶ D) (G : MarkedSimplicialPresheafDiagram D) :
    toSharpEnrichedFunctor ((restrict i).obj G) =
      EnrichedFunctor.comp SSet.{u} (NativeCoherentOpposite.opHom i) (toSharpEnrichedFunctor G) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  exact toSharpEnrichedAction_restrict i G y.unop x.unop

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
