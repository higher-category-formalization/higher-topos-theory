module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexEndpointEquivalences
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.ConstantProbes

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

private def markedAttachmentProductMapParameter {A A' : MarkedSSet.{u}}
    (f : A ⟶ A') (X : MarkedSSetOver S) :
    (markedAttachmentProduct A).obj X ⟶ (markedAttachmentProduct A').obj X :=
  Over.homMk (f ▷ X.left) (by
    change f ▷ X.left ≫ snd A' X.left ≫ X.hom = snd A X.left ≫ X.hom
    rw [whiskerRight_snd_assoc])

private theorem first_naturality_parameter {A A' : MarkedSSet.{u}} (f : A ⟶ A')
    (X : MarkedSSetOver S) :
    (st S).map (markedAttachmentProductMapParameter f X) ≫ first A' X =
      first A X ≫ (restrict (collapse S)).map ((st basePoint).map (pointProbe.map f)) := by
  let k := markedAttachmentProductMapParameter f X
  let P := Over.map (sharp.map (straighteningToPoint S))
  let e := coherentMarkedStraighteningRestriction (straighteningToPoint S) (𝟙 _)
  let adj := extendAdjunction (collapse S)
  have h : P.map k ≫ collapseFirst A' X = collapseFirst A X ≫ pointProbe.map f :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.whiskerRight_fst _ _)
  change (st S).map k ≫ adj.homEquiv _ _ (e.inv.app _ ≫ (st basePoint).map (collapseFirst A' X)) =
    adj.homEquiv _ _ (e.inv.app _ ≫ (st basePoint).map (collapseFirst A X)) ≫
      (restrict (collapse S)).map ((st basePoint).map (pointProbe.map f))
  rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right]
  have hc :
      ((st S) ⋙ extend (collapse S)).map k ≫
        e.inv.app _ ≫ (st basePoint).map (collapseFirst A' X) =
      (e.inv.app _ ≫ (st basePoint).map (collapseFirst A X)) ≫
        (st basePoint).map (pointProbe.map f) := by
    rw [← Category.assoc, e.inv.naturality, Category.assoc, Category.assoc]
    change e.inv.app _ ≫ ((st basePoint).map (P.map k) ≫ (st basePoint).map (collapseFirst A' X)) =
      e.inv.app _ ≫ ((st basePoint).map (collapseFirst A X) ≫ (st basePoint).map (pointProbe.map f))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]
  exact congrArg (adj.homEquiv ((st S).obj ((markedAttachmentProduct A).obj X))
    ((st basePoint).obj (pointProbe.obj A'))) hc

private abbrev markedStraighteningParameterMap {A A' : MarkedSSet.{u}}
    (f : A ⟶ A') (b : coherentRealization.obj S) :=
  component ((restrict (collapse S)).map ((st basePoint).map (pointProbe.map f))) b

private theorem markedAttachmentProductComparison_naturality_parameter
    {A A' : MarkedSSet.{u}} (f : A ⟶ A') (X : MarkedSSetOver S) (b : coherentRealization.obj S) :
    component ((st S).map (markedAttachmentProductMapParameter f X)) b ≫
        markedStraighteningAttachmentProductComparison A' X b =
      markedStraighteningAttachmentProductComparison A X b ≫
        (markedStraighteningParameterMap f b ▷ ((st S).obj X).value b) := by
  let E := evaluate b
  have h : markedAttachmentProductMapParameter f X ≫ second A' X = second A X :=
    Over.OverMorphism.ext (CartesianMonoidalCategory.whiskerRight_snd _ _)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [markedStraighteningAttachmentProductComparison, Category.assoc, lift_fst, whiskerRight_fst]
    change E.map ((st S).map (markedAttachmentProductMapParameter f X)) ≫ E.map (first A' X) =
      E.map (first A X) ≫ E.map ((restrict (collapse S)).map ((st basePoint).map (pointProbe.map f)))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, first_naturality_parameter]
  · simp only [markedStraighteningAttachmentProductComparison, Category.assoc, lift_snd]
    change E.map ((st S).map (markedAttachmentProductMapParameter f X)) ≫
      E.map ((st S).map (second A' X)) = E.map ((st S).map (second A X))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]

private theorem absoluteCartesianEquivalences_parameterMap_of_markedAnodyne
    {A A' : MarkedSSet.{u}} (f : A ⟶ A') (hf : markedAnodyne f) (b : coherentRealization.obj S) :
    absoluteCartesianEquivalences (markedStraighteningParameterMap f b) := by
  let F := (st basePoint).map (pointProbe.map f)
  let i := collapse S
  let e := restrictionEvaluationIso i b
  let W := absoluteCartesianEquivalences.{u}
  have h := coherentMarkedStraightening_map_projectiveTrivialCofibration (𝟙 _) (pointProbe.map f) hf
  have hw : W ((evaluate (i.obj b)).map F) := absoluteCartesianEquivalences_evaluate _ F h
  exact (iff_of_square W (absolute_mem_of_iso (e.hom.app _)) (absolute_mem_of_iso (e.hom.app _))
    (e.hom.naturality F)).2 hw

private theorem absolute_whiskerRight_parameter {A A' : MarkedSSet.{u}} (f : A ⟶ A')
    (hf : absoluteCartesianEquivalences f) (Z : MarkedSSet.{u}) :
    absoluteCartesianEquivalences (f ▷ Z) := by
  let W := absoluteCartesianEquivalences.{u}
  have h : f ▷ Z ≫ (β_ A' Z).hom = (β_ A Z).hom ≫ Z ◁ f :=
    BraidedCategory.braiding_naturality_left f Z
  exact W.of_postcomp _ _ (absolute_mem_of_iso _)
    (h.symm ▸ W.comp_mem _ _ (absolute_mem_of_iso _) (absolute_whiskerLeft Z hf))

/-- The actual exterior product comparison is a Cartesian equivalence for a
sharply marked standard simplex parameter and an arbitrary marked slice object. -/
theorem absoluteCartesianEquivalences_markedStraighteningAttachmentParameterSimplex
    (n : ℕ) (X : MarkedSSetOver S) (b : coherentRealization.obj S) :
    absoluteCartesianEquivalences
      (markedStraighteningAttachmentProductComparison (sharp.obj (Δ[n] : SSet.{u})) X b) := by
  let U := flat.obj (Δ[0] : SSet.{u})
  let V := sharp.obj (Δ[n] : SSet.{u})
  let j := markedFinalVertex.{u} n
  let W := absoluteCartesianEquivalences.{u}
  have hj := markedAnodyne_markedFinalVertex n
  have h₁ := coherentMarkedStraightening_map_projectiveTrivialCofibration (𝟙 _)
    (markedAttachmentProductMapParameter j X) (markedAnodyne_whiskerRight hj X.left)
  have hl := absoluteCartesianEquivalences_evaluate b _ h₁
  have hr := absolute_whiskerRight_parameter _ (absoluteCartesianEquivalences_parameterMap_of_markedAnodyne j hj b)
    (((st S).obj X).value b)
  have : IsIso (markedStraighteningAttachmentProductComparison U X b) :=
    isIso_markedStraighteningAttachmentProductComparison_point X b
  exact W.of_precomp _ _ hl ((markedAttachmentProductComparison_naturality_parameter j X b).symm ▸
    W.comp_mem _ _ (absolute_mem_of_iso _) hr)

end

end HigherToposTheory
