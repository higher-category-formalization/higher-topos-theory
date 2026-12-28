module

public import HigherToposTheory.Chapter7.DisjointEtaleLabeledShape
public import Examples.DisjointEtaleDiscretePostnikovMoving
import all Examples.DisjointEtaleDiscretePostnikovMoving
import HigherToposTheory.Chapter7.SpacesPointClasses

/-! The actual swap of the geometric summands detects the loss of labels
when the apex isomorphism is selected only by its endpoints. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable (L : Type u) [Field L]

private def labelPoint (i : Two.{u}) : onePointSpace.{u} ⟶ discreteKan Two.{u} :=
  ObjectProperty.homMk (discreteKanPoint i)

private theorem labelPoint_swap (i : Two.{u}) :
    labelPoint i ≫ swapDiscrete L = labelPoint (componentSwap L i) := by
  apply ObjectProperty.hom_ext
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem labelPoint_class_injective :
    Function.Injective fun i : Two.{u} ↦ homMk (spacesEdgeOfHom (labelPoint i)) := by
  intro i j h
  have h₀ := mapπ₀_spacesHom_eq_of_homMk_eq h
  rw [spacesHom_spacesEdgeOfHom, spacesHom_spacesEdgeOfHom] at h₀
  exact congrArg (π₀DiscreteKanEquiv Two.{u}) (congrFun h₀ (π₀.mk PUnit.unit))

private theorem swapDiscrete_sq : swapDiscrete L ≫ swapDiscrete L = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro i
  change componentSwap L (componentSwap L i) = i
  unfold componentSwap
  rw [swap_component, swap_component]
  cases i with
  | up i => cases i <;> rfl

/-- The actual scheme swap on the discrete space of chart labels. -/
def swapClassIso :
    HomotopyCategory.mk (spaces.ofKan (discreteKan Two.{u})) ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan Two.{u})) where
  hom := homMk (spacesEdgeOfHom (swapDiscrete L))
  inv := homMk (spacesEdgeOfHom (swapDiscrete L))
  hom_inv_id := by
    rw [← homMk_spacesEdgeOfHom_comp, swapDiscrete_sq, homMk_spacesEdgeOfHom_id]
  inv_hom_id := by
    rw [← homMk_spacesEdgeOfHom_comp, swapDiscrete_sq, homMk_spacesEdgeOfHom_id]

/-- With the same endpoints as the specified chart comparison, postcomposition
by the actual two-summand scheme swap sends every original leg to the other
label. Thus mere existence of an apex isomorphism does not determine its legs. -/
theorem twoSummandSwap_labeledCoproduct_obstruction (i : Two.{u}) :
    let j := component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L)))
    ∃ e : HomotopyCategory.mk (chartPointColimit Two.{u}) ≅
        HomotopyCategory.mk (spaces.ofKan (discreteKan Two.{u})),
      chartPointLeg i ≫ e.hom =
          homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint j) :
            onePointSpace.{u} ⟶ discreteKan Two.{u})) ∧
        chartPointLeg i ≫ e.hom ≠ chartPointLeg i ≫ (chartLabeledDiscreteIso Two.{u}).hom := by
  refine ⟨chartLabeledDiscreteIso Two.{u} ≪≫ swapClassIso L, ?_, ?_⟩
  · change chartPointLeg i ≫ (chartLabeledDiscreteIso Two.{u}).hom ≫
        homMk (spacesEdgeOfHom (swapDiscrete L)) = _
    rw [← Category.assoc, chartPointLeg_labeledDiscreteIso, ← homMk_spacesEdgeOfHom_comp]
    exact congrArg (fun f ↦ homMk (spacesEdgeOfHom f)) (labelPoint_swap L i)
  · change chartPointLeg i ≫ (chartLabeledDiscreteIso Two.{u}).hom ≫
        homMk (spacesEdgeOfHom (swapDiscrete L)) ≠ _
    rw [← Category.assoc, chartPointLeg_labeledDiscreteIso, ← homMk_spacesEdgeOfHom_comp]
    change homMk (spacesEdgeOfHom (labelPoint i ≫ swapDiscrete L)) ≠
      homMk (spacesEdgeOfHom (labelPoint i))
    rw [labelPoint_swap]
    exact fun h ↦ swap_moves_component L i (labelPoint_class_injective h)

set_option backward.isDefEq.respectTransparency false in
/-- The same ambiguity persists on the coherent pro-space comparison, since
the actual discrete summand swap is detected by the represented point legs. -/
theorem twoSummandSwap_labeledShape_obstruction :
    let F := mapHomotopyCategory spacesToProSpaces.{u}
    (F.mapIso (swapClassIso L) ≪≫ chartLabeledIsoShape Two.{u}).hom ≠
      (chartLabeledIsoShape Two.{u}).hom := by
  let F := mapHomotopyCategory spacesToProSpaces.{u}
  let e := chartLabeledIsoShape Two.{u}
  dsimp only
  intro h
  have h' : F.map (swapClassIso L).hom = F.map (𝟙 _) := by
    apply (cancel_mono e.hom).1
    rw [F.map_id, Category.id_comp]
    exact h
  have h'' : (swapClassIso L).hom = 𝟙 _ :=
    spacesToProSpaces_isFullyFaithful.ordinary.some.map_injective h'
  let i : Two.{u} := ⟨false⟩
  have hi : homMk (spacesEdgeOfHom (labelPoint i)) ≫ (swapClassIso L).hom =
      homMk (spacesEdgeOfHom (labelPoint i)) := by rw [h'', Category.comp_id]
  change homMk (spacesEdgeOfHom (labelPoint i)) ≫ homMk (spacesEdgeOfHom (swapDiscrete L)) = _ at hi
  rw [← homMk_spacesEdgeOfHom_comp, labelPoint_swap] at hi
  exact swap_moves_component L i (labelPoint_class_injective hi)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
