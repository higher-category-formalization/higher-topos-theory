module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSliceCofibrations
public import HigherToposTheory.Chapter3.OrdinaryNerveGeneralHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarSliceCofibrations

public section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) (v : (F.diagram.presheaf.value x).obj d)

/-- The ordinary relative factorization for one original evaluated simplex,
as a functor of the original relative simplicial labels. -/
@[expose, reducible] def relativeDegreeFactorizationFunctor : Over D ⥤ Cat.{u, u} :=
  Over.post (degreewiseCategories.{u} ⋙ (CategoryTheory.evaluation _ _).obj d) ⋙
    degreeFactorizationFunctor F x d v

instance relativeDegreeFactorizationFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (relativeDegreeFactorizationFunctor F x d v) := by
  let A := Over.post (X := D) (sliceLabelDegree d)
  let B := degreeFactorizationFunctor F x d v
  let : PreservesColimitsOfSize.{u, u} A := preservesColimitsOfSize_postDegree D d
  let : PreservesColimitsOfSize.{u, u} B := degreeFactorizationFunctor_preservesColimitsOfSize F x d v
  exact comp_preservesColimits A B

/-- For the original relative factorization at any fixed evaluated
simplex, a pushout along a Bergner cofibration of labels gives a Joyal
homotopy pushout on the original ordinary nerves. -/
theorem isHomotopyPushout_relativeDegreeFactorizationNerve {A B C E : Over D}
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ E} {r : C ⟶ E} (sq : IsPushout f g l r)
    (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left) :
    let := joyalModelCategory.{u}
    IsHomotopyPushout
      ((relativeDegreeFactorizationFunctor F x d v ⋙ nerveFunctor.{u, u}).map_commSq sq.toCommSq) := by
  let := joyalModelCategory.{u}
  let T := relativeDegreeFactorizationFunctor F x d v
  let s := IsPushout.map T sq
  have h := discreteDegreeFactorizationFunctor_bergnerCofibration F x d v g hg
  exact ordinaryNerve_isHomotopyPushout_of_bergnerCofibration s h

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
