module

public import HigherToposTheory.Chapter3.MarkedPresheafBarSliceNerveHomotopy
public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseRelative
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
public import HigherToposTheory.Chapter3.OrdinaryCategoryCoproductComparison
public import HigherToposTheory.Chapter3.MarkedHomotopyPushoutPreservation

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ)

private abbrev barValues := (F.diagram.presheaf.value x).obj d

/-- Sum the actual relative factorizations over every evaluated simplex
in the original fixed degree, with exactly the original components. -/
@[expose] def totalDegreeFactorization (A : Over D) : Cat.{u, u} :=
  Cat.of (Σ v : (F.diagram.presheaf.value x).obj d, (relativeDegreeFactorizationFunctor F x d v).obj A)

/-- The total relative degree relabels each original component without
changing its original evaluated value. -/
@[expose] def totalDegreeFactorizationMap {A B : Over D} (p : A ⟶ B) :
    totalDegreeFactorization F x d A ⟶ totalDegreeFactorization F x d B :=
  catUnionMap (fun v : (F.diagram.presheaf.value x).obj d ↦
    (relativeDegreeFactorizationFunctor F x d v).map p)

/-- The total category is exactly the original relative evaluation
category, by the degreewise factorization interpretation on each component. -/
def totalDegreeFactorizationIso {B : SmallSimplicialCategory.{u}} (i : B ⟶ D) :
    Cat.of (MarkedBarRelativeCategory i F x d) ≅ totalDegreeFactorization F x d (Over.mk i) :=
  catUnionIso (fun v : (F.diagram.presheaf.value x).obj d ↦
    relativeDegreewiseIso (F := F) (x := x) (d := d) (v := v) i)

/-- A label pushout gives a literal pushout of the total degreewise
relative factorization categories on the original relabeling maps. -/
theorem isPushout_totalDegreeFactorization {A B C E : Over D}
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ E} {r : C ⟶ E} (sq : IsPushout f g l r) :
    IsPushout (totalDegreeFactorizationMap F x d f) (totalDegreeFactorizationMap F x d g)
      (totalDegreeFactorizationMap F x d l) (totalDegreeFactorizationMap F x d r) := by
  apply isPushout_catUnionMap
  intro v
  let T := relativeDegreeFactorizationFunctor F x d v
  let : PreservesColimitsOfSize.{u, u} T :=
    relativeDegreeFactorizationFunctor_preservesColimits F x d v
  exact IsPushout.map T sq

/-- The total degreewise relative factorization of a label Bergner
cofibration is a Bergner cofibration on discrete enrichment. -/
theorem weakSaturation_bergnerGenerators_totalDegreeFactorizationMap {A B : Over D}
    (p : A ⟶ B) (hp : weakSaturation.{u} JoyalBergner.bergnerGenerators p.left) :
    weakSaturation.{u} JoyalBergner.bergnerGenerators
      (discreteSimplicialMap (totalDegreeFactorizationMap F x d p)) :=
  discreteSimplicialMap_catUnionMap_mem _ _ (fun v : (F.diagram.presheaf.value x).obj d ↦
    discreteDegreeFactorizationFunctor_bergnerCofibration F x d v p hp)

/-- At an original evaluated degree, the full relative bar nerve sends
a pushout along a Bergner cofibration of labels to a Joyal homotopy pushout. -/
theorem isHomotopyPushout_totalDegreeFactorizationNerve {A B C E : Over D}
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ E} {r : C ⟶ E} (sq : IsPushout f g l r)
    (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left) :
    let := joyalModelCategory.{u}
    IsHomotopyPushout (nerveFunctor.{u, u}.map_commSq (isPushout_totalDegreeFactorization F x d sq).toCommSq) :=
  ordinaryNerve_isHomotopyPushout_of_bergnerCofibration
    (isPushout_totalDegreeFactorization F x d sq) (weakSaturation_bergnerGenerators_totalDegreeFactorizationMap F x d g hg)

/-- In the actual absolute Cartesian model, the sharp original relative
bar nerves of the entire evaluated degree form a homotopy pushout. -/
theorem isHomotopyPushout_totalDegreeFactorizationSharpNerve {A B C E : Over D}
    [ModelCategory MarkedSSet.{u}]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ E} {r : C ⟶ E} (sq : IsPushout f g l r)
    (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left) :
    IsHomotopyPushout (MarkedSSet.sharp.map_commSq
      (nerveFunctor.{u, u}.map_commSq (isPushout_totalDegreeFactorization F x d sq).toCommSq)) :=
  MarkedSSet.isHomotopyPushout_sharp_map hC hW (isHomotopyPushout_totalDegreeFactorizationNerve F x d sq hg)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
