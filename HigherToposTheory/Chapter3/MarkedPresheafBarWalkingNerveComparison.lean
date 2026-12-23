module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseWalking
public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseNerveComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewisePushout
import HigherToposTheory.Chapter1.CoherentRealization

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev labelDegree (d : SimplexCategoryᵒᵖ) :
    SmallSimplicialCategory.{u} ⥤ Cat.{u, u} :=
  degreewiseCategories ⋙ (CategoryTheory.evaluation _ _).obj d

variable {C P D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {U V : SSet.{u}} {i : U ⟶ V} [Mono i]
  {t : asSCat U ⟶ C} {l : asSCat V ⟶ P} {r : C ⟶ P}
  (sq : IsPushout (walkingSimplicialArrow.map i) t l r) (R : P ⟶ D)

omit [Mono i] in
/-- The original simplicial label pushout is a pushout on the labels in each degree. -/
theorem walkingDegreePushout (sq : IsPushout (walkingSimplicialArrow.map i) t l r) :
    IsPushout (degreeFunctor (walkingSimplicialArrow.map i) d).toCatHom
      (degreeFunctor t d).toCatHom (degreeFunctor l d).toCatHom (degreeFunctor r d).toCatHom :=
  IsPushout.map (labelDegree d) sq

/-- A literal pushout along an original walking Hom monomorphism yields
a Cartesian weak equivalence on the sharp comparison of its relative
factorization nerves, at an arbitrary original evaluated simplex. -/
theorem absoluteCartesianEquivalences_walkingDegreeFactorizationNerveComparison :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.sharp.map (degreeFactorizationNerveComparison
        (F := F) (x := x) (v := v) (walkingDegreePushout (d := d) sq) (degreeFunctor R d))) := by
  let J := degreeFunctor l d ⋙ degreeFunctor R d
  let S := walkingDegreePushout (d := d) sq
  have hj := weakSaturation_bergnerGenerators_degreeFactorization_walkingMap
    (F := F) (x := x) (v := v) i J
  let : Mono (nerveFunctor.{u, u}.map
      (degreeFactorizationPushoutLeft (j := degreeFunctor (walkingSimplicialArrow.map i) d)
        (l := degreeFunctor l d) (F := F) (x := x) (v := v) (degreeFunctor R d)).toCatHom) :=
    mono_nerve_degreeFactorization_walkingMap (F := F) (x := x) (v := v) i J
  exact absoluteCartesianEquivalences_degreeFactorizationNerveComparison S _ hj

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
