module

public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewisePushout
public import HigherToposTheory.Chapter3.OrdinaryNerveAttachmentHomotopy
public import HigherToposTheory.Chapter3.SharpCategoricalEquivalences

public section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {D : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram D}
  {x : D} {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}
  {A B C E : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory E]
  {j : A ⥤ B} {k : A ⥤ C} {l : B ⥤ E} {r : C ⥤ E}
  (sq : IsPushout j.toCatHom k.toCatHom l.toCatHom r.toCatHom)
  (R : E ⥤ degreeCat D d)

local notation "jᵣ" => (degreeFactorizationPushoutLeft (j := j) (l := l) (F := F) (x := x) (v := v) R).toCatHom
local notation "kᵣ" => (degreeFactorizationPushoutRight (F := F) (x := x) (v := v) sq R).toCatHom
local notation "lᵣ" => (DegreeFactorization.precompose (F := F) (x := x) (v := v) R l).toCatHom
local notation "rᵣ" => (DegreeFactorization.precompose (F := F) (x := x) (v := v) R r).toCatHom

/-- The literal nerve comparison for one original evaluated simplex.
The maps relabel the intermediate factorization and keep its original
connector and coefficient. -/
def degreeFactorizationNerveComparison : pushout (nerveFunctor.{u, u}.map jᵣ) (nerveFunctor.{u, u}.map kᵣ) ⟶ nerveFunctor.{u, u}.obj
    (Cat.of (DegreeFactorization R F x v)) :=
  pushout.desc (f := nerveFunctor.{u, u}.map jᵣ) (g := nerveFunctor.{u, u}.map kᵣ) (nerveFunctor.{u, u}.map lᵣ) (nerveFunctor.{u, u}.map rᵣ) (by
    rw [← CategoryTheory.Functor.map_comp nerveFunctor.{u, u}, ← CategoryTheory.Functor.map_comp nerveFunctor.{u, u}, (isPushout_degreeFactorization (F := F) (x := x) (v := v) sq R).w])

/-- The sharply marked fixed-degree nerve comparison belongs to the
original absolute Cartesian weak-equivalence class when the original
decorated attaching map satisfies the ordinary Bergner cofibration
test and the nerve inclusion is mono. -/
theorem absoluteCartesianEquivalences_degreeFactorizationNerveComparison
    [Mono (nerveFunctor.{u, u}.map jᵣ)]
    (hj : weakSaturation.{u} JoyalBergner.bergnerGenerators (discreteSimplicialMap jᵣ)) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.sharp.map (degreeFactorizationNerveComparison (F := F) (x := x) (v := v) sq R)) := by
  apply MarkedSSet.absoluteCartesianEquivalences_sharpMap_of_joyalWeakEquivalence
  exact ordinaryNerveAttachment_weakEquivalence_of_bergnerCofibration
    (isPushout_degreeFactorization (F := F) (x := x) (v := v) sq R) hj

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
