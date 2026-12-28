module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedStrictification
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSliceFiltered
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedJoint
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedSliceIncoming

/-! The original strict acyclic marked nerve is final on ordinary
homotopy categories in the actual coherent source slice. -/

open CategoryTheory Opposite SSet

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : Index (ObjectClass.split J X))

theorem originalStrictMarkedComponentFunctor_final : (strictMarkedComponentFunctor a).Final :=
  strictMarkedComponentFunctor_final a (coherentMarkedSlice_filtered a)
    (strictMarkedComponentFunctor_joint a) (strictMarkedComponentFunctor_incoming a)
    (strictMarkedComponentFunctor_strictify a)

end HigherToposTheory.HoyoisEquivalenceRecognition
