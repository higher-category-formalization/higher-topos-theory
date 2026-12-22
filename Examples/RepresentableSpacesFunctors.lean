module

import HigherToposTheory.Chapter4.RepresentableSpacesFunctors
import HigherToposTheory.Chapter1.SpacesComponents

/-!
The constant functor with empty value is not representable on any simplicial set: a
representing pair would contain a component of the empty space. A representable functor, with
a pair that represents it and one that does not, is in `Examples.RepresentableRightFibrations`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace RepresentableSpacesFunctorsExamples

private noncomputable def emptyFunctor (S : SSet.{1}) : S.op ⟶ spaces.{0} :=
  SSet.const (spaces.ofKan (discreteKan PEmpty.{1}))

example (S : SSet.{1}) : ¬ IsRepresentableSpacesFunctor (emptyFunctor S) := by
  intro h
  obtain ⟨c, η, -⟩ := (isRepresentableSpacesFunctor_iff _).1 h
  exact (π₀DiscreteKanEquiv PEmpty.{1} η).elim

end RepresentableSpacesFunctorsExamples
