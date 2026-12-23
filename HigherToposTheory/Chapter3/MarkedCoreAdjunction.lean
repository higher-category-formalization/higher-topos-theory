module

public import HigherToposTheory.Chapter3.SharpRightAnodyne

public section

open CategoryTheory MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

/-- A sharp coefficient tensored by a fixed marked weight is left
adjoint to the marked core of the internal Hom out of the weight. -/
noncomputable def weightedSharpAdjunction (W : MarkedSSet.{u}) :
    sharp ⋙ tensorLeft W ⊣ ihom W ⋙ markedCoreFunctor :=
  sharpCoreAdjunction.comp (ihom.adjunction W)

end HigherToposTheory.MarkedSSet
