module

public import HigherToposTheory.Chapter5.SimplicialCoverRealization

import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid

/-!
# The simply connected simplicial cover classified by a fundamental-group isomorphism

This supplies the simply connected cover used in the proof of the Wall finiteness obstruction
in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.simplicialCover

variable {G : Type u} [Group G] {A : SSet.{u}}

/-- If a classifying map from a connected Kan complex induces a based fundamental-group
isomorphism, the realization of the actual lifted complex is simply connected. -/
theorem simplyConnectedSpace_toTop_of_kan_of_bijective_based_end (α : A ⟶ BG G)
    [A.KanComplex] [A.IsConnected] (b : A _⦋0⦌)
    (hπ₁ : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk b))) :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) :=
  simplyConnectedSpace_toTop_of_bijective_based_end α b hπ₁
    (isEquivalence_mapFundamentalGroupoid_singularRealizationUnit (simplicialCover α))

end HigherToposTheory.simplicialCover
