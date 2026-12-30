module

public import HigherToposTheory.Chapter2.SimplicialFactorizations
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Lifting simplices through a trivial Kan fibration

The section supplied by the monomorphism lifting property lifts every simplex
of the target. In particular the vertex lifts used to choose colimit cones
are the degree-zero case of this result. See
[HTT Example 2.0.0.2, April 2017, p. 53](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=71).
-/

public section

open CategoryTheory MorphismProperty

universe u

namespace HigherToposTheory

/-- A map lifting against all monomorphisms is surjective in every simplicial degree. -/
theorem surjective_app_of_rlp_monomorphisms {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : (monomorphisms SSet.{u}).rlp f) (d : SimplexCategoryᵒᵖ) :
    Function.Surjective (f.app d) := by
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hf
  exact fun y ↦ ⟨s.app d y, congrArg (fun g : Y ⟶ Y ↦ g.app d y) hs⟩

/-- Every simplex of the target of a trivial Kan fibration has a preimage. -/
theorem trivialKanFibrations_surjective_app {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) (d : SimplexCategoryᵒᵖ) : Function.Surjective (f.app d) :=
  surjective_app_of_rlp_monomorphisms (SSet.rlp_monomorphisms.symm ▸ hf) d

end HigherToposTheory
