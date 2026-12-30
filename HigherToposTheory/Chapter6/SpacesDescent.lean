module

public import HigherToposTheory.Chapter6.SpacesUniversalColimits
public import HigherToposTheory.Chapter6.SpacesArrowPushouts
public import HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleOverEdge

/-!
# Descent for spaces

[HTT Lemma 6.1.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=568)
combines universality of small colimits with stability of Cartesian
transformations under the two outgoing legs of a pushout of arrows.
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

/-- The two original clauses of HTT 6.1.3.14 for the actual Book spaces. -/
theorem htt61314_original :
    HasSmallUniversalColimits.{u + 1, u} spaces.{u} ∧
      ∀ s : SpaceArrowSquare.{u}, IsPushoutSquare s →
        OriginalArrowSquare.Cartesian (OriginalArrowSquare.horizontal 0 ≫ s) →
        OriginalArrowSquare.Cartesian (OriginalArrowSquare.vertical 0 ≫ s) →
        OriginalArrowSquare.Cartesian (OriginalArrowSquare.horizontal 1 ≫ s) ∧
          OriginalArrowSquare.Cartesian (OriginalArrowSquare.vertical 1 ≫ s) :=
  ⟨spaces_hasSmallUniversalColimits_original, originalArrowPushout⟩

end HigherToposTheory
