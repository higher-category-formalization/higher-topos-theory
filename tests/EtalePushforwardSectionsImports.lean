module

import HigherToposTheory.Chapter6.EtalePushforwardSections

/-!
The modules on universal arrows and on the direct image of an étale geometric morphism give their
public names, and `IsUniversalArrowTo` unfolds to homotopy equivalences of mapping spaces.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``arrowsInto, ``arrowsIntoVertex, ``universalArrowComparison, ``IsUniversalArrowTo,
    ``isUniversalArrowTo_iff_isFinal, ``IsUniversalArrowTo.exists_trivialKanFibrations_span,
    ``IsUniversalArrowTo.exists_edge, ``IsUniversalArrowTo.homMk_eq, ``IsUniversalArrowTo.iff_isIso,
    ``IsUniversalArrowTo.iff_exists_isIso, ``IsQuasicategoryLeftAdjoint.exists_isUniversalArrowTo,
    ``sliceMappingSpaceProjection, ``exists_sliceMappingSpace_equivalence_fiber,
    ``overcategoryPairLeft, ``overcategoryPairRight, ``isUniversalArrowTo_projection_iff,
    ``exists_isFinal_pair_of_rightAdjoint_projection, ``IsUniversalArrowTo.exists_equivalence_fiber,
    ``IsUniversalArrowTo.exists_equivalence_sections, ``exists_universal_sections_of_adjoints,
    ``GeometricMorphism.exists_universal_sections,
    ``GeometricMorphism.isEtale_of_categoricalEquivalences]

example {C D : SSet.{u}} [D.Quasicategory] {g : C ⟶ D} {p : D _⦋0⦌} {w : C _⦋0⦌}
    {s : Edge (g.app (op ⦋0⦌) w) p} (hs : IsUniversalArrowTo g s) (z : C _⦋0⦌) :
    LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse
      (universalArrowComparison g s z) :=
  hs z
