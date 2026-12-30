module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.ToposShape.SliceShapeRepresentability

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal)
open scoped Simplicial

namespace Examples.SliceShapeRepresentability

noncomputable section

private abbrev discreteSpace (n : ℕ) : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan (Fin n))

/-- The mapping space from the slice over a point to the slice over two points is
computed by the corresponding map of pro-spaces. -/
theorem mappingSpace_equivalence_point_to_twoPoints :
    ∃ φ : HigherToposTheory.rightMappingSpace (spaceSliceVertex (discreteSpace 1)) (spaceSliceVertex (discreteSpace 2)) ⟶
        HigherToposTheory.rightMappingSpace
          (coherentShapeFunctor.{0}.app (op ⦋0⦌) (spaceSliceVertex (discreteSpace 1)))
          (spacesToProSpacesLifted.{0}.app (op ⦋0⦌) (ULift.up (discreteSpace 2))),
      HasSimplicialHomotopyInverse φ :=
  exists_mappingSpace_equivalence_rTop_spaceSlice_proSpaces (discreteSpace 2)
    (spaceSliceVertex (discreteSpace 1))

/-- Each finite-discrete representable has a final right-comma vertex at the actual slice. -/
theorem representable_comma_at_finiteDiscrete (n : ℕ) :
    let K := discreteSpace n
    let y := spacesToProSpacesLifted.{0}.app (op ⦋0⦌) (ULift.up K)
    let p := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{2}) ⟶ proSpacesLifted.{0})
    ∃ z : (pullback p coherentShapeFunctor.{0}) _⦋0⦌,
      (pullback.snd p coherentShapeFunctor.{0}).app (op ⦋0⦌) z = spaceSliceVertex K ∧ IsFinal _ z :=
  exists_final_rightComma_coherentShape_over_spaceSliceVertex (discreteSpace n)

end

end Examples.SliceShapeRepresentability
