module

public import HigherToposTheory.Chapter7.SmallEtaleAffineLiteralShape

/-! Literal affine étale shape on the original bounded Postnikov presentation. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HypercoverInitiality HigherToposTheory.ToposShape
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

universe u
variable (X : Scheme.{u})

/-- Compare the named affine hypersheaf shape to the original bounded hypercover pro-space,
using the inverse of the literal geometric shape map. -/
def literalAffineShapeIsoBounded :
    HomotopyCategory.mk (toposShape (affineHypersheafSections X)) ≅
      HomotopyCategory.mk (boundedProVertex (topology X) (⊤_ (Site X))) :=
  let := isIso_literalAffineShapeMap X
  let := hypercompleteShapeComparison_isIso X
  (asIso (literalAffineShapeMap X)).symm ≪≫ asIso (HomotopyCategory.homMk (hypercompleteShapeComparison X))

/-- The affine-to-bounded comparison is the shape map of the reverse literal equivalence,
followed by the original directed hypercover edge. -/
theorem literalAffineShapeIsoBounded_hom :
    (literalAffineShapeIsoBounded X).hom =
      shapeMap (literalAffineInverseGeometricMorphism X) (hypercompleteSections X)
        (affineHypersheafSections X) ≫ HomotopyCategory.homMk (hypercompleteShapeComparison X) := by
  rw [literalAffineInverseGeometricMorphism_shapeMap]
  rfl

/-- The literal affine-to-bounded comparison agrees with the existing derived comparison. -/
theorem literalAffineShapeIsoBounded_eq_derived :
    literalAffineShapeIsoBounded X = derivedAffineShapeIsoBounded X := by
  apply Iso.ext
  let := isIso_literalAffineShapeMap X
  apply (cancel_epi (literalAffineShapeMap X)).1
  calc
    _ = HomotopyCategory.homMk (hypercompleteShapeComparison X) := IsIso.hom_inv_id_assoc _ _
    _ = _ := by rw [literalAffineShapeMap_eq_derived, derivedAffineShapeMap_comp_isoBounded]

/-- The affine-to-ordinary comparison runs through the original bounded pro-space and its
original map to the ordinary étale shape. -/
def literalAffineShapeToOrdinaryShape :
    HomotopyCategory.mk (toposShape (affineHypersheafSections X)) ⟶
      HomotopyCategory.mk (toposShape (ordinarySections X)) :=
  (literalAffineShapeIsoBounded X).hom ≫ boundedShapeToOrdinaryShape X

/-- The literal and derived affine-to-ordinary maps agree with the same named sections. -/
theorem literalAffineShapeToOrdinaryShape_eq_derived :
    literalAffineShapeToOrdinaryShape X = derivedAffineShapeToOrdinaryShape X := by
  rw [literalAffineShapeToOrdinaryShape, literalAffineShapeIsoBounded_eq_derived]
  rfl

/-- After the literal forward equivalence the affine map to the ordinary shape is the
original shape map of étale hypercompletion. -/
theorem literalAffineShapeMap_comp_toOrdinaryShape :
    literalAffineShapeMap X ≫ literalAffineShapeToOrdinaryShape X =
      shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X) := by
  rw [literalAffineShapeMap_eq_derived, literalAffineShapeToOrdinaryShape_eq_derived,
    derivedAffineShapeMap_comp_toOrdinaryShape]

/-- The literal affine comparison to the ordinary shape is invertible on each finitely
truncated test diagram. -/
theorem isIso_restrict_literalAffineShapeToOrdinaryShape {I : SSet.{u + 1}}
    (j : I ⟶ spaces.{u})
    (hj : ∀ t : I _⦋0⦌, ∃ n : ℤ, IsTruncatedObject n (j.app (op ⦋0⦌) t)) :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong j)).map (literalAffineShapeToOrdinaryShape X)) := by
  rw [literalAffineShapeToOrdinaryShape_eq_derived]
  exact isIso_restrict_derivedAffineShapeToOrdinaryShape X j hj

/-- The actual apex of the original Postnikov cone is identified with literal affine shape
on finitely truncated tests. -/
def boundedShapeProtruncationIsoLiteralAffineShape :
    let P := boundedShapeProtruncation X
    let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
    HomotopyCategory.mk (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex P.index)) ≅
      (mapHomotopyCategory r).obj (HomotopyCategory.mk (toposShape (affineHypersheafSections X))) :=
  let P := boundedShapeProtruncation X
  let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
  let v := boundedProVertex (topology X) (⊤_ (Site X))
  eqToIso ((congrArg HomotopyCategory.mk P.cone_apex).trans
      (mapHomotopyCategory_obj_mk r v).symm) ≪≫
    ((mapHomotopyCategory r).mapIso (literalAffineShapeIsoBounded X)).symm

/-- The literal comparison identifies exactly the same apex via the same affine shape. -/
theorem boundedShapeProtruncationIsoLiteralAffineShape_eq_derived :
    boundedShapeProtruncationIsoLiteralAffineShape X = boundedShapeProtruncationIsoDerivedAffineShape X := by
  unfold boundedShapeProtruncationIsoLiteralAffineShape boundedShapeProtruncationIsoDerivedAffineShape
  rw [literalAffineShapeIsoBounded_eq_derived]

/-- The original map from the bounded Postnikov apex to ordinary étale shape is the
composite via literal affine shape on the full finitely truncated test category. -/
theorem boundedShapeProtruncationIsoLiteralAffineShape_comp_toOrdinaryShape :
    let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
    (boundedShapeProtruncationIsoLiteralAffineShape X).hom ≫
      (mapHomotopyCategory r).map (literalAffineShapeToOrdinaryShape X) =
      boundedShapeProtruncationToOrdinaryShape X := by
  rw [boundedShapeProtruncationIsoLiteralAffineShape_eq_derived, literalAffineShapeToOrdinaryShape_eq_derived]
  exact boundedShapeProtruncationIsoDerivedAffineShape_comp_toOrdinaryShape X

end HigherToposTheory.SmallEtaleLimitSite
