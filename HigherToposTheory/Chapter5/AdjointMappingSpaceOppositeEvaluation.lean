module

public import HigherToposTheory.Chapter5.AdjointMappingSpaceEvaluation
public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.AdjointMappingSpaceEvaluation
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-! Point evaluation under the comparison of the direct and opposite
realization–singular mapping-space models. -/

public noncomputable section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory

universe u

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory

variable {A : SSet.{u}} {x y : A _⦋0⦌}

/-- The localized point of the singular mapping space determined by the actual edge. -/
def singularMappingEdgeClass (e : Edge x y) :
    𝟙_ H ⟶ (Q).obj (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) :=
  Functor.LaxMonoidal.ε Q ≫ (Q).map (singularEdgePoint e)

set_option backward.isDefEq.respectTransparency false in
private theorem singularMappingEdgeClass_eq (e : Edge x y) :
    singularMappingEdgeClass e =
      homotopyEnrichmentEdge e ≫ (singularMappingSpaceIso x y).hom := by
  unfold singularMappingEdgeClass singularEdgePoint
  rw [Functor.map_comp, ← Category.assoc, ← homotopyEnrichmentEdge_eq_realizedEdgePoint,
    singularMappingSpaceIso_hom]

/-- The original edge gives its own class in the ordinary one-point model. -/
theorem singularMappingPointEquiv_edge (e : Edge x y) :
    singularMappingPointEquiv x y (singularMappingEdgeClass e) = homMk e := by
  change pointOrdinary x y (singularMappingEdgeClass e ≫ (singularMappingSpaceIso x y).inv) = _
  rw [singularMappingEdgeClass_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    pointOrdinary_edge]

/-- Compare the opposite singular model of a covariant Yoneda value with
the direct singular model used by the adjunction cylinders. -/
def singularMappingSpaceOppositeIso (x y : A _⦋0⦌) :
    (Q).obj (printedYonedaObject (SSet.opObjEquiv.symm y) ⟶[SSet.{u}]
      printedYonedaObject (SSet.opObjEquiv.symm x)) ≅
    (Q).obj (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) :=
  (singularMappingSpaceIso (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x)).symm ≪≫
    geometricHomOppositeIso x y ≪≫ singularMappingSpaceIso x y

/-- The comparison takes the point of the reversed representative to the
point of the original edge. -/
theorem singularMappingSpaceOppositeIso_edge (e : Edge x y) :
    singularMappingEdgeClass (opEdge e) ≫ (singularMappingSpaceOppositeIso x y).hom =
      singularMappingEdgeClass e := by
  simp only [singularMappingSpaceOppositeIso, Iso.trans_hom, Iso.symm_hom,
    singularMappingEdgeClass_eq, Category.assoc, Iso.hom_inv_id_assoc,
    geometricHomOppositeIso_edge_assoc]

/-- The same transport reads an original class in the direct singular model. -/
theorem singularMappingSpaceOppositeIso_point (e : Edge x y) :
    singularMappingPointEquiv x y
      (singularMappingEdgeClass (opEdge e) ≫ (singularMappingSpaceOppositeIso x y).hom) =
        homMk e := by
  rw [singularMappingSpaceOppositeIso_edge, singularMappingPointEquiv_edge]

end HigherToposTheory
