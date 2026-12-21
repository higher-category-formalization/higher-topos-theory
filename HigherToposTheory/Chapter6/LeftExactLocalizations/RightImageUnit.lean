module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualUnit
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualUnit
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

public section

open CategoryTheory MonoidalCategory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- The actual unit is invertible at a vertex in the image of the fully
faithful right adjoint. -/
theorem AdjunctionUnitTransformation.component_invStruct_at_right_image {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (y : Y _⦋0⦌) : Nonempty (η.component (G.app (op ⦋0⦌) y)).InvStruct := by
  let hCat := SimplicialGeometricHomotopyCategory.{u}
  let x := G.app (op ⦋0⦌) y
  let a := SimplicialMap.homotopyEnrichmentVertex X x
  let b := SimplicialMap.homotopyEnrichmentVertex Y y
  let F := SimplicialMap.homotopyEnrichedFunctor L
  let J := SimplicialMap.homotopyEnrichedFunctor G
  let adj := ordinaryAdjunction (η.homotopyEnrichedAdjunction hη)
  let ff := EnrichedEquivalence.forgetFullyFaithful J ((SimplicialMap.isFullyFaithful_iff_geometric G).1 hG)
  let : J.forget.Full := ff.full
  let : J.forget.Faithful := ff.faithful
  let : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  have ht : IsIso (adj.unit.app (J.forget.obj b) ≫ J.forget.map (adj.counit.app b)) := by
    exact (adj.right_triangle_components b).symm ▸
      (inferInstance : IsIso (𝟙 (J.forget.obj b)))
  have hu := IsIso.of_isIso_comp_right (adj.unit.app (J.forget.obj b))
    (J.forget.map (adj.counit.app b))
  change IsIso ((ordinaryAdjunction (η.homotopyEnrichedAdjunction hη)).unit.app
    (J.forget.obj b)) at hu
  rw [ordinaryAdjunction_unit] at hu
  change IsIso (ForgetEnrichment.homOf hCat (η.enrichedComponent (J.obj b))) at hu
  have he : J.obj b = a := hFunctor_vertex G y
  rw [he] at hu
  rw [enrichedComponent_vertex, unitAtLabel, homOf_transport _ rfl
    (unitTargetVertex (f := L) (g := G) x).symm, isIso_comp_left_iff, isIso_comp_right_iff] at hu
  let e := η.component x
  have hpt := typed_hEdgePoint_eq (SSet.yonedaEquiv.symm e.edge)
    (edgeMap_source e) (edgeMap_target e) e (Equiv.apply_symm_apply _ _).symm
  change IsIso (ForgetEnrichment.homOf hCat (homotopyEnrichmentEdge e)) at hu
  rw [hpt, isIso_comp_left_iff, isIso_comp_right_iff] at hu
  let ff' : (hoToForgetEnrichment X).FullyFaithful :=
    (Cat.equivOfIso (coherentRealizationComponentsIso.app X).symm).fullyFaithfulFunctor.comp
    (SimplicialFunctor.geometricComponentComparisonFullyFaithful (coherentRealization.obj X))
  exact (isIso_homMk_iff_nonempty_invStruct _).1
    (@Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ ff' _ _ _ hu)

end HigherToposTheory
