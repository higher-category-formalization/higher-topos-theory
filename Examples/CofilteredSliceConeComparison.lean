module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter7.ToposShape.CoherentLocalSystemsAdjunction

open CategoryTheory Limits Opposite SSet HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.CofilteredSliceConeComparison

noncomputable section

private def finiteInclusion : Edge (spaces.ofKan (discreteKan (Fin 1))) (spaces.ofKan (discreteKan (Fin 2))) :=
  spacesEdgeOfHom (discreteKanFunctor.{0}.map (TypeCat.ofHom fun _ ↦ (0 : Fin 2)))

/-- The actual point-to-two-point edge has native cofiltered presentations
whose lifted cones retain both original endpoints. -/
theorem lifted_cones_at_finite_inclusion_endpoints :
    let edge := finiteInclusion.map spacesToProSpaces.{0}
    let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm edge.edge)
    let y := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm edge.edge)
    ∃ (P : CofilteredProSpacePresentation x) (Q : CofilteredProSpacePresentation y),
      IsLimitDiagram P.liftedCone ∧ IsLimitDiagram Q.liftedCone ∧
        SSet.yonedaEquiv (simplicialLeftConePoint.app P.sliceIndex.liftedIndex ≫ P.liftedCone) = ULift.up x ∧
        SSet.yonedaEquiv (simplicialLeftConePoint.app Q.sliceIndex.liftedIndex ≫ Q.liftedCone) = ULift.up y := by
  intro edge x y
  obtain ⟨P⟩ := exists_cofilteredProSpacePresentation x
  obtain ⟨Q⟩ := exists_cofilteredProSpacePresentation y
  exact ⟨P, Q, P.isLimit_liftedCone, Q.isLimit_liftedCone, P.liftedCone_apex, Q.liftedCone_apex⟩


/-- Both endpoints of the finite inclusion have final right commas whose
sources are the actual native limits of their slice diagrams. -/
theorem finite_inclusion_endpoint_slice_limits :
    let edge := finiteInclusion.map spacesToProSpaces.{0}
    let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm edge.edge)
    let y := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm edge.edge)
    let W := coherentLocalSystemsSliceFamily.{0}
    ∀ z ∈ [x, y], ∃ P : CofilteredProSpacePresentation z,
      let L := receiveCofilteredSliceLimit P.sliceIndex W.supplyReceiver
      let q := simplicialOvercategoryProjection
        (SSet.const (ULift.up z) : (Δ[0] : SSet.{2}) ⟶ proSpacesLifted.{0})
      Nonempty (SSet.HomotopyCategory.mk (coherentLocalSystemsFunctor.{0}.app (op ⦋0⦌) (ULift.up z)) ≅
        SSet.HomotopyCategory.mk L.apex) ∧
        ∃ w : (pullback q coherentShapeFunctor.{0}) _⦋0⦌, IsFinal _ w ∧
          (pullback.snd q coherentShapeFunctor.{0}).app (op ⦋0⦌) w = L.apex := by
  intro edge x y W z hz
  obtain ⟨P, Q, _, _, _, _⟩ := lifted_cones_at_finite_inclusion_endpoints
  rcases List.mem_cons.mp hz with rfl | hy
  · exact ⟨P, nonempty_iso_coherentLocalSystems_cofilteredSliceLimit P,
      exists_final_rightComma_coherentShape_over_cofilteredSliceLimit P⟩
  · obtain rfl := List.mem_singleton.mp hy
    exact ⟨Q, nonempty_iso_coherentLocalSystems_cofilteredSliceLimit Q,
      exists_final_rightComma_coherentShape_over_cofilteredSliceLimit Q⟩

end

end Examples.CofilteredSliceConeComparison
