module

import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-!
A nonconstant diagram of literal Yoneda representables on the walking arrow,
and a limit comparison on the original opposite walking arrow.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.IndObjectsCharacterization

noncomputable section

private abbrev C := (Δ[1] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{1})
private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev p : I ⟶ L.obj C := (uliftStdIso.{0, 1} ⦋1⦌).inv
private abbrev j := printedYonedaEmbedding C

private abbrev point (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

set_option backward.isDefEq.respectTransparency false in
private theorem nonconstant_yoneda :
    (p ≫ j).app (op ⦋0⦌) (point 0) ≠ (p ≫ j).app (op ⦋0⦌) (point 1) := by
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let x := p.app (op ⦋0⦌) (point 1)
  let y := p.app (op ⦋0⦌) (point 0)
  intro h
  have he : j.app (op ⦋0⦌) x = j.app (op ⦋0⦌) y := h.symm
  have hv : Nonempty ((LeanFormalizations.Quasicategories.rightMappingSpace (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)) _⦋0⦌) := by
    rw [he]
    exact ⟨(rightMappingSpaceVertexEquiv _ _).symm (SSet.Edge.id _)⟩
  obtain ⟨v⟩ := hv
  obtain ⟨g, _, _⟩ := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).1
    (printedYonedaEmbedding_isFullyFaithful C) x y
  let e := (rightMappingSpaceVertexEquiv x y (g.app (op ⦋0⦌) v)).map (uliftStdIso.{0, 1} ⦋1⦌).hom
  have hx : (uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌) x = point 1 :=
    Iso.inv_hom_id_app_apply _ _ _
  have hy : (uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌) y = point 0 :=
    Iso.inv_hom_id_app_apply _ _ _
  have hxy : Nonempty (I.Edge (point 1) (point 0)) := ⟨e.ofEq hx hy⟩
  obtain ⟨edge⟩ := hxy
  exact (by decide : ¬ (1 : Fin 2) ≤ 0)
    ((nonempty_rightMappingSpace_stdSimplex_vertices_iff.{1} 1 0).1
      ⟨(rightMappingSpaceVertexEquiv _ _).symm edge⟩)

private theorem exists_originalLimitCone :
    ∃ q : simplicialLeftCone C.op ⟶ C.op,
      simplicialLeftConeDiagram.app C.op ≫ q = 𝟙 _ ∧ IsLimitDiagram q := by
  obtain ⟨c, hc, h⟩ := exists_isColimitDiagram_stdSimplex 1 (𝟙 C)
  refine ⟨oppositeCoconeDiagram c, ?_, (isColimitDiagram_iff_isLimitDiagram_opposite c).1 h⟩
  change simplicialJoinInr _ _ ≫ oppositeCoconeDiagram c = _
  rw [oppositeCoconeDiagram_restrict, hc, SSet.opFunctor.map_id]
  rfl

/-- The actual colimit diagram varies at its endpoints. Its apex sends the supplied
nonconstant opposite walking-arrow cone to a limit, with the displayed base map. -/
theorem nonconstantFilteredYonedaLimit :
    ∃ c : simplicialRightCone I ⟶ printedPresheaves C,
      simplicialRightConeDiagram.app I ≫ c = p ≫ j ∧ IsColimitDiagram c ∧
      (simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) (point 0) ≠
        (simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) (point 1) ∧
      ∃ q : simplicialLeftCone C.op ⟶ C.op,
        simplicialLeftConeDiagram.app C.op ≫ q = 𝟙 _ ∧ IsLimitDiagram q ∧
        let F := SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c)
        let q' := (printedYonedaLiftedConeIso C.op).inv ≫ L.map q ≫ printedPresheafMap C F
        simplicialLeftConeDiagram.app (L.obj C.op) ≫ q' = printedPresheafMap C F ∧
          IsIndObject C Cardinal.aleph0.{2} F ∧ IsLimitDiagram q' := by
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FunctorToTypes.Small.{0} I := fun _ ↦ small_of_injective stdSimplex.objEquiv.injective
  obtain ⟨c, hc, hcolim⟩ := exists_isColimitDiagram_stdSimplex 1 (p ≫ j)
  change simplicialRightConeDiagram.app I ≫ c = p ≫ j at hc
  have hI : IsKappaFiltered I Cardinal.aleph0.{2} :=
    (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  have h : HasFilteredYonedaPresentation C Cardinal.aleph0.{2}
      (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c)) :=
    ⟨I, inferInstance, hI, p, c, hc, hcolim, rfl⟩
  obtain ⟨q, hq, hlim⟩ := exists_originalLimitCone
  refine ⟨c, hc, hcolim, hc ▸ nonconstant_yoneda, q, hq, hlim, ?_, h.isIndObject, ?_⟩
  · rw [← Category.assoc (simplicialLeftConeDiagram.app _), printedYonedaLiftedConeIso_diagram,
      ← Category.assoc, ← Functor.map_comp, hq]
    exact (congrArg (· ≫ printedPresheafMap C
      (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c))) (L.map_id C.op)).trans
      (Category.id_comp _)
  · have hK : HasCardinalLT C.op.N Cardinal.aleph0.{2} :=
      (hasCardinalLT_nondegenerate_op_iff C _).2 (hasCardinalLT_of_finite _ _ le_rfl)
    exact h.preservesKappaSmallLimits hK q hlim

/-- The actual classification comparison on the walking-arrow base projects
to the opposite of the literal density projection. -/
theorem densityClassifier_originalProjection (F : (printedPresheaves C) _⦋0⦌) :
    let p := smallOppositePrintedYonedaDensityProjection C F
    (smallLeftFibrationComparison p).left ≫
        pullback.snd pointedSpacesProjection (smallLeftFibrationDiagram p) =
      (smallOppositePrintedYonedaDensityIndexIso C F).hom ≫
        SSet.opFunctor.map (printedYonedaDensityProjection C F) :=
  (smallLeftFibrationComparison_over _).trans (smallOppositePrintedYonedaDensityProjection_lift C F)

/-- The colimit of the nonconstant Yoneda diagram on the walking arrow
has a filtered original density index. Its opposite projection compares
to the pointed-space pullback of the actual colimit presheaf. -/
theorem nonconstantFilteredYonedaDensity :
    ∃ c : simplicialRightCone I ⟶ printedPresheaves C,
      simplicialRightConeDiagram.app I ≫ c = p ≫ j ∧ IsColimitDiagram c ∧
      (simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) (point 0) ≠
        (simplicialRightConeDiagram.app I ≫ c).app (op ⦋0⦌) (point 1) ∧
      let F := SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c)
      IsKappaFiltered (printedYonedaDensityIndex C F) Cardinal.aleph0.{2} ∧
        LeftFibrationCovariantZigzag
          (Over.mk (opFunctor.map (printedYonedaDensityProjection C F)))
          (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap C F))) := by
  obtain ⟨c, hc, hcolim, hne, _, _, _, _, hInd, _⟩ := nonconstantFilteredYonedaLimit
  exact ⟨c, hc, hcolim, hne, hInd.isKappaFiltered_printedYonedaDensityIndex,
    IndDensityClassifierComparison.printedYonedaDensity_classifierComparison _⟩

end

end HigherToposTheory.Examples.IndObjectsCharacterization
