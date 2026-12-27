module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter5.FilteredHFinal
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter7.InternalColimitPresheafComparison
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.SheafLimits

/-!
The cofinal map selecting the terminal endpoint of the walking arrow
restricts the empty-to-point diagram to the point. The two endpoint
restrictions differ, and the comparison of colimit functors uses the
terminal endpoint on the full parameter simplicial set.
-/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped Simplicial

namespace FilteredSpaceColimitsExamples

noncomputable section

local instance smallSimplex (n : ℕ) : FunctorToTypes.Small.{0} (Δ[n] : SSet.{1}) :=
  fun _ ↦ small_of_injective (f := stdSimplex.objEquiv) stdSimplex.objEquiv.injective

private def emptyToUnit : (PEmpty : Type 0) ⟶ (PUnit : Type 0) := ↾fun _ ↦ PUnit.unit

private def emptyToPoint : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm
    (discreteSpaces.app (op ⦋1⦌) (ComposableArrows.mk₁ emptyToUnit))

private abbrev terminalEndpoint := SSet.stdSimplex.{1}.δ (0 : Fin 2)

private theorem terminalEndpoint_value :
    SSet.yonedaEquiv (terminalEndpoint ≫ emptyToPoint) = spaces.ofKan (discreteKan PUnit) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, emptyToPoint, Equiv.apply_symm_apply]
  have h : (nerve (Type 0)).δ 0 (ComposableArrows.mk₁ emptyToUnit) =
      nerveEquiv.symm (PUnit : Type 0) := ComposableArrows.ext₀ rfl
  exact ((discreteSpaces.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op _).symm).trans
    ((congrArg (fun a ↦ discreteSpaces.app (op ⦋0⦌) a) h).trans (discreteSpaces_vertex PUnit))

private theorem initialEndpoint_value :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint) = spaces.ofKan (discreteKan PEmpty) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, emptyToPoint, Equiv.apply_symm_apply]
  have h : (nerve (Type 0)).δ 1 (ComposableArrows.mk₁ emptyToUnit) =
      nerveEquiv.symm (PEmpty : Type 0) := ComposableArrows.ext₀ rfl
  exact ((discreteSpaces.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op _).symm).trans
    ((congrArg (fun a ↦ discreteSpaces.app (op ⦋0⦌) a) h).trans (discreteSpaces_vertex PEmpty))

private theorem walkingStagesDistinct :
    terminalEndpoint ≫ emptyToPoint ≠ stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint := by
  intro h
  have hv := terminalEndpoint_value.symm.trans
    ((congrArg SSet.yonedaEquiv h).trans initialEndpoint_value)
  have he := congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) hv
  change PUnit = PEmpty at he
  exact PEmpty.elim (he ▸ PUnit.unit)

example :
    ((pre terminalEndpoint).app spaces.{0}).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ _ emptyToPoint) =
        SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan (discreteKan PUnit))) ∧
    AreHomotopic (spaceColimitFunctor (Δ[1] : SSet.{1}))
      ((pre terminalEndpoint).app spaces.{0} ≫ spaceColimitFunctor Δ[0]) := by
  refine ⟨?_, areHomotopic_spaceColimitFunctor_cofinal isCofinal_terminalEndpoint⟩
  rw [SSet.functionSpaceVertexEquiv_pre]
  apply congrArg (SSet.functionSpaceVertexEquiv _ _)
  exact SSet.yonedaEquiv.injective (terminalEndpoint_value.trans (SSet.yonedaEquiv_const _).symm)

private abbrev walking := (Δ[1] : SSet.{1})
private abbrev diagramSpace := (ihom walking).obj spaces.{0}

set_option backward.isDefEq.respectTransparency false in
private def walkingFamily : FilteredSpaceColimitConeFamily (spaceColimitFunctor walking) where
  shape := walking
  small := inferInstance
  filtered := isKappaFiltered_of_isHFinal Cardinal.isRegular_aleph0 _ isHFinal_stdSimplex_one
  family := spaceColimitCone walking
  pointwise_colimit := (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone _)
  stage_leftExact := fun k ↦ by
    have hb : simplicialRightConeDiagram.app walking ≫ spaceColimitCone walking =
        transposeFamily (I := walking) (C := spaces.{0}) (𝟙 diagramSpace) := by
      refine (spaceColimitCone_base walking).trans ?_
      change curry ((β_ diagramSpace walking).hom ≫ (ihom.ev walking).app spaces.{0}) =
        curry ((β_ diagramSpace walking).hom ≫ uncurry (𝟙 diagramSpace))
      rw [uncurry_id_eq_ev]
    have hEval : (functionSpaceVertexEquiv diagramSpace spaces.{0}).symm
          ((transposeFamily (I := walking) (C := spaces.{0}) (𝟙 diagramSpace)).app (op ⦋0⦌) k) =
        evalAtVertex k spaces.{0} := by
      calc
        _ = transposeFamily (transposeFamily (I := walking) (C := spaces.{0}) (𝟙 diagramSpace)) ≫
              evalAtVertex k spaces.{0} := (transposeFamily_apply _ k).symm
        _ = _ := by rw [transposeFamily_twice, Category.id_comp]
    have hStage : (functionSpaceVertexEquiv diagramSpace spaces.{0}).symm
        ((simplicialRightConeDiagram.app walking ≫ spaceColimitCone walking).app (op ⦋0⦌) k) =
        evalAtVertex k spaces.{0} :=
      (congrArg (fun (q : walking ⟶ functorSimplicialSet diagramSpace spaces.{0}) ↦
        (functionSpaceVertexEquiv diagramSpace spaces.{0}).symm (q.app (op ⦋0⦌) k)) hb).trans hEval
    exact hStage.symm ▸ presheaves.isLeftExact_value walking k
  apex_comparison := AreHomotopic.refl _

/-- The walking-arrow colimit gives the constant presheaf with that colimit as
its value. The very same universal cone evaluates on the moving empty-to-point
diagram, whose two stages are distinct. -/
example :
    HigherToposTheory.IsLeftExact (spaceColimitFunctor walking ≫
      (curry (snd walking spaces.{0}) : spaces.{0} ⟶ functorSimplicialSet walking spaces.{0})) ∧
    terminalEndpoint ≫ emptyToPoint ≠ stdSimplex.δ (1 : Fin 2) ≫ emptyToPoint := by
  let : diagramSpace.Quasicategory := functorSimplicialSet_quasicategory _ _
  constructor
  · refine isLeftExact_presheaf_of_filteredSpaceColimitConeFamilies
      (FunctorFilteredColimits.admitsFiniteLimits_functor walking spaces.{0}
        admitsFiniteColimits_op_spaces) _ fun s ↦ ?_
    have h : (curry (snd walking spaces.{0}) : spaces.{0} ⟶
        functorSimplicialSet walking spaces.{0}) ≫ evalAtVertex s spaces.{0} = 𝟙 _ := by
      rw [← Category.id_comp (curry (snd walking spaces.{0})), comp_evalAtVertex,
        Category.id_comp, uncurry_curry, lift_snd]
    have heq := (Category.assoc (spaceColimitFunctor walking) (curry (snd walking spaces.{0}))
        (evalAtVertex s spaces.{0})).trans
      ((congrArg (spaceColimitFunctor walking ≫ ·) h).trans
        (Category.comp_id (spaceColimitFunctor walking)))
    exact heq.symm ▸ walkingFamily
  · exact walkingStagesDistinct

end

end FilteredSpaceColimitsExamples
