module

import HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all Examples.ToposSpaceTensoring
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents

open CategoryTheory Opposite SSet
open HigherToposTheory.HypercoverDisplayedColimit
open scoped Simplicial

namespace HigherToposTheory.HypercoverDisplayedColimitExample

open HigherToposTheory.Examples.ToposSpaceTensoring (ptSpace boolSpace ptSpace_ne_boolSpace)

private noncomputable def movingCollapse : Edge boolSpace.{0} ptSpace.{0} :=
  spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom (fun _ : ULift.{0} Bool ↦ PUnit.unit)))

private noncomputable def movingDiagram : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm movingCollapse.edge

private instance movingDiagram_small : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) :=
  fun _ ↦ small_of_injective stdSimplex.objEquiv.injective

/-- The two radial legs of the actual colimit of the two-point collapse are distinct. -/
theorem spaceColimitLeg_moves :
    (spaceColimitLeg movingDiagram (stdSimplex.obj₀Equiv.symm 0)).edge ≠
      (spaceColimitLeg movingDiagram (stdSimplex.obj₀Equiv.symm 1)).edge := by
  let j₀ : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let j₁ : (Δ[1] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have h₀ : movingDiagram.app (op ⦋0⦌) j₀ = boolSpace.{0} := by
    have h := movingCollapse.δ_one_yonedaEquiv_symm
    change stdSimplex.δ 1 ≫ movingDiagram = _ at h
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    simpa only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h
  have h₁ : movingDiagram.app (op ⦋0⦌) j₁ = ptSpace.{0} := by
    have h := movingCollapse.δ_zero_yonedaEquiv_symm
    change stdSimplex.δ 0 ≫ movingDiagram = _ at h
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    simpa only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv h
  intro h
  apply ptSpace_ne_boolSpace
  calc
    ptSpace.{0} = movingDiagram.app (op ⦋0⦌) j₁ := h₁.symm
    _ = _ := (spaceColimitLeg movingDiagram j₁).src_eq.symm.trans
      ((congrArg (spaces.{0}.δ 1) h.symm).trans (spaceColimitLeg movingDiagram j₀).src_eq)
    _ = boolSpace.{0} := h₀

end HigherToposTheory.HypercoverDisplayedColimitExample
