module

import HigherToposTheory.Chapter5.AccessibleFunctorPresentations
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
The literal comma over the identity of the walking arrow retains its
two distinct evaluated tips under a change of the generator model.
-/

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.FunctorAccessibility
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev F := (𝟙 I.{u})
private abbrev D := ((ihom I.{u}).obj I.{u})
private abbrev p := functionSpaceDiagramPoint F.{u}

private abbrev a := (𝟙 D.{u})
private abbrev b := (ihom I.{u}).map F.{u}
private theorem generatorSquare : a.{u} ≫ 𝟙 D.{u} = 𝟙 D.{u} ≫ b.{u} := by
  simp

/-- The comparison into the comma for the original functor-category map is
cofinal. Its reindexed cone still evaluates to the two different original
endpoints. -/
theorem originalWalkingArrow_commaComparison :
    let r := joinCommaMap a.{u} b.{u} p.{u} (𝟙 D.{u}) (𝟙 D.{u}) generatorSquare
    IsCofinal r ∧
      ∀ e : Fin 2,
        simplicialRightConePoint.app (joinComma a.{u} p.{u}) ≫
            simplicialRightConeFunctor.map r ≫ joinCommaCone b.{u} (p.{u} ≫ 𝟙 D.{u}) ≫
            evalAtVertex (stdSimplex.obj₀Equiv.symm e) I.{u} =
          SSet.const (stdSimplex.obj₀Equiv.symm e) := by
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  let r := joinCommaMap a.{u} b.{u} p.{u} (𝟙 D.{u}) (𝟙 D.{u}) generatorSquare
  have hr : categoricalEquivalences r := categoricalEquivalences_joinCommaMap _ _ _ _ _ _
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
  refine ⟨isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hr), fun e ↦ ?_⟩
  rw [← Category.assoc (simplicialRightConeFunctor.map r), joinCommaMap_cone, Category.comp_id]
  change (simplicialJoinInr (joinComma a.{u} p.{u}) (Δ[0] : SSet.{u}) ≫
    joinCommaCone a.{u} p.{u}) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm e) I.{u} = _
  rw [joinCommaCone_tip, functionSpaceDiagramPoint_eval, Category.comp_id]

/-- Evaluating the same reindexed cone at the ends of the walking arrow
gives distinct tips. -/
theorem originalWalkingArrow_distinctEvaluatedTips :
    let r := joinCommaMap a.{u} b.{u} p.{u} (𝟙 D.{u}) (𝟙 D.{u}) generatorSquare
    let c := simplicialRightConePoint.app (joinComma a.{u} p.{u}) ≫
      simplicialRightConeFunctor.map r ≫ joinCommaCone b.{u} (p.{u} ≫ 𝟙 D.{u})
    c ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) I.{u} ≠
      c ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) I.{u} := by
  dsimp only
  simp only [Category.assoc]
  rw [originalWalkingArrow_commaComparison.2 0, originalWalkingArrow_commaComparison.2 1]
  intro h
  have hverts := congrArg SSet.yonedaEquiv h
  simp only [SSet.yonedaEquiv_const] at hverts
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hverts)
