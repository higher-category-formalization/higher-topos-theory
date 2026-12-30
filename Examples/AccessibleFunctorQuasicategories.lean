module

import HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories

/-!
An original cone in the comma over the identity diagram of the walking
arrow. The two literal evaluations recover distinct endpoints.
-/

open CategoryTheory Limits MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.FunctorAccessibility
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace AccessibleFunctorQuasicategoriesExamples

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev P := (Δ[0] : SSet.{u})
private abbrev F : I.{u} ⟶ I := 𝟙 I
private abbrev point := functionSpaceDiagramPoint F.{u}
private abbrev comma := joinComma ((ihom I.{u}).map (𝟙 I)) point

private def originalOvercategoryPoint : P.{u} ⟶ simplicialOvercategory point :=
  (simplicialOvercategoryHomEquiv point _).symm
    ⟨stdSimplex.isTerminalObj₀.from _ ≫ point, by
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInr P P ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 P), Category.id_comp]⟩

private theorem originalOvercategoryPoint_source :
    originalOvercategoryPoint.{u} ≫ simplicialOvercategoryProjection point = point := by
  rw [simplicialOvercategoryProjection_homEquiv, originalOvercategoryPoint, Equiv.apply_symm_apply]
  rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
    (simplicialJoinInl P P ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 P), Category.id_comp]

/-- The identity transformation of the nonconstant walking-arrow diagram,
as a point of the actual join-model comma. -/
def originalCommaPoint : P.{u} ⟶ comma.{u} :=
  pullback.lift originalOvercategoryPoint point (by simp [originalOvercategoryPoint_source])

/-- Evaluate the original cone at either endpoint of the actual diagram.
Both its restriction to this point of the comma and its tip matter. -/
theorem evaluate_originalCommaPoint (j : Fin 2) :
    originalCommaPoint.{u} ≫ joinDiagramCommaEval (𝟙 I) F (stdSimplex.obj₀Equiv.symm j) ≫
        pullback.snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
  rw [joinDiagramCommaEval_source, ← Category.assoc, originalCommaPoint, pullback.lift_snd]
  rw [functionSpaceDiagramPoint_eval, Category.comp_id]

/-- In particular, the two evaluations recover different vertices. -/
theorem originalCommaPoint_endpoints_ne :
    (originalCommaPoint.{u} ≫ joinDiagramCommaEval (𝟙 I) F (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
        pullback.snd _ _) ≠
      (originalCommaPoint.{u} ≫ joinDiagramCommaEval (𝟙 I) F (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        pullback.snd _ _) := by
  rw [evaluate_originalCommaPoint, evaluate_originalCommaPoint]
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective
    (by simpa only [yonedaEquiv_const] using congrArg yonedaEquiv h))

/-- The original cone itself ends at the specified nonconstant diagram. -/
theorem originalCone_tip :
    simplicialJoinInr comma.{u} P ≫ joinCommaCone ((ihom I).map (𝟙 I)) point = point :=
  joinCommaCone_tip _ _

end

end AccessibleFunctorQuasicategoriesExamples
