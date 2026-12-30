module

import HigherToposTheory.Chapter5.FiniteLoopIndObstruction
import Mathlib.Tactic.NormNum

/-! The same finite loop supports different rational division diagrams, and the
diagram in the Ind-completion moves the loop generator. -/

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples

open FiniteLoopIndObstruction

private abbrev Q : FiniteLoopIndObstruction.Ab := AsSmall.up.obj (ModuleCat.of ℤ ℚ)

private noncomputable abbrev divide (n : ℕ) : Q ⟶ Q :=
  AsSmall.up.map (ModuleCat.ofHom (rationalDivision n))

example : rationalLoopVertex 2 ≠ rationalLoopVertex 3 := by
  intro h
  rw [rationalLoopVertex_eq, rationalLoopVertex_eq] at h
  have hDiagram := (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab)).injective h
  have hEdge := congrArg
    (fun f : (loop : SSet.{1}) ⟶ nerve FiniteLoopIndObstruction.Ab ↦ loopEdge ≫ f) hDiagram
  rw [loopEdge_loopDiagram, loopEdge_loopDiagram] at hEdge
  have hArrow : Arrow.mk (divide 2) = Arrow.mk (divide 3) :=
    congrArg ComposableArrows.arrowEquiv ((SSet.yonedaEquiv
      (X := nerve FiniteLoopIndObstruction.Ab) (n := ⦋1⦌)).symm.injective hEdge)
  have hMap : divide 2 = divide 3 := (Arrow.mk_inj Q Q).1 hArrow
  have hValue := congrArg (fun f : Q ⟶ Q ↦ f.down.hom (6 : ℚ)) hMap
  change rationalDivision 2 (6 : ℚ) = rationalDivision 3 (6 : ℚ) at hValue
  norm_num [rationalDivision_apply] at hValue

/-- In the Ind-completion, the loop generator of the division-by-two diagram is not
the identity. -/
example : (rationalLoopInd 2).map rootEndo ≠ 𝟙 _ := by
  intro h
  have h' : (rationalLoopModule 2).map rootEndo = 𝟙 _ :=
    AbelianGroupIndCompletion.abelianGroupIndEquivalence.functor.map_injective
      (h.trans (CategoryTheory.Functor.map_id
        AbelianGroupIndCompletion.abelianGroupIndEquivalence.functor _).symm)
  obtain ⟨x, hx⟩ := (rationalLoopModuleCoordinate_bijective 2).2 1
  have hm := rationalLoopModuleCoordinate_map 2 x
  rw [h', ModuleCat.hom_id, LinearMap.id_apply, hx] at hm
  norm_num at hm

/-- The obstruction at `n = 2`, for loop diagrams indexed by any category. -/
example {I : Type} [Category I]
    (F : I ⥤ (loop : SSet.{1}).HomotopyCategory ⥤ FGModuleCat.{1} ℤ)
    (c : Limits.Cocone (F ⋙ indYonedaLoop)) (e : c.pt ≅ rationalLoopInd 2) :
    Limits.IsColimit c → False :=
  not_isColimit_indYoneda (by norm_num) F c e

end HigherToposTheory.Examples
