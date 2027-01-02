module

import HigherToposTheory.Chapter3.RelativeNerveFunctoriality
import Mathlib.CategoryTheory.Comma.Over.Pullback
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RelativeNerveExamples

noncomputable section

private abbrev Point := (SimplicialObject.const Type).obj PUnit
private abbrev Two := (SimplicialObject.const Type).obj Bool

private def step : Point ⟶ Two := SSet.const true
private def family : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ step

private theorem kan_values (s : Fin 2) : (family.obj s).KanComplex := by
  fin_cases s
  · exact kanComplex_const _
  · exact kanComplex_const _

-- A nonconstant diagram whose only nonidentity arrow picks out true in the
-- two-point discrete space.
example : (family.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).app (op ⦋0⦌) PUnit.unit =
    true := rfl

example : leftFibrations (relativeNerveProjection family) :=
  leftFibrations_relativeNerveProjection family kan_values

-- The strict fiber over the terminal index is the actual two-point space.
example : pullback (relativeNerveProjection family)
    (SSet.const (nerveEquiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) ≅ Two :=
  relativeNerveFiberIso family 1

private abbrev collapseFamily := RelativeNerve.toConstPoint family
private abbrev lastFamilyVertex : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) :=
  SSet.const (nerveEquiv.symm (1 : Fin 2))

-- Collapsing the actual terminal-index fiber identifies true and false.
-- Its map on the strict fibers is the same map under the canonical identifications.
example :
    ((relativeNerveFiberIso family 1).inv ≫
      ((Over.pullback lastFamilyVertex).map (relativeNerveFunctor.map collapseFamily)).left =
      collapseFamily.app 1 ≫ (relativeNerveFiberIso _ 1).inv) ∧
    ¬ Function.Injective ((collapseFamily.app 1).app (op ⦋0⦌)) := by
  constructor
  · exact relativeNerveFiberIso_inv_naturality collapseFamily 1 _ (pullback.lift_fst _ _ _)
  · intro h
    have ht : (collapseFamily.app 1).app (op ⦋0⦌) true =
        (collapseFamily.app 1).app (op ⦋0⦌) false := by
      apply SSet.stdSimplex.obj₀Equiv.injective
      exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    exact (by decide : true ≠ false) (h ht)

private def lastIsTerminal : IsTerminal (1 : Fin 2) :=
  IsTerminal.ofUniqueHom (fun i ↦ homOfLE (Fin.le_last i)) (fun _ _ ↦ Subsingleton.elim _ _)

example : simplicialGeometricWeakEquivalences (terminalEvaluation family lastIsTerminal) :=
  simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation family kan_values lastIsTerminal

end

end RelativeNerveExamples
