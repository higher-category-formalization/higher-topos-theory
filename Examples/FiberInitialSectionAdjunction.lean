module

import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter3.MarkedCartesianFibrations

/-!
The projection from the walking arrow to the point has the inclusion of its
initial vertex as a left adjoint. The witness uses the actual strict fiber of
the projection.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev project : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

private abbrev initialSection : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

example : IsQuasicategoryLeftAdjoint initialSection project := by
  let hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{0})
  let : InnerFibration project := hp.innerFibration
  apply isQuasicategoryLeftAdjoint_of_fiberInitialSection hp initialSection
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := initialSection.app (op ⦋0⦌) x
  let d : (Δ[0] : SSet.{0}) ⟶ Δ[0] := SSet.const (project.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst project d)
  let y := strictFiberVertex project v rfl
  have hy : e.hom.app (op ⦋0⦌) y = v := strictFiberVertex_fst project v rfl
  have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
    change initialSection.app (op ⦋0⦌) x = _
    rw [initialSection, stdSimplex.δ_one_eq_const]
    rfl
  let : (pullback project d).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd project d)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [hy, hv]
  exact isHInitial_stdSimplex_zero
