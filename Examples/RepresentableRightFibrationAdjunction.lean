module

import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.FiberInitialSectionAdjunction
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter2.LocallyCartesianCriterion

/-!
The initial inclusion of the walking arrow preserves representable right fibrations
by pullback. Pullback along the terminal inclusion fails on the slice at the
initial vertex, so that inclusion has no right adjoint.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.CartesianIntervalCorrespondence
open scoped Simplicial

noncomputable section

private abbrev initialInclusion : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
private abbrev terminalInclusion : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (0 : Fin 2)
private abbrev projection : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

private theorem initialInclusion_associated :
    (correspondence projection).IsAssociatedLeft initialInclusion := by
  let hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{0})
  let : InnerFibration projection := hp.innerFibration
  apply isAssociatedLeft_of_fiberInitialSection hp initialInclusion
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  intro x
  let v := initialInclusion.app (op ⦋0⦌) x
  let d : (Δ[0] : SSet.{0}) ⟶ Δ[0] := SSet.const (projection.app (op ⦋0⦌) v)
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst projection d)
  let y := strictFiberVertex projection v rfl
  have hy : e.hom.app (op ⦋0⦌) y = v := strictFiberVertex_fst projection v rfl
  have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
    change initialInclusion.app (op ⦋0⦌) x = _
    rw [initialInclusion, stdSimplex.δ_one_eq_const]
    rfl
  let : (pullback projection d).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd projection d)
  change LeanFormalizations.Quasicategories.IsInitial _ y
  apply (SimplicialMap.isHInitial_iff_isInitial y).1
  apply (SimplicialMap.isHInitial_iff_of_iso e y).1
  rw [hy, hv]
  exact isHInitial_stdSimplex_zero

private theorem initialInclusion_preserves :
    ∀ ⦃E' E : SSet.{0}⦄ ⦃t : E' ⟶ E⦄ ⦃p' : E' ⟶ Δ[0]⦄ ⦃p : E ⟶ Δ[1]⦄,
      IsPullback t p' p initialInclusion → IsRepresentableRightFibration p →
        IsRepresentableRightFibration p' := by
  let : InnerFibration (correspondence projection).projection := innerFibration_totalOver projection
  obtain ⟨H, hH⟩ := initialInclusion_associated
  exact (IntervalCorrespondence.isCartesianFibration_iff_preservesRepresentableRightFibrations
    (correspondence projection) H hH).1 (isCartesianFibration_correspondence projection)

example : ∃ G : (Δ[1] : SSet.{0}) ⟶ Δ[0], IsQuasicategoryLeftAdjoint initialInclusion G := by
  exact (exists_rightAdjoint_iff_pullback_preservesRepresentability initialInclusion).2
    initialInclusion_preserves

example :
    ¬ IsRepresentableRightFibration
      (pullback.snd (simplicialOvercategoryProjection initialInclusion) terminalInclusion) := by
  rintro ⟨_, z, _⟩
  exact (isEmpty_simplicialOvercategoryFiber_stdSimplex initialInclusion terminalInclusion
    (by decide)).false z
