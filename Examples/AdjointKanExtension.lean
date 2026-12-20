module

import HigherToposTheory.Chapter5.AdjointKanExtension
import HigherToposTheory.Chapter3.MarkedPrisms
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.AdjointKanExtensionExamples

private abbrev I := (Δ[1] : SSet.{0})
private abbrev P := (Δ[0] : SSet.{0})

private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private instance : P.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 0
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private abbrev collapse : I ⟶ P := stdSimplex.isTerminalObj₀.from I
private abbrev last : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 1)

/-- The unit of the walking arrow's collapse sends the initial vertex along its forward edge. -/
private def unit : AdjunctionUnitTransformation collapse last where
  h := HornPrism.retraction MarkedSSet.maxFold
  h₀ := by
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change max (x j) 0 = x j
    exact max_eq_left (Fin.zero_le _)
  h₁ := by
    rw [SSet.comp_const]
    ext ⟨⟨n⟩⟩ : 1
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    change max (x j) 1 = 1
    exact max_eq_right (Fin.le_last _)
  rel := ((SSet.Subcomplex.isInitialBot (X := I)).isInitialObj (tensorRight I)).hom_ext _ _

private def terminalOppositeMappingSpace {n : ℕ} (x y : (Δ[n] : SSet.{0}).op _⦋0⦌)
    (h : stdSimplex.obj₀Equiv ((stdSimplex.opIso ⦋n⦌).hom.app (op ⦋0⦌) x) ≤
      stdSimplex.obj₀Equiv ((stdSimplex.opIso ⦋n⦌).hom.app (op ⦋0⦌) y)) :
    IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace x y) := by
  let a := (stdSimplex.opIso.{0} ⦋n⦌).hom
  let sq : IsPullback a a (𝟙 _) (𝟙 _) := IsPullback.of_horiz_isIso ⟨rfl⟩
  let pb := isPullback_rightMappingSpaceMap sq x y
  have hIso : IsIso (rightMappingSpaceMapTo (𝟙 (Δ[n] : SSet.{0}))
      (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) x) sq.w.symm)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) y) sq.w.symm)) := by
    rw [rightMappingSpaceMapTo, rightMappingSpaceMap_id, Category.id_comp]
    infer_instance
  letI := pb.isIso_fst_of_isIso
  have ht : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y)) := by
    simpa only [a, Equiv.symm_apply_apply] using isTerminal_rightMappingSpace_stdSimplex.{0} h
  exact ht.ofIso (asIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap a x y)).symm

private theorem unit_isUnit : unit.IsUnit := by
  intro x y
  let a := unit.mappingSpaceComparison x y
  have hs : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm y : P.op _⦋0⦌) (opObjEquiv.symm ((collapse).app (op ⦋0⦌) x))) :=
    terminalOppositeMappingSpace _ _ (by exact le_of_eq ((Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  have ht : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm (last.app (op ⦋0⦌) y) : I.op _⦋0⦌) (opObjEquiv.symm x)) :=
    terminalOppositeMappingSpace _ _ (by
      change (0 : Fin 2) ≤ _
      exact Fin.zero_le _)
  have ha : IsIso a := by
    rw [show a = (hs.uniqueUpToIso ht).hom from ht.hom_ext _ _]
    infer_instance
  exact toKanHomotopyCategory.map_isIso a

private theorem unit_edge_at_zero :
    IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm 0) ≫ unit.h = 𝟙 I := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  change max 0 (x j) = x j
  exact max_eq_right (Fin.zero_le _)

/-- Applying the public theorem to the collapse `Δ[1] → Δ[0]` and
the identity diagram on the walking arrow yields the last vertex with
the original forward edge as comparison at zero. -/
example :
    IsQuasicategoryLeftAdjoint collapse last ∧ (unit.leftExtension (𝟙 I)).IsLeftKan ∧
    (unit.leftExtension (𝟙 I)).target = last ∧
    IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm 0) ≫
      LeftExtensionCylinder.prismIn collapse ≫ (unit.leftExtension (𝟙 I)).toCylinder = 𝟙 I := by
  refine ⟨(isQuasicategoryLeftAdjoint_iff_exists_unitTransformation collapse last).2 ⟨unit, unit_isUnit⟩,
    unit_isUnit.isLeftKanExtension (𝟙 I), by simp, ?_⟩
  rw [AdjunctionUnitTransformation.prismIn_leftExtension_toCylinder, Category.comp_id, unit_edge_at_zero]

end HigherToposTheory.AdjointKanExtensionExamples
