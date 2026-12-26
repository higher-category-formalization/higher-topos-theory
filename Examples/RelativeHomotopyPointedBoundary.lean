module

import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct
import all HigherToposTheory.Chapter6.RelativeHomotopyPointedBoundary
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import HigherToposTheory.Chapter5.QuasicategoryAdjunction

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.RelativeHomotopyPointedBoundary

open RelativeHomotopyBoundary IntervalCorrespondence ParametrizedFatUndercategory

noncomputable section

private abbrev I : SSet.{0} := Δ[1]

private abbrev p : I ⊗ I ⟶ I := snd _ _

private lemma projection_cartesian : IsCartesianFibration p :=
  isCartesianFibration_productSnd I I

private lemma track_cartesian (v : I _⦋0⦌) :
    IsCartesianEdge p (intervalEdge v) := by
  refine (isCartesianEdge_productSnd_iff _).2 ?_
  rw [intervalEdge, lift_fst]
  have hh : IsIso (homMk (Edge.id v)) := by
    rw [HomotopyCategory.homMk_id]
    infer_instance
  apply isIso_homMk_of_edge_eq (Edge.id v) _ _ hh
  rw [Edge.id_edge, Edge.mk'_edge]
  apply SSet.yonedaEquiv.symm.injective
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private abbrev sourceFiber := pullback p (edgeEndpointPoint (𝟙 I) 0)

private def horizontal : I ⟶ sourceFiber :=
  pullback.lift (intervalFace I 0) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    change lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ snd _ _ = _
    rw [lift_snd]
    rw [edgeEndpointPoint_zero, Category.comp_id, stdSimplex.δ_one_eq_const, SSet.comp_const])

private abbrev start : (Δ[0] : SSet.{0}) ⟶ sourceFiber :=
  stdSimplex.δ (1 : Fin 2) ≫ horizontal

private abbrev finish : (Δ[0] : SSet.{0}) ⟶ sourceFiber :=
  stdSimplex.δ (0 : Fin 2) ≫ horizontal

private def mark : Edge (SSet.yonedaEquiv start) (SSet.yonedaEquiv finish) :=
  ⟨SSet.yonedaEquiv horizontal,
    by change sourceFiber.δ (1 : Fin 2) (SSet.yonedaEquiv horizontal) = _
       rw [← stdSimplex.yonedaEquiv_δ_comp],
    by change sourceFiber.δ (0 : Fin 2) (SSet.yonedaEquiv horizontal) = _
       rw [← stdSimplex.yonedaEquiv_δ_comp]⟩

private theorem mark_source_ne_target : SSet.yonedaEquiv start ≠ SSet.yonedaEquiv finish := by
  intro h
  have hh := congrArg (fun w ↦ SSet.yonedaEquiv.symm w ≫ pullback.fst p _ ≫ fst I I) h
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hh
  change (stdSimplex.δ (1 : Fin 2) ≫ horizontal) ≫ pullback.fst _ _ ≫ fst I I =
    (stdSimplex.δ (0 : Fin 2) ≫ horizontal) ≫ pullback.fst _ _ ≫ fst I I at hh
  simp only [Category.assoc, horizontal, pullback.lift_fst_assoc, intervalFace, lift_fst,
    Category.comp_id] at hh
  exact (by decide : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I) ≠ stdSimplex.δ 0) hh

private theorem mark_initial (j : Fin 2) :
    (stdSimplex.δ j ≫ horizontal) ≫ pullback.fst p _ =
      stdSimplex.δ (1 : Fin 2) ≫ intervalEdge (stdSimplex.obj₀Equiv.symm j.rev) := by
  rw [Category.assoc, horizontal, pullback.lift_fst]
  apply CartesianMonoidalCategory.hom_ext <;>
    fin_cases j <;>
    simp [intervalEdge, intervalFace, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
      SSet.comp_const]

/-- The Cartesian comparison commutes with a mark whose endpoints differ in the actual source
fiber of the projection from the simplicial square. -/
theorem moving_cartesian_mark :
    SSet.yonedaEquiv start ≠ SSet.yonedaEquiv finish ∧
      ∃ (T₀ : CartesianLiftSourceTriangle p (intervalEdge markStart ≫ 𝟙 _)
          (intervalEdge markStart ≫ 𝟙 _) (𝟙 I) start start)
        (T₁ : CartesianLiftSourceTriangle p (intervalEdge markEnd ≫ 𝟙 _)
          (intervalEdge markEnd ≫ 𝟙 _) (𝟙 I) finish finish),
        homMk mark ≫ homMk T₁.edge = homMk T₀.edge ≫ homMk mark := by
  let hp := projection_cartesian
  have base (v : I _⦋0⦌) : (intervalEdge v ≫ 𝟙 _) ≫ p = 𝟙 I := by
    rw [Category.comp_id]
    exact lift_snd _ _
  have cart (v : I _⦋0⦌) : IsCartesianEdge p (intervalEdge v ≫ 𝟙 (I ⊗ I)) := by
    rw [Category.comp_id]
    exact track_cartesian v
  have hStart := mark_initial (1 : Fin 2)
  rw [show (1 : Fin 2).rev = 0 by decide] at hStart
  have hEnd := mark_initial (0 : Fin 2)
  rw [show (0 : Fin 2).rev = 1 by decide] at hEnd
  obtain ⟨T₀⟩ := exists_cartesianLiftSourceTriangle hp
    (cart markStart) (cart markStart) rfl (base _) (base _)
    (edgeEndpointPoint_zero _).symm start start (by simpa only [Category.comp_id] using hStart)
      (by simpa only [Category.comp_id] using hStart)
  obtain ⟨T₁⟩ := exists_cartesianLiftSourceTriangle hp
    (cart markEnd) (cart markEnd) rfl (base _) (base _)
    (edgeEndpointPoint_zero _).symm finish finish (by simpa only [Category.comp_id] using hEnd)
      (by simpa only [Category.comp_id] using hEnd)
  have hs : intervalFace I 0 ≫ 𝟙 (I ⊗ I) =
      SSet.yonedaEquiv.symm mark.edge ≫ pullback.fst p (edgeEndpointPoint (𝟙 I) 0) := by
    rw [Category.comp_id, show mark.edge = SSet.yonedaEquiv horizontal from rfl,
      Equiv.symm_apply_apply, horizontal, pullback.lift_fst]
  refine ⟨mark_source_ne_target, T₀, T₁, ?_⟩
  exact CartesianLiftSourceTriangle.mark_natural hp (𝟙 I) rfl (𝟙 _) (𝟙 _)
    (by simp) (by simp) rfl cart cart mark mark hs hs T₀ T₁

end

end HigherToposTheory.Examples.RelativeHomotopyPointedBoundary
