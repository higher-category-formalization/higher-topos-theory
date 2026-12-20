module

import HigherToposTheory.Chapter2.ContravariantModelCategory
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Equivalence tests over the interval

The walking-isomorphism cylinder gives a non-monic equivalence over `Δ[1]`.
The initial endpoint inclusion fails the test on the strict terminal fiber.
-/

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst lift snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RightFibrationEquivalenceTestsExamples

noncomputable section

private abbrev B := (Δ[1] : SSet.{0})
private abbrev base : Over B := Over.mk (𝟙 B)
private abbrev terminalVertex : (Δ[0] : SSet.{0}) ⟶ B := stdSimplex.δ (0 : Fin 2)
private abbrev projection : B ⊗ coherentIso.{0} ⟶ B := fst _ _
private abbrev initialVertex : (Δ[0] : SSet.{0}) ⟶ B := stdSimplex.δ (1 : Fin 2)

private def collapse : Over.mk projection ⟶ base := Over.homMk projection (Category.comp_id _)
private def inclusion : Over.mk initialVertex ⟶ base := Over.homMk initialVertex (Category.comp_id _)

private theorem base_rightFibration : rightFibrations base.hom := by
  intro X Y j _
  change HasLiftingProperty j (𝟙 B)
  infer_instance

example : ∃ M : ModelCategory (Over B), letI := M
    RightFibrationPointwiseEquivalence collapse ∧ weakEquivalences (Over B) collapse ∧
      SimplicialMap.IsCategoricalEquivalence collapse.left ∧ ¬ Mono collapse.left := by
  have hProj : (monomorphisms SSet.{0}).rlp projection := coherentIso.rlp_cylinder_fst B
  have hp : rightFibrations (Over.mk projection).hom := by
    rintro _ _ _ ⟨_, _⟩
    exact hProj _ inferInstance
  have hTests := rightFibrationEquivalenceTests_tfae collapse hp base_rightFibration
  have hPoint : RightFibrationPointwiseEquivalence collapse := by
    intro v
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{0}).rlp.of_isPullback
        (isPullback_vertexFiberMap _ _ _ collapse.w v) hProj)
  obtain ⟨M, _, hW, _⟩ := exists_contravariantModelCategory B
  let := M
  refine ⟨M, hPoint, ?_, (hTests.out 1 3).1 hPoint, ?_⟩
  · rw [hW]
    exact (hTests.out 1 2).1 hPoint
  · intro hMono
    let : Mono projection := hMono
    let vertex (x : coherentIso.{0} _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ B ⊗ coherentIso.{0} :=
      lift terminalVertex (SSet.const x)
    have h : vertex coherentIso.x₀ = vertex coherentIso.x₁ := by
      apply (cancel_mono projection).1
      simp [vertex, projection]
    apply coherentIso_x₀_ne_x₁
    simpa only [vertex, CartesianMonoidalCategory.lift_snd, SSet.yonedaEquiv_const] using
      congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ snd B coherentIso.{0})) h

example : ¬ HasSimplicialHomotopyInverse
      (vertexFiberMap initialVertex base.hom inclusion.left inclusion.w terminalVertex) ∧
    ¬ contravariantHEquivalences B inclusion ∧ ¬ SimplicialMap.IsCategoricalEquivalence inclusion.left := by
  have hFiber : ¬ HasSimplicialHomotopyInverse
      (vertexFiberMap initialVertex base.hom inclusion.left inclusion.w terminalVertex) := by
    rintro ⟨inverse, _, _⟩
    let vertex : (Δ[0] : SSet.{0}) ⟶ pullback base.hom terminalVertex :=
      pullback.lift terminalVertex (𝟙 _) (by
        change terminalVertex ≫ 𝟙 B = 𝟙 _ ≫ terminalVertex
        simp)
    let liftVertex := vertex ≫ inverse
    have h : (liftVertex ≫ pullback.fst initialVertex terminalVertex) ≫ initialVertex =
        terminalVertex := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      rw [show liftVertex ≫ pullback.snd initialVertex terminalVertex = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
    change (liftVertex ≫ pullback.fst initialVertex terminalVertex) ≫ stdSimplex.δ (1 : Fin 2) =
      terminalVertex at h
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at h
    have hVertices := congrArg (fun k : (Δ[0] : SSet.{0}) ⟶ B ↦ SSet.yonedaEquiv k 0) h
    exact (by decide : (0 : Fin 2) ≠ 1) hVertices
  have hTests := rightFibrationEquivalenceTests_tfae inclusion rightFibrations_initialEndpoint
    base_rightFibration
  refine ⟨hFiber, ?_, ?_⟩
  · intro h
    have hPoint : RightFibrationPointwiseEquivalence inclusion := (hTests.out 2 1).1 h
    exact hFiber (hPoint terminalVertex)
  · intro h
    have hPoint : RightFibrationPointwiseEquivalence inclusion := (hTests.out 3 1).1 h
    exact hFiber (hPoint terminalVertex)

end

end RightFibrationEquivalenceTestsExamples
