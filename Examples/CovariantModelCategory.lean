module

import HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter2.CovariantSimplicialModel

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace CovariantModelCategoryExamples

private abbrev interval := (Δ[1] : SSet.{u})

private abbrev fullBoundary := covariantBoundaryInclusion (𝟙 interval.{u})

private abbrev firstHorn :
    Over.mk ((horn 1 (0 : Fin 2)).ι ≫ 𝟙 interval.{u}) ⟶ Over.mk (𝟙 interval.{u}) :=
  Over.homMk (horn 1 (0 : Fin 2)).ι rfl

private theorem firstHorn_no_self_lift : ¬ HasLiftingProperty firstHorn.{u} firstHorn.{u} := by
  intro h
  let sq : CommSq (𝟙 _) firstHorn.{u} firstHorn.{u} (𝟙 _) := ⟨by simp⟩
  let e : interval.{u} _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have h₁ := congrArg (fun f ↦ f.left.app (op ⦋1⦌) e) sq.fac_right
  let x := sq.lift.left.app (op ⦋1⦌) e
  change x.val = e at h₁
  have he : e ∈ (horn 1 (0 : Fin 2)).obj (op ⦋1⦌) := h₁ ▸ x.property
  obtain ⟨j, _, hj⟩ := (mem_horn_iff_notMem_range e (0 : Fin 2)).1 he
  exact hj ⟨j, stdSimplex.objEquiv_symm_apply.{u} (𝟙 ⦋1⦌) j⟩

/-- Over the identity interval, the full boundary is a generating cofibration.
The first horn is a trivial cofibration and cannot be a fibration, as the
identity square on the inclusion has no lift of the nondegenerate edge. -/
example : ∃ M : ModelCategory (Over interval.{u}), letI := M
    Cofibration fullBoundary.{u} ∧ trivialCofibrations (Over interval.{u}) firstHorn.{u} ∧
      ¬ Fibration firstHorn.{u} := by
  obtain ⟨M, _, _, hC, hW, hF, hGen, -⟩ := exists_covariantModelCategory interval.{u}
  let := M
  have hHorn := covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne firstHorn.{u}
    (fun _ _ _ q ↦ q 0 0 (by decide))
  refine ⟨M, (cofibration_iff _).2 ?_, ?_, ?_⟩
  · rw [hGen]
    exact le_weakSaturation _ _ (covariantBoundaryGenerators_boundaryInclusion (𝟙 interval.{u}))
  · rw [trivialCofibrations, hC, hW]
    exact hHorn
  · intro hf
    have hp := (fibration_iff _).1 hf
    rw [hF] at hp
    exact firstHorn_no_self_lift ((covariantHFibrations_iff _).1 hp _ hHorn.1 hHorn.2)

/-- The covariant model structure also has the shared-test variants as its weak
equivalences and fibrations. Over the identity interval the first horn is not a
fibration in that variant either. -/
example : ∃ M : ModelCategory (Over interval.{u}), letI := M
    weakEquivalences (Over interval.{u}) = covariantEquivalences interval.{u} ∧
      fibrations (Over interval.{u}) = covariantFibrations interval.{u} ∧
        ¬ covariantFibrations interval.{u} firstHorn.{u} := by
  obtain ⟨M, _, _, -, hW, hF, -, -⟩ := exists_covariantModelCategory interval.{u}
  refine ⟨M, hW.trans (covariantHEquivalences_eq_covariantEquivalences _),
    hF.trans (covariantHFibrations_eq_covariantFibrations _), fun hp ↦ ?_⟩
  rw [← covariantHFibrations_eq_covariantFibrations] at hp
  have hHorn := covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne firstHorn.{u}
    (fun _ _ _ q ↦ q 0 0 (by decide))
  exact firstHorn_no_self_lift ((covariantHFibrations_iff _).1 hp _ hHorn.1 hHorn.2)

/-- Over the identity interval, one trivial pushout-product uses the horn
inclusion in the slice and the boundary inclusion as parameter. The other
uses the boundary inclusion in the slice and the horn inclusion as parameter. -/
example : ∃ M : ModelCategory (Over interval.{u}), letI := M
    trivialCofibrations (Over interval.{u}) (sliceSimplicialPushoutProduct firstHorn.{u} ∂Δ[1].ι) ∧
      trivialCofibrations (Over interval.{u}) (sliceSimplicialPushoutProduct fullBoundary.{u} Λ[1, 0].ι) := by
  obtain ⟨M, hC, hW, _, _, _, _, _, hPush⟩ := exists_covariantSimplicialModelCategory interval.{u}
  let := M
  have hHorn : trivialCofibrations (Over interval.{u}) firstHorn.{u} := by
    rw [trivialCofibrations, hC, hW]
    exact covariantCofibrations_inf_covariantHEquivalences_of_isLeftAnodyne firstHorn.{u}
      (fun _ _ _ q ↦ q 0 0 (by decide))
  have hBoundary : cofibrations (Over interval.{u}) fullBoundary.{u} := by
    rw [hC]
    exact (covariantCofibrations_iff _).2 inferInstance
  exact ⟨M,
    (hPush firstHorn.{u} ∂Δ[1].ι hHorn.1 inferInstance).2 (Or.inl hHorn),
    (hPush fullBoundary.{u} Λ[1, 0].ι hBoundary inferInstance).2
      (Or.inr (anodyneExtensions.horn_ι 0))⟩

end CovariantModelCategoryExamples
