import HigherToposTheory.Chapter4.CoherentUnstraighteningAdjointEquivalence
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones

/-!
# A right fibration with unequal fibers over the walking arrow

The inclusion of the initial vertex has a point over that vertex and no
point over the terminal vertex. Its actual coherent unstraightening
representative has the same two properties.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

namespace CoherentUnstraighteningEssentialSurjectivityExample

private abbrev S := (Δ[1] : SSet.{0})
private abbrev start : (Δ[0] : SSet.{0}) ⟶ S := stdSimplex.δ (1 : Fin 2)
private abbrev finish : (Δ[0] : SSet.{0}) ⟶ S := stdSimplex.δ (0 : Fin 2)

private theorem noPointOverFinish : IsEmpty (Over.mk finish ⟶ Over.mk start) := by
  constructor
  intro m
  have h := Over.w m
  change m.left ≫ stdSimplex.δ (1 : Fin 2) = stdSimplex.δ (0 : Fin 2) at h
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at h
  have hv := congrArg (fun k : (Δ[0] : SSet.{0}) ⟶ S ↦ SSet.yonedaEquiv k 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) hv

example : ∃ (F : SimplicialPresheafDiagram (coherentRealization.obj S)),
    let U := (coherentUnstraighteningFunctor (𝟙 (coherentRealization.obj S))).obj F
    SimplicialPresheafDiagram.ProjectivelyCofibrant _ F ∧
      (∀ b, (F.presheaf.value b).KanComplex) ∧
      Nonempty (Over.mk start ⟶ U) ∧ IsEmpty (Over.mk finish ⟶ U) := by
  obtain ⟨F, m, hC, hF, n, _, _⟩ :=
    coherentUnstraightening_essentiallySurjective (Over.mk start) rightFibrations_initialEndpoint
  exact ⟨F, hC, hF, ⟨n⟩, ⟨fun q ↦ noPointOverFinish.false (q ≫ m)⟩⟩

end CoherentUnstraighteningEssentialSurjectivityExample
