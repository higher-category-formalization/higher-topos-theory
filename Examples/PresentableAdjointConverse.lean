module

import HigherToposTheory.Chapter5.PresentableAdjointConverse
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams

/-!
# Both halves of HTT Remark 5.2.3.6 on a moving functor

Evaluation at the vertex `0` on `printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0}` is a
nonconstant functor between quasicategories satisfying the printed Definition 5.5.0.1 (accessible
in the sense of Definition 5.4.2.1, with small colimits). It preserves small colimits, so the
colimit half of the converse gives a right adjoint `G`. By Proposition 5.2.3.5 `G` is accessible
in the sense of the printed Definition 5.4.2.5 and preserves small limits, and the limit half of
the converse applied to `G` returns a left adjoint of `G`.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.AdjointPreservationConverse
open scoped Simplicial

namespace HigherToposTheoryExamples.PresentableAdjointConverse

noncomputable section

/-- Evaluation at the vertex `0`, as a functor `printedPresheaves Δ[1] ⟶ spaces`. -/
abbrev ev : printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0} :=
  evalAtVertex (ULift.up (SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) :
    ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}).op) _⦋0⦌) spaces.{0}

theorem printedPresheaves_printed :
    IsIndAccessible.{0} (printedPresheaves (Δ[1] : SSet.{0})) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1} (printedPresheaves (Δ[1] : SSet.{0})) :=
  isPresentableQuasicategory_iff_isIndAccessible.1
    (isPresentableQuasicategory_printedPresheaves (Δ[1] : SSet.{0}))

/-- `ev` is not constant: it sends the constant empty presheaf and the constant point presheaf
to different spaces. -/
theorem ev_nonconstant : ∃ x y, ev.app (op ⦋0⦌) x ≠ ev.app (op ⦋0⦌) y := by
  let x₀ : (printedPresheaves (Δ[1] : SSet.{0})) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan (discreteKan (PEmpty : Type 0))))
  let x₁ : (printedPresheaves (Δ[1] : SSet.{0})) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan onePointSpace.{0}))
  refine ⟨x₀, x₁, ?_⟩
  have hx₀ : ev.app (op ⦋0⦌) x₀ = spaces.ofKan (discreteKan (PEmpty : Type 0)) :=
    evalAtVertex_functionSpaceVertexEquiv _ _
  have hx₁ : ev.app (op ⦋0⦌) x₁ = spaces.ofKan onePointSpace.{0} :=
    evalAtVertex_functionSpaceVertexEquiv _ _
  rw [hx₀, hx₁]
  intro hEq
  have hObj := congrArg (fun z ↦ (spaces.vertexEquiv z).obj _⦋0⦌) hEq
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hObj
  exact PEmpty.elim (cast hObj.symm PUnit.unit)

theorem ev_preservesSmallColimits : PresheafAmbient.PreservesSmallColimits.{0} ev :=
  fun {_} _ q hq ↦ (isColimitDiagram_functorSpaces_iff q).1 hq _

/-- Both halves of Remark 5.2.3.6, in the printed definitions, on `ev` and its right adjoint. -/
example : ∃ G : spaces.{0} ⟶ printedPresheaves (Δ[1] : SSet.{0}),
    IsQuasicategoryLeftAdjoint ev G ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{0} G ∧ PreservesSmallLimits.{0} G ∧
      ∃ L : printedPresheaves (Δ[1] : SSet.{0}) ⟶ spaces.{0}, IsQuasicategoryLeftAdjoint L G := by
  have hP := printedPresheaves_printed
  have hS := isIndAccessible_and_admitsSmallColimits_spaces.{0}
  obtain ⟨G, hG⟩ :=
    (adjointPreservation_converse_of_isIndAccessible hP hS ev).1.2 ev_preservesSmallColimits
  obtain ⟨hAcc, hLim⟩ := (adjointPreservation_converse_of_isIndAccessible hS hP G).2.1 ⟨ev, hG⟩
  exact ⟨G, hG, hAcc, hLim,
    (adjointPreservation_converse_of_isIndAccessible hS hP G).2.2 ⟨hAcc, hLim⟩⟩

/-- The same statement at smallness universe `0` with ambient simplicial sets in universe `2`. -/
example {C D : SSet.{2}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : IsPresentableQuasicategory.{0, 2} C) (hD : IsPresentableQuasicategory.{0, 2} D) :
    ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔
        PresheafAmbient.PreservesSmallColimits.{0} F) ∧
      ((∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
        IsAccessibleFunctor.{0, 2} F ∧ PreservesSmallLimits.{0} F) :=
  adjointPreservation_converse_inAmbient.{0, 2} F hC hD

end

end HigherToposTheoryExamples.PresentableAdjointConverse
