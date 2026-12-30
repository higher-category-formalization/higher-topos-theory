module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientInverseImage

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open HigherToposTheory.ToposShape
open scoped Simplicial

namespace Examples.ActualSliceCoefficientInverseImage

/-- The genuine base edge from the empty space to the point changes vertices,
and the chosen family's entire coefficient functor at its source is inverse image. -/
theorem actualSliceCoefficient_inverseImage_emptyToPoint :
    let C := spaces.{0}
    let E := (ihom (Δ[1] : SSet.{1})).obj C
    let k := spaces.ofKan (discreteKan PEmpty.{1})
    ∃ (j : C ⟶ E) (l : (Δ[1] : SSet.{1}) ⟶ (ihom (C ⊗ C)).obj E)
        (hl : l ≫ (ihom (C ⊗ C)).map (targetEval C) = swapFamily (fst C C ≫ j)),
      edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) 0 ≠
        edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) 1 ∧
      IsInverseImageFunctor (actualSliceCoefficientFiberFunctor j l hl k 0) ∧
      IsQuasicategoryLeftAdjoint
        (pullback.fst (targetEval C) (edgeEndpointPoint (actualSliceCoefficientBaseEdge j k) 0) ≫
          arrowEndpoint C 0) (actualSliceCoefficientFiberFunctor j l hl k 0) := by
  intro C E k
  obtain ⟨j, l, _, hj₀, hj₁, hl₀, hlp, hl, _, _, _, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{0}
  refine ⟨j, l, hlp, ?_, isInverseImageFunctor_actualSliceCoefficientFiberFunctor
    j l hj₀ hj₁ hl₀ hlp hl k,
    isQuasicategoryLeftAdjoint_actualSliceCoefficientFiberFunctor j l hj₀ hj₁ hl₀ hlp hl k⟩
  rw [actualSliceCoefficientBaseEdge_endpoint, actualSliceCoefficientBaseEdge_endpoint, hj₀]
  change SSet.const (X := (Δ[0] : SSet.{1})) k ≠
    SSet.const ((j ≫ targetEval C).app (op ⦋0⦌) k)
  rw [hj₁]
  change SSet.const (X := (Δ[0] : SSet.{1})) k ≠ SSet.const (spaces.ofKan onePointSpace.{0})
  intro h
  have hv : spaces.ofKan (discreteKan PEmpty.{1}) = spaces.ofKan onePointSpace.{0} := by
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  have hh := congrArg (fun y : C _⦋0⦌ ↦ (spaces.vertexEquiv y).obj _⦋0⦌) hv
  simp only [spaces.vertexEquiv_ofKan] at hh
  change PEmpty.{1} = PUnit.{1} at hh
  exact PEmpty.elim (cast hh.symm PUnit.unit)

end Examples.ActualSliceCoefficientInverseImage
