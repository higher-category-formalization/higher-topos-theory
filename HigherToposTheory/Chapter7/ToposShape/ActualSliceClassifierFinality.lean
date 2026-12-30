module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifierFiber
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceStrictClassifierMap
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeInverseImage
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback

/-!
# Finality of the actual classifier identity

Choose one attached graph over the target L before varying the source K.
Its strict fiber calculation identifies the original classifier map at
every point, including the exact identity of the join presentation.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original slice classifier takes the represented identity to a final
object of the represented geometric right fibration. -/
theorem isFinal_actualSliceClassifierSliceMap_identity
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (L : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let ρ := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up L
    let t : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let R := (Over.pullback ρ).obj (Over.mk (simplicialOvercategoryProjection (t ≫ ρ)))
    IsFinal R.left ((actualSliceClassifierSliceMap ψ L).left.app (op ⦋0⦌)
      (overcategoryVertex (Edge.id k))) := by
  intro B ρ k t R
  let C := spaces.{u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const L
  let S := Over.mk (U.map (pullback.fst (targetEval C) d ≫ arrowEndpoint C 0))
  let P := Over.mk (simplicialOvercategoryProjection t)
  let D := pushout (SSet.yonedaEquiv.symm L) (stdSimplex.δ (0 : Fin 2))
  obtain ⟨j, l, _, hj, hJ, hEnd, hCoeff, hCart, hc, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{u}
  obtain ⟨τ, h₀, _, hInput, hVert, hStart, hSrc, hTgt⟩ :=
    exists_actualSliceGraphTriangle.{u} j l hj hJ hEnd hCoeff hCart hc
  obtain ⟨N, G, hN, hNr, _, _, hNG, H, hBase, hL, hH, hEdges, hAt⟩ :=
    exists_actualSliceAttachedGraph L j l hj hJ hEnd hCoeff hCart τ h₀ hVert hStart hInput
      hc hSrc (hTgt L)
  obtain ⟨c, hproj, hC, he⟩ := exists_actualSliceOriginalMarkedCoefficientChart hψ
  obtain ⟨m, e, g, hu, hs, _, hId, h⟩ := exists_actualSliceAttachedClassifier ψ L D c hproj hC
    he.categoricalEquivalences N G H hNG hBase hEdges hAt
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hP : rightFibrations P.hom := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection t)
  have hS : rightFibrations S.hom := rightFibrations_ulift (rightFibrations_actualStrictSource d)
  have hR : rightFibrations R.hom := rightFibrations.pullback_snd _ _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection (t ≫ ρ)))
  have hm : RightFibrationPointwiseEquivalence m := by
    intro s
    obtain ⟨v, rfl⟩ := (SSet.yonedaEquiv (X := B) (n := ⦋0⦌)).symm.surjective s
    rw [SSet.yonedaEquiv_symm_zero]
    obtain ⟨K⟩ := v
    obtain ⟨b, V, hb, ha, hV, hTest⟩ := exists_actualSliceAttachedMappingFiber K L
      j l hj hJ hEnd hCoeff hCart τ h₀ hVert hStart hInput N H hN hNr hBase hL hH
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFiber⟩ :=
      exists_actualSliceClassifierFiberComparison ψ K L D c hproj hC he.categoricalEquivalences
        b V H N m e g hu hb ha hV hs (by simpa only [Category.assoc] using h) hTest
    let s : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up K)
    let : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
    let : (pullback S.hom s).KanComplex := kanComplex_pullback_of_rightFibrations _ hS _
    let : (pullback R.hom s).KanComplex := kanComplex_pullback_of_rightFibrations _ hR _
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan
      (show pullback S.hom s ⟶ pullback R.hom s from ((Over.pullback s).map m).left)).1 hFiber
  let a := actualSliceStrictSourceComparison L ≫ m
  have hA : RightFibrationPointwiseEquivalence a := rightFibrationPointwiseEquivalence_comp
    hP hS hR (rightFibrationPointwiseEquivalence_actualSliceStrictSourceComparison L) hm
  let : InnerFibration R.hom := ⟨rightFibrations_le_innerFibrations _ hR⟩
  let : (simplicialOvercategory t).Quasicategory := quasicategory_simplicialOvercategory t
  let : P.left.Quasicategory := quasicategory_simplicialOvercategory t
  let : R.left.Quasicategory := quasicategory_of_innerFibration R.hom
  have hE := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence a hP hR).1 hA
  rw [← hId]
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hE (overcategoryVertex (Edge.id k))).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 (isFinal_overcategoryVertex_id k)))

/-- The comparison of the two represented right fibrations is pointwise
an equivalence on the original base. -/
theorem rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (L : spaces.{u} _⦋0⦌) :
    RightFibrationPointwiseEquivalence (actualSliceClassifierSliceMap ψ L) :=
  rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_of_isFinal_identity_image ψ L
    (isFinal_actualSliceClassifierSliceMap_identity hψ L)

/-- In the actual restricted marked transport the same represented
identity is final, for every choice of the pointwise comparison. -/
theorem isFinal_actualSliceClassifierSliceMap_markedImage
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) (L : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up L
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
    let X := (actualSliceRawClassifierCoefficient ψ L).1
    let Q := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    ∀ s : P ⟶ Q, RightFibrationPointwiseEquivalence s →
      IsFinal Q.left (((actualSliceClassifierSliceMap ψ L) ≫ s).left.app (op ⦋0⦌)
        (overcategoryVertex (Edge.id k))) := by
  intro B b k d P X Q s hs
  exact (rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_iff_isFinal_markedImage
    ψ L s hs).1 (rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap hψ L)

end HigherToposTheory.ToposShape
