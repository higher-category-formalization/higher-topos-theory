module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifiedInverseImage

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.ToposShape HigherToposTheory.EtaleSliceFibration
open scoped Simplicial

namespace Examples.ActualSliceClassifiedInverseImage

/-- Over the empty space and the point, one actual marked coefficient section
has inverse-image fiber functors over two distinct slice indices. -/
theorem exists_actualMarkedCoefficient_preserves_at_empty_and_point
    {Z : MarkedSSetOver sliceClassifierSpaces.{0}}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (c : SSet.uliftFunctor.{2, 1}.obj ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) ⟶ Z.left.obj)
    (hc : c ≫ Z.hom.hom = SSet.uliftFunctor.{2, 1}.map (targetEval spaces.{0}))
    (hcCart : ∀ e : (Δ[1] : SSet.{2}) ⟶
        SSet.uliftFunctor.{2, 1}.obj ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}),
      HigherToposTheory.IsCartesianEdge (SSet.uliftFunctor.{2, 1}.map (targetEval spaces.{0})) e →
        HigherToposTheory.IsCartesianEdge Z.hom.hom (e ≫ c))
    (hcEq : SimplicialMap.IsCategoricalEquivalence c) :
    let B := sliceClassifierSpaces.{0}
    let p := MarkedSSet.coefficientProjection B Z
    let e : B _⦋0⦌ := ULift.up (spaces.ofKan (discreteKan PEmpty.{1}))
    let t : B _⦋0⦌ := ULift.up (spaces.ofKan onePointSpace.{0})
    ∃ s : Over.mk (𝟙 B) ⟶ Over.mk p,
      p.app (op ⦋0⦌) (s.left.app (op ⦋0⦌) e) ≠
        p.app (op ⦋0⦌) (s.left.app (op ⦋0⦌) t) ∧
      (∀ x : B _⦋0⦌, PresheafAmbient.PreservesSmallColimits.{0}
        (coefficientVertexFunctor hZ (s.left.app (op ⦋0⦌) x)) ∧
        HigherToposTheory.IsLeftExact (coefficientVertexFunctor hZ (s.left.app (op ⦋0⦌) x))) := by
  intro B p e t
  obtain ⟨j, l, _, hj₀, hj₁, hl₀, hlp, hl, hlCart, _, _, _⟩ :=
    exists_coherentActualSliceCoefficientSection.{0}
  let m := actualSliceRawCoefficientMarkedFamily hZ c hc hcCart j l hj₀ hlp hlCart
  let s := actualSliceRawCoefficientMarkedSection Z m
  refine ⟨s, ?_, ?_⟩
  · intro h
    have hw : s.left ≫ p = 𝟙 B := Over.w s
    have hp (x : B _⦋0⦌) : p.app (op ⦋0⦌) (s.left.app (op ⦋0⦌) x) = x :=
      congrArg (fun f : B ⟶ B ↦ f.app (op ⦋0⦌) x) hw
    have hv : spaces.ofKan (discreteKan PEmpty.{1}) = spaces.ofKan onePointSpace.{0} :=
      congrArg ULift.down ((hp e).symm.trans (h.trans (hp t)))
    have hh := congrArg (fun y : spaces.{0} _⦋0⦌ ↦ (spaces.vertexEquiv y).obj _⦋0⦌) hv
    simp only [spaces.vertexEquiv_ofKan] at hh
    change PEmpty.{1} = PUnit.{1} at hh
    exact PEmpty.elim (cast hh.symm PUnit.unit)
  · rintro ⟨k⟩
    exact inverseImage_actualSliceRawCoefficientMarkedSection hZ c hc hcCart hcEq
      j l hj₀ hj₁ hl₀ hlp hl m
      (actualSliceRawCoefficientMarkedFamily_left_hom hZ c hc hcCart j l hj₀ hlp hlCart) k

end Examples.ActualSliceClassifiedInverseImage
