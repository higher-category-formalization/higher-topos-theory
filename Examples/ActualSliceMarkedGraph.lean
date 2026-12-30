module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceMarkedGraph
import all Examples.CofilteredSliceConeComparison
import all HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter3.MarkedLimits

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceMarkedGraph

/-- The point-to-two-point inclusion moves the source with the target fixed.
The classified graph is Cartesian along this inclusion at both endpoints. -/
theorem exists_actualSliceMarkedGraph_finiteInclusion :
    ∃ ψ : sliceClassifierSpaces.{0}.op ⟶ (LTop.{0} : SSet.{2}),
      ClassifiesCartesianFibration (targetEval spaces.{0}) (oppositeOfClassifier (ψ ≫ LTop.{0}.ι)) ∧
      let C := spaces.{0}
      let I := (Δ[1] : SSet.{1})
      let E := (ihom I).obj C
      let f : I ⟶ C := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
      let K := f.app _ (stdSimplex.obj₀Equiv.symm 1)
      let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{1}) ⟶ C)
      let i : P ⟶ E := pullback.fst _ _
      let a := arrowEndpoint C 0
      let U := SSet.uliftFunctor.{2, 1}
      let B := sliceClassifierSpaces.{0}
      let Z := cartesianClassifierPullback
        (actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{0}.ι)
      let G := MarkedSSet.diagramParameter
        ((MarkedSSet.sharpOver B).obj (Over.mk (U.map (i ≫ a)))) (MarkedSSet.flat.obj (U.obj I))
      ∃ (d : I ⟶ P) (g : G ⟶ Z),
        d ≫ i ≫ a = f ∧
        ∀ k : I _⦋0⦌, HigherToposTheory.IsCartesianEdge Z.hom.hom
          (lift ((uliftStdIso.{1, 2} ⦋1⦌).inv ≫ U.map d) (SSet.const (ULift.up k)) ≫ g.left.hom) := by
  obtain ⟨ψ, hψ⟩ := exists_spacesSliceLTopClassifier.{0}
  refine ⟨ψ, hψ, ?_⟩
  intro C I E f K P i a U B Z G
  let d₀ := curry (intervalMax ≫ f)
  have hd₁ : d₀ ≫ arrowEndpoint C 1 = SSet.const K := by
    change curry (intervalMax ≫ f) ≫ arrowEndpoint C 1 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc,
      ColimitTransformation.lift_const_one_intervalMax, SSet.const_comp]
  let d : I ⟶ P := pullback.lift d₀ (stdSimplex.isTerminalObj₀.from I) (by rw [hd₁, SSet.comp_const])
  have hd₀ : d ≫ i ≫ a = f := by
    rw [← Category.assoc, show d ≫ i = d₀ from pullback.lift_fst _ _ _]
    change curry (intervalMax ≫ f) ≫ arrowEndpoint C 0 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc,
      ColimitTransformation.lift_const_zero_intervalMax, Category.id_comp]
  obtain ⟨_, _, t, _, _, _, _, _, _, _, ht, _, h₀, h₁⟩ := exists_actualSliceGraphSections.{0}
  obtain ⟨_, g, _, _, _, _, _⟩ :=
    exists_markedGraphOfCertifiedActualSlice hψ K (stdSimplex.δ 2 ≫ t) ht h₀ (h₁ K)
  refine ⟨d, g, hd₀, ?_⟩
  intro k
  let b : (Δ[1] : SSet.{2}) ⟶ G.left.obj :=
    lift ((uliftStdIso.{1, 2} ⦋1⦌).inv ≫ U.map d) (SSet.const (ULift.up k))
  change HigherToposTheory.IsCartesianEdge Z.hom.hom (b ≫ g.left.hom)
  have hb : b ∈ G.left.marked := by
    change b ∈ (MarkedSSet.sharp.obj (U.obj P) ⊗ MarkedSSet.flat.obj (U.obj I)).marked
    apply (MarkedSSet.mem_tensorObj_marked_iff _ _ _).2
    refine ⟨?_, ?_⟩
    · trivial
    · change b ≫ snd (U.obj P) (U.obj I) ∈ (MarkedSSet.flat.obj (U.obj I)).marked
      rw [show b ≫ snd (U.obj P) (U.obj I) = SSet.const (ULift.up k) from lift_snd _ _]
      exact (MarkedSSet.mem_flat_marked_iff _ _).2 ⟨_, rfl⟩
  let χ := actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{0}.ι
  exact (((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1
    (cartesianClassifierPullback_rlp χ)).2 _).1 (g.left.map_mem hb)

end Examples.ActualSliceMarkedGraph
