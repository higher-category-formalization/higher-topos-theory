module

import HigherToposTheory.Chapter3.RelativeNerveStraighteningEquivalence
import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointIdentity
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The straightening comparison for the edge of `N([1])`

Take `C = [1]` and `X = N([1])` over itself, which is an edge. At the object `1` the left adjoint
of the relative nerve has the value `N([1] / 1)`, again an edge. The value of straightening has
vertices for the chains `{0, 1}` and `{1}`, and the comparison sends them to the vertices `0` and
`1`. So `α_C(X)` is not constant at `1`. By HTT Lemma 3.2.5.17 (1) it is a weak homotopy
equivalence there, so the value of straightening is weakly contractible.

With the minimal marking on `X`, the target of the marked comparison at `1` has an unmarked edge
from `0` to `1`. The Cartesian equivalence of HTT Lemma 3.2.5.17 (2) therefore compares an edge, not
a point.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip pathPrefix mem_prefix)
open scoped Simplicial

namespace RelativeNerveStraighteningComparisonExamples

noncomputable section

private abbrev X : Over (nerve (Fin 2)) := Over.mk (𝟙 (nerve (Fin 2)))

/-- The edge from `0` to `1`. -/
private def edge : X.left _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

/-- The comparison at `1`. -/
private abbrev comparison :
    ((coherentStraighteningFunctor (ordinaryOppositeAugmentation (Fin 2))).obj
      ((overOpFunctor (nerve (Fin 2))).obj X)).presheaf.value (op (1 : Fin 2)) ⟶
        ((leftAdjointFunctor.obj X).obj 1).op :=
  SimplicialPresheafDiagram.component ((relativeNerveStraighteningComparison (Fin 2)).app X) (op 1)

/-- A chain in `{0, 1}` with largest element `1`, as a vertex of straightening at `1`. -/
private def chainVertex (p : pt.{0} (n := 1) (1 : Fin 2).rev ⟶ tip 1) :
    (((coherentStraighteningFunctor (ordinaryOppositeAugmentation (Fin 2))).obj
      ((overOpFunctor (nerve (Fin 2))).obj X)).presheaf.value (op (1 : Fin 2))) _⦋0⦌ :=
  (straighteningSimplexValue X edge 1).app (op ⦋0⦌) (ComposableArrows.mk₀ p)

/-- The vertex of `X` below the image of a chain. -/
private def imageVertex (p : pt.{0} (n := 1) (1 : Fin 2).rev ⟶ tip 1) : Fin 2 :=
  (show ComposableArrows (Fin 2) 0 from (leftAdjointValueToInput X 1).app (op ⦋0⦌)
    (opObjEquiv (comparison.app (op ⦋0⦌) (chainVertex p)))).obj 0

private theorem imageVertex_eq (p : pt.{0} (n := 1) (1 : Fin 2).rev ⟶ tip 1) :
    imageVertex p = (subdivisionMaximum 1 (pathPrefix p)).down.rev := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (straighteningSimplexValue_comparison_toInput X edge (1 : Fin 2)) (op ⦋0⦌))
      (ComposableArrows.mk₀ p)
  have h' := congrArg (fun z ↦ (show ComposableArrows (Fin 2) 0 from opObjEquiv z).obj 0) h
  refine h'.trans ?_
  let w : (Δ[1] : SSet.{0}) _⦋0⦌ :=
    opObjEquiv ((mixedHomWeight (1 : Fin 2)).app (op ⦋0⦌) (ComposableArrows.mk₀ p))
  have hw : w 0 = (subdivisionMaximum 1 (pathPrefix p)).down.rev :=
    mixedHomWeight_vertex (1 : Fin 2) (ComposableArrows.mk₀ p) 0
  have he (j : Fin 2) : (show ComposableArrows (Fin 2) 1 from edge).obj j = j := by
    fin_cases j <;> rfl
  change (show ComposableArrows (Fin 2) 0 from
    (SSet.yonedaEquiv.symm edge).app (op ⦋0⦌) w).obj 0 = _
  rw [SSet.yonedaEquiv_symm_app]
  exact (he (w 0)).trans hw

/-- The chain `{0, 1}`. -/
private def longChain : pt.{0} (n := 1) (1 : Fin 2).rev ⟶ tip 1 :=
  SimplicialThickening.Path.Icc (Fin.le_last (n := 2) (1 : Fin 2).rev.castSucc)

/-- The chain `{1}`. -/
private def shortChain : pt.{0} (n := 1) (1 : Fin 2).rev ⟶ tip 1 where
  I := {ULift.up 0, ULift.up 2}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le k _ := show (0 : Fin 3) ≤ k.down from Fin.zero_le _
  le_right k _ := show k.down ≤ Fin.last 2 from Fin.le_last _

-- The chain `{0, 1}` goes to its smallest element.
private theorem imageVertex_longChain : imageVertex longChain = 0 := by
  rw [imageVertex_eq]
  have hp : ULift.up (Fin.last 1).castSucc ∈ longChain.I := by
    rw [longChain, SimplicialThickening.Path.Icc_I]
    exact ⟨by decide, Fin.le_last _⟩
  have h : Fin.last 1 ≤ (subdivisionMaximum 1 (pathPrefix longChain)).down :=
    Finset.le_max' _ _ ((mem_prefix longChain (Fin.last 1)).2 hp)
  rw [le_antisymm (Fin.le_last _) h]
  rfl

-- The chain `{1}` goes to `1`.
private theorem imageVertex_shortChain : imageVertex shortChain = 1 := by
  rw [imageVertex_eq]
  let m := subdivisionMaximum 1 (pathPrefix shortChain)
  have hm : m ∈ (pathPrefix shortChain).finset :=
    Finset.max'_mem _ (pathPrefix shortChain).nonempty
  have hm' : m.down = 0 := by
    have h := (mem_prefix shortChain m.down).1 hm
    rcases h with h | h
    · exact Fin.castSucc_injective _ (congrArg ULift.down h)
    · exact absurd (congrArg ULift.down h) (Fin.castSucc_ne_last m.down)
  change m.down.rev = 1
  rw [hm']
  rfl

-- So the comparison at `1` separates the two chains.
example : comparison.app (op ⦋0⦌) (chainVertex longChain) ≠
    comparison.app (op ⦋0⦌) (chainVertex shortChain) := fun h ↦ by
  have h' : imageVertex longChain = imageVertex shortChain :=
    congrArg (fun z ↦ (show ComposableArrows (Fin 2) 0 from
      (leftAdjointValueToInput X 1).app (op ⦋0⦌) (opObjEquiv z)).obj 0) h
  rw [imageVertex_longChain, imageVertex_shortChain] at h'
  exact absurd h' (by decide)

-- The value `N([1] / 1)` of the left adjoint is weakly contractible, hence so is straightening.
example : HigherToposTheory.IsWeaklyContractible (((coherentStraighteningFunctor
    (ordinaryOppositeAugmentation (Fin 2))).obj
      ((overOpFunctor (nerve (Fin 2))).obj X)).presheaf.value (op (1 : Fin 2))) := by
  apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_relativeNerveStraighteningComparison X 1)).2
  apply (isWeaklyContractible_op_iff _).2
  exact (isWeaklyContractible_iff_of_iso (leftAdjointIdentityIso.app (1 : Fin 2))).2
    (isWeaklyContractible_nerve_of_isTerminal (Over.mkIdTerminal (X := (1 : Fin 2))))

/-- The same edge with the minimal marking. -/
private abbrev flatEdge : MarkedSSetOver (nerve (Fin 2)) :=
  (MarkedSSet.flatOver (nerve (Fin 2))).obj X

/-- The edge of the value at `1` over the edge from `0` to `1` of `X`. -/
private def valueEdge : (Δ[1] : SSet.{0}) ⟶ ((markedLeftAdjointFunctor.obj flatEdge).obj 1).obj :=
  SSet.yonedaEquiv.symm (prefixGenerator X (d := ⦋1⦌) edge _ rfl 1)

-- The value of the marked left adjoint at `1` has an unmarked edge, and the comparison from marked
-- straightening is a Cartesian equivalence onto the opposite of this value.
example : valueEdge ∉ ((markedLeftAdjointFunctor.obj flatEdge).obj 1).marked ∧
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      ((markedRelativeNerveStraighteningComparison (Fin 2)).app flatEdge) (op 1)) := by
  refine ⟨?_, absoluteCartesianEquivalences_markedRelativeNerveStraighteningComparison _ 1⟩
  rintro ⟨v, hv⟩
  have h : (SSet.yonedaEquiv (valueEdge ≫ leftAdjointValueToInput X 1) :
      ComposableArrows (Fin 2) 1) = SSet.yonedaEquiv (SSet.const v) :=
    congrArg SSet.yonedaEquiv hv.symm
  have h₀ : (0 : Fin 2) = v.obj 0 := congrArg (fun e : ComposableArrows (Fin 2) 1 ↦ e.obj 0) h
  have h₁ : (1 : Fin 2) = v.obj 0 := congrArg (fun e : ComposableArrows (Fin 2) 1 ↦ e.obj 1) h
  exact absurd (h₀.trans h₁.symm) (by decide)

end

end RelativeNerveStraighteningComparisonExamples
