module

public import HigherToposTheory.Chapter2.CartesianLiftSliceComparison
import all HigherToposTheory.Chapter2.CartesianLiftSliceComparison
public import HigherToposTheory.Chapter2.CartesianOvercategories
public import HigherToposTheory.Chapter2.StrongFinality

/-!
# Finality of Cartesian lifts

HTT Remark 2.4.1.9 (April 9, 2017, printed p. 119,
[PDF p. 137](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=137)).
The strict fiber fixes the target of the lift and its image edge. The
overcategory projection at the lift is a base change of the comparison
in Definition 2.4.1.1.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianLiftSliceComparison

variable {X S : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ S)

/-- The fiber of the map on target slices over the image edge is a quasicategory. -/
theorem cartesianLiftStrictFiber_quasicategory [InnerFibration p] :
    (cartesianLiftStrictFiber e p).Quasicategory := by
  have : InnerFibration (cartesianLiftTargetSliceChange e p) :=
    innerFibration_simplicialOvercategoryPostcomp (targetFace ≫ e) p
  exact quasicategory_of_innerFibration
    (pullback.snd (cartesianLiftTargetSliceChange e p) (cartesianLiftSlicePoint (e ≫ p)))

/-- The vertex represented by a Cartesian lift is strongly final in the strict fiber. -/
theorem cartesianLiftStrictPoint_isFinal (he : IsCartesianEdge p e) :
    LeanFormalizations.Quasicategories.IsFinal (cartesianLiftStrictFiber e p)
      ((cartesianLiftStrictPoint e p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    ← SSet.const_comp, show (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp]
  exact trivialKanFibrations.of_isPullback (cartesianLiftStrictFiber_isPullback e p) he

end HigherToposTheory.CartesianLiftSliceComparison
