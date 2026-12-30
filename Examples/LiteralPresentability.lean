module

import all Examples.PresentableFibrations
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LiteralPresentability
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# The codomain fibration of a semitopos

Let `X` be a semitopos, for example an ∞-topos. The target map `Fun(Δ¹, X) ⟶ X` is a presentable
fibration. Its fiber over `x` consists of the arrows with target `x`, and so is a model of the
overcategory `X_{/x}`. It is accessible in the sense of HTT Definition 5.4.2.1.

The second example is the fibration over `Δ¹` with fibers `Δ⁰` and `Δ¹` from
`Examples/PresentableFibrations.lean`. Its fibers have different numbers of objects, and they are
accessible in the same sense.
-/

open CategoryTheory SSet HigherToposTheory HigherToposTheory.PresentableFibrations
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LiteralPresentability

/-- The codomain fibration of a semitopos is a presentable fibration. -/
theorem isPresentableFibration_arrowTarget {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsSemitopos.{u, u + 1} X) :
    IsPresentableFibration.{u, u + 1} (arrowEndpoint X 1) :=
  ⟨hX.isCartesianFibration_arrowTarget, isCocartesianFibration_arrowEndpoint_one X,
    fun x ↦ hX.isPresentable.fixedTargetArrowFiber (SSet.const x)⟩

/-- For an object `x` of an ∞-topos, the ∞-category of arrows with target `x` is accessible in the
sense of HTT Definition 5.4.2.1 and admits small colimits. -/
theorem isIndAccessible_arrowsOver {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (x : X _⦋0⦌) :
    IsIndAccessible.{u} (strictFiber (arrowEndpoint X 1) x) ∧
      AdmitsSmallColimits.{u, u + 1} (strictFiber (arrowEndpoint X 1) x) :=
  have : X.Quasicategory := IsInfinityTopos.quasicategory_ambient.{u, u + 1} hX
  ((isPresentableFibration_iff_isIndAccessible _).1
    (isPresentableFibration_arrowTarget (IsInfinityTopos.isSemitopos.{u, u + 1} hX))).2.2 x

/-- A presentable fibration with fibers that are accessible in the sense of HTT Definition 5.4.2.1
and not isomorphic to each other. -/
example : (∀ s, IsIndAccessible.{0} (strictFiber PresentableFibrations.adjFibration s)) ∧
    ¬ Nonempty (strictFiber PresentableFibrations.adjFibration (stdSimplex.obj₀Equiv.symm 0) ≅
      strictFiber PresentableFibrations.adjFibration (stdSimplex.obj₀Equiv.symm 1)) := by
  refine ⟨fun s ↦ (((isPresentableFibration_iff_isIndAccessible _).1
    PresentableFibrations.isPresentableFibration_adjFibration).2.2 s).1, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨h, x, y, hxy⟩ := PresentableFibrations.adjFibration_nonconstant
  exact hxy ((((evaluation _ _).obj (Opposite.op ⦋0⦌)).mapIso e).toEquiv.symm.injective
    (h.elim _ _))

end HigherToposTheory.Examples.LiteralPresentability
