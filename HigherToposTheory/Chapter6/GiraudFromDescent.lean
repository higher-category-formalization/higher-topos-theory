module

public import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
public import HigherToposTheory.Chapter6.SlicePresentability

/-!
# HTT Proposition 6.1.3.19: Giraud's axioms from colimit descent

[HTT Proposition 6.1.3.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573),
printed p. 555: a presentable ∞-category `X` satisfying condition (4) of HTT
Theorem 6.1.3.9 (`HasColimitDescent`) satisfies Giraud's axioms (i)–(iv) of
HTT Theorem 6.1.0.6.

The printed proof uses that a presentable ∞-category admits pullbacks
(HTT Corollary 5.5.2.4). That corollary is not yet available here, so it is the
explicit hypothesis `PresentableHasPullbacks`, stated exactly for the pullbacks
the proof uses.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)

universe u v

namespace HigherToposTheory

/-- The pullback part of HTT Corollary 5.5.2.4: every presentable quasicategory
(at smallness universe `u`) admits pullbacks, i.e. its target evaluation on
arrows is a Cartesian fibration. -/
@[expose] def PresentableHasPullbacks.{u', v'} : Prop :=
  ∀ (C : SSet.{v'}) [C.Quasicategory], IsPresentableQuasicategory.{u', v'} C →
    IsCartesianFibration (arrowEndpoint C 1)

/-- **HTT Proposition 6.1.3.19.** Given HTT Corollary 5.5.2.4 (pullbacks in
presentable quasicategories), a presentable quasicategory satisfying colimit
descent (condition (4) of HTT Theorem 6.1.3.9) satisfies Giraud's axioms:
(i) it is presentable; (ii) small colimits are universal; (iii) coproducts are
disjoint; (iv) every groupoid object is effective. -/
theorem htt61319 (h5524 : PresentableHasPullbacks.{u, v}) {X : SSet.{v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, v} X) (hDesc : HasColimitDescent.{u, v} X) :
    IsPresentableQuasicategory.{u, v} X ∧ HasSmallUniversalColimits.{v, u} X ∧
      DisjointCoproductPullback.HasDisjointCoproducts X ∧
      ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U := by
  have hp := h5524 X hX
  exact ⟨hX, hDesc.hasSmallUniversalColimits hp hX.2,
    hDesc.hasDisjointCoproducts hp hX.2, hDesc.isEffectiveGroupoid hX.2⟩

end HigherToposTheory
