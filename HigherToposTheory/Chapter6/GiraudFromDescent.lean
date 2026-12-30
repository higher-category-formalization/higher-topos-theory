module

public import HigherToposTheory.Chapter6.GiraudDisjointnessFromDescent
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.TruncatedMorphismReflection

import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed

/-!
# HTT Proposition 6.1.3.19: Giraud's axioms from colimit descent

[HTT Proposition 6.1.3.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573),
printed p. 555: a presentable ∞-category `X` satisfying condition (4) of HTT
Theorem 6.1.3.9 (`HasColimitDescent`) satisfies Giraud's axioms (i)–(iv) of
HTT Theorem 6.1.0.6.

The printed proof uses that a presentable ∞-category admits pullbacks
(HTT Corollary 5.5.2.4). For arbitrary universes `u, v`, `htt61319` takes this as
the named input `PresentableHasPullbacks` (from
`Chapter6.TruncatedMorphismReflection`), stated exactly for the pullbacks the
proof uses. At the universe pair `{u, u + 1}` the Book proves 5.5.2.4
(`ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable`),
so `htt61319_of_isPresentable` holds with no extra input.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)

universe u v

namespace HigherToposTheory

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

/-- **HTT Proposition 6.1.3.19**
([HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=573), printed p. 555), at the
universe pair `{u, u + 1}`, with no extra input: a presentable quasicategory satisfying
colimit descent (condition (4) of HTT Theorem 6.1.3.9) satisfies Giraud's axioms
(i)–(iv). The pullbacks of HTT Corollary 5.5.2.4 come from
`ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable`. -/
theorem htt61319_of_isPresentable {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X) (hDesc : HasColimitDescent.{u, u + 1} X) :
    IsPresentableQuasicategory.{u, u + 1} X ∧ HasSmallUniversalColimits.{u + 1, u} X ∧
      DisjointCoproductPullback.HasDisjointCoproducts X ∧
      ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U :=
  htt61319 (fun _ _ h ↦
    ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable h) hX hDesc

end HigherToposTheory
