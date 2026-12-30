module

public import HigherToposTheory.Chapter6.NToposGiraudAxioms
public import HigherToposTheory.Chapter6.TruncatedLocalClasses

/-!
# Truncated colimit descent under the hypotheses of HTT Proposition 6.4.4.9

[HTT Proposition 6.4.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=670)
(April 9, 2017, printed pp. 652–653):

> Let `1 ≤ n ≤ ∞` and let `𝒳` be a presentable `n`-category. Suppose that colimits in `𝒳` are
> universal and that the class of `(n − 2)`-truncated morphisms in `𝒳` is local. Then `𝒳`
> satisfies the `n`-categorical Giraud axioms.

The printed proof of axiom (iv) applies HTT Theorem 6.4.4.5 in the form (2) ⇒ (5): for finite
`n`, a transformation of small colimit diagrams that is Cartesian with `(n − 2)`-truncated
components away from the cone point is Cartesian, with `(n − 2)`-truncated component at the cone
point. Theorem 6.4.4.5 assumes that coproducts are disjoint, which is axiom (iii)
(`htt6449_giraud_i_ii_iii`).

This file derives that descent property from the hypotheses of Proposition 6.4.4.9
(`hasSmallTruncatedDescentIff_of_htt6449`). The locality hypothesis is the root predicate
`IsLocalMorphismClass` of HTT Definition 6.1.3.8; `TruncatedLocalClasses.isLocalArrowClass_iff`
converts it to the form used by `TruncatedMorphismDescent.truncatedMorphismDescent_tfae`.

The shift argument of the printed proof of (iv) is not formalized here.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory.NToposGiraud

/-- For finite `n`, the class `truncatedArrows X n` of HTT Notation 6.4.4.2 is the class
`truncatedMorphismClass (n - 2) X` used by HTT Theorem 6.4.4.5. -/
theorem truncatedArrows_coe_eq_truncatedMorphismClass {X : SSet.{u}} [X.Quasicategory] (n : ℕ) :
    truncatedArrows X n = TruncatedMorphismDescent.truncatedMorphismClass ((n : ℤ) - 2) X :=
  Set.ext fun f ↦ mem_truncatedArrows_coe n f

/-- **Input to HTT Proposition 6.4.4.9 (iv).** Let `1 ≤ n < ∞` and let `X` be a presentable
`n`-category in which small colimits are universal and the class of `(n − 2)`-truncated
morphisms is local. Then `X` has small colimit descent for `(n − 2)`-truncated morphisms, in the
printed and the biconditional form of HTT Theorem 6.4.4.5 (5). -/
theorem hasSmallTruncatedDescentIff_of_htt6449 {n : ℕ} (hn : 1 ≤ n) {X : SSet.{u}}
    [X.Quasicategory] (hX : IsPresentableQuasicategory.{w, u} X)
    (hN : IsExtendedNCategory n X) (hU : HasSmallUniversalColimits.{u, w} X)
    (hLoc : IsLocalMorphismClass.{u, w} (truncatedArrows X n)) :
    TruncatedMorphismDescent.HasSmallTruncatedDescent.{u, w} ((n : ℤ) - 2) X ∧
      TruncatedMorphismDescent.HasSmallTruncatedDescentIff.{u, w} ((n : ℤ) - 2) X := by
  obtain ⟨-, -, hDis⟩ := htt6449_giraud_i_ii_iii (n := (n : ℕ∞)) (by exact_mod_cast hn) hX hN hU hLoc
  have hArr : TruncatedMorphismDescent.IsLocalArrowClass.{u, w}
      (TruncatedMorphismDescent.truncatedMorphismClass ((n : ℤ) - 2) X) := by
    rw [← truncatedArrows_coe_eq_truncatedMorphismClass]
    exact (TruncatedLocalClasses.isLocalArrowClass_iff hX.2 _).2 hLoc
  have h := TruncatedMorphismDescent.truncatedMorphismDescent_tfae hX.2 hU hDis
    (k := (n : ℤ) - 2) (by omega)
  exact ⟨(h.out 2 4).1 hArr, (h.out 2 5).1 hArr⟩

end HigherToposTheory.NToposGiraud
