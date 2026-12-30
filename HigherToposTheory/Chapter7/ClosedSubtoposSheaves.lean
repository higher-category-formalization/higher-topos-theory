module

public import HigherToposTheory.Chapter7.ClosedComplementSubtopos
public import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
public import HigherToposTheory.Chapter7.ClosedSubtoposLocalization
public import HigherToposTheory.Chapter7.InverseImageSheaves

/-!
# The closed immersion of the sheaves on a closed subspace

[HTT Corollary 7.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=779): let `U` be an
open subset of a topological space `X`, and let `Y = X ∖ U`. The inclusion of `Y` induces a closed
immersion of ∞-topoi `Shv(Y) ⟶ Shv(X)` and an equivalence `Shv(Y) ⟶ Shv(X)/U`.

`HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement` proves the equivalence. The direct image
functor has a left exact left adjoint, the inverse image, so it is a closed immersion in the sense
of [HTT Definition 7.3.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=778).

* `isClosedImmersion_sheafDirectImage`: the first statement, for a map `f : Z ⟶ X` which identifies
  `Z` with `X ∖ U`.
* `isClosedImmersion_sheafDirectImage_compl`: the corollary, with both statements.

As for the other results about sheaves with values in `spaces.{u}`, the spaces are `u`-small types
in `Type (u + 1)`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology

universe u

namespace HigherToposTheory.ClosedSubtoposLocalization

open ClosedComplementSubtopos

variable {X Z : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Z] [Small.{u} X] [Small.{u} Z]

/-- **HTT Corollary 7.3.2.10, first half.** Let `U` be an open subset of a topological space `X`,
and let `f : Z ⟶ X` have the induced topology and the image `X ∖ U`. The direct image
`f_⋆ : Shv(Z) ⟶ Shv(X)` is a closed immersion of ∞-topoi, with closed subtopos `Shv(X)/U`. -/
theorem isClosedImmersion_sheafDirectImage (f : C(Z, X)) (U : Opens X) (hf : IsInducing f)
    (hU : Set.range f = (U : Set X)ᶜ) :
    IsClosedImmersion (sheafDirectImage f spaces.{u}) := by
  refine ⟨⟨sheafPullback f, sheafPullback_isLeftAdjoint f, isLeftExact_sheafPullback f⟩,
    openSubterminal U, isTruncatedObject_openSubterminal U, ?_⟩
  rw [closedSubtopos_eq_closedComplement]
  exact ⟨Subcomplex.lift _ (range_sheafDirectImage_le_closedComplement f U hf hU),
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_lift_sheafDirectImage f U hf hU), Subcomplex.lift_ι _ _⟩

/-- **HTT Corollary 7.3.2.10.** For an open subset `U` of a topological space `X`, with complement
`Y = X ∖ U`, the direct image along the inclusion of `Y` is a closed immersion
`Shv(Y) ⟶ Shv(X)`, and it induces an equivalence `Shv(Y) ⟶ Shv(X)/U`. -/
theorem isClosedImmersion_sheafDirectImage_compl (U : Opens X) :
    let i : C(↥(U : Set X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
    IsClosedImmersion (sheafDirectImage i spaces.{u}) ∧
      ∃ e : (sheavesOfSpace ↥(U : Set X)ᶜ spaces.{u} : SSet.{u + 1}) ⟶
          (closedSubtopos (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal U) :
            SSet.{u + 1}),
        categoricalEquivalences e ∧ e ≫ (closedSubtopos _ (openSubterminal U)).ι =
          sheafDirectImage i spaces.{u} := by
  refine ⟨isClosedImmersion_sheafDirectImage _ U IsInducing.subtypeVal Subtype.range_coe, ?_⟩
  rw [closedSubtopos_eq_closedComplement]
  exact ⟨_, categoricalEquivalences_sheafDirectImage_compl U, Subcomplex.lift_ι _ _⟩

end HigherToposTheory.ClosedSubtoposLocalization
