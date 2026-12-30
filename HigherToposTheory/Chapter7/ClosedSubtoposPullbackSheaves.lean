module

public import HigherToposTheory.Chapter7.ClosedSubtoposSheaves

import HigherToposTheory.Chapter7.ClosedSubtoposPullback
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups

/-!
# Closed subtopoi of sheaves on a space and inverse images

Let `p : X ⟶ Y` be a continuous map, `U` an open subset of `Y`, and `s_U` the subterminal sheaf of
`U`. The inverse image `p^* s_U` is the subterminal sheaf of `p⁻¹(U)`. So for the geometric morphism
`p_* : Shv(X) ⟶ Shv(Y)` the closed subtopos `Shv(X)/p^* s_U` of
[HTT Proposition 7.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=780) is
`Shv(X)/p⁻¹(U)`, which is `Shv(p⁻¹(Y ∖ U))` by
[HTT Corollary 7.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=779).

* `nonempty_iso_sheafPullback_openSubterminal`, `closedSubtopos_sheafPullback_openSubterminal`:
  the first statement.
* `exists_sheaves_equivalence_closedSubtopos_sheafPullback`: the equivalence of
  `Shv(p⁻¹(Y ∖ U))` with `Shv(X)/p^* s_U`.
* `range_sheafDirectImage_le_closedSubtopos_iff`: the functor `p_*` factors through `Shv(Y)/U` if
  and only if `p⁻¹(U)` is empty.

As for the other results about sheaves with values in `spaces.{u}`, the spaces are `u`-small types
in `Type (u + 1)`.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.ClosedSubtoposPullback

open ClosedComplementSubtopos

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]

private theorem isTrivialOn_iff (U : Opens Y)
    (F : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    isTrivialOn _ (openSubterminal U) (HomotopyCategory.mk F) ↔
      ∀ V ≤ U, IsFinal spaces.{u} (sheafValue F V) := by
  rw [← isTrivialOn_openSubterminal_iff, ← mem_closedComplement_iff,
    ← closedSubtopos_eq_closedComplement]
  exact (mem_fullSubcategory_obj_zero _ _).symm

/-- Let `p : X ⟶ Y` be a continuous map and `U` an open subset of `Y`. The direct image functor
`p_* : Shv(X) ⟶ Shv(Y)` maps into the closed subtopos `Shv(Y)/U` if and only if `p⁻¹(U)` is
empty. -/
theorem range_sheafDirectImage_le_closedSubtopos_iff (p : C(X, Y)) (U : Opens Y) :
    Subcomplex.range (sheafDirectImage p spaces.{u}) ≤
      closedSubtopos (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) (openSubterminal U) ↔
        U.comap p = ⊥ := by
  constructor
  · intro h
    have h' := (isTrivialOn_iff U _).1 ((mem_fullSubcategory_obj_zero _ _).1
      (h _ ⟨openSubterminal ⊥, rfl⟩)) U le_rfl
    rw [sheafValue_sheafDirectImage] at h'
    exact le_bot_iff.1 (nonempty_sheafSections_openSubterminal_iff.1
      (nonempty_vertex_of_isFinal_spaces h'))
  · intro h
    refine range_le_fullSubcategory_of_vertices _ _ fun G ↦ (isTrivialOn_iff U _).2 fun V hV ↦ ?_
    have hV' : preimageOpens p V = ⊥ := le_bot_iff.1 ((Opens.comap_mono p hV).trans h.le)
    rw [sheafValue_sheafDirectImage, hV']
    exact (isSheaf_sheafDiagram G).isFinal_bot

variable [Small.{u} X] [Small.{u} Y]

/-- The inverse image `p^* s_U` of the subterminal sheaf of an open subset `U` is equivalent to the
subterminal sheaf of `p⁻¹(U)`. -/
theorem nonempty_iso_sheafPullback_openSubterminal (p : C(X, Y)) (U : Opens Y) :
    Nonempty (HomotopyCategory.mk ((sheafPullback p).app (op ⦋0⦌) (openSubterminal.{u} U)) ≅
      HomotopyCategory.mk (openSubterminal.{u} (U.comap p))) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Y).quasicategory
  obtain ⟨adj⟩ := (sheafPullback_isLeftAdjoint p).nonempty_adjunction
  have hT : IsTruncatedObject (-1) ((sheafPullback p).app (op ⦋0⦌) (openSubterminal.{u} U)) :=
    (isLeftExact_sheafPullback p).isTruncatedObject_map
      (fun K _ d ↦ exists_isInfinityLimit_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace Y) K d)
      (-1) (isTruncatedObject_openSubterminal U)
  refine nonempty_iso_of_isTruncatedObject_neg_one hT (isTruncatedObject_openSubterminal _) ?_ ?_
  · -- `s_U` maps to `p_* s_{p⁻¹U}`.
    have e : Nonempty (SSet.Edge (openSubterminal U)
        ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) (openSubterminal (U.comap p)))) := by
      refine nonempty_edge_openSubterminal fun V hV ↦ ?_
      rw [sheafValue_sheafDirectImage]
      exact isFinal_sheafValue_openSubterminal (Opens.comap_mono p hV)
    obtain ⟨g⟩ := (nonempty_homotopyHom_iff_nonempty_edge _ _).2 e
    exact (nonempty_homotopyHom_iff_nonempty_edge _ _).1
      ⟨(adj.homEquiv (HomotopyCategory.mk _) (HomotopyCategory.mk _)).symm g⟩
  · -- The unit `s_U ⟶ p_* p^* s_U` gives a section of `p^* s_U` over `p⁻¹(U)`.
    refine nonempty_edge_openSubterminal fun W hW ↦ isFinal_of_isTruncatedObject_neg_one
      (isTruncatedObject_sheafValue hT W) (nonempty_sheafSections_mono _ hW ?_)
    obtain ⟨g⟩ : Nonempty (SSet.Edge (openSubterminal U) ((sheafDirectImage p spaces.{u}).app
        (op ⦋0⦌) ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)))) :=
      (nonempty_homotopyHom_iff_nonempty_edge _ _).1 ⟨adj.unit.app (HomotopyCategory.mk _)⟩
    have h := nonempty_sheafSections_of_edge g U
      (nonempty_sheafSections_openSubterminal_iff.2 le_rfl)
    rw [nonempty_sheafSections_iff, sheafValue_sheafDirectImage] at h
    exact (nonempty_sheafSections_iff _ _).2 h

/-- The closed subtopos of `Shv(X)` at `p^* s_U` is the one at the open subset `p⁻¹(U)`. -/
theorem closedSubtopos_sheafPullback_openSubterminal (p : C(X, Y)) (U : Opens Y) :
    closedSubtopos (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
        ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)) =
      closedSubtopos (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
        (openSubterminal (U.comap p)) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  exact closedSubtopos_eq_of_iso (nonempty_iso_sheafPullback_openSubterminal p U).some

/-- **The closed subtopos `Shv(X)/p^* s_U` as sheaves on a closed subspace.** For a continuous map
`p : X ⟶ Y` and an open subset `U` of `Y`, the direct image along the inclusion of
`X ∖ p⁻¹(U) = p⁻¹(Y ∖ U)` induces an equivalence from `Shv(p⁻¹(Y ∖ U))` to the closed subtopos of
`Shv(X)` at `p^* s_U`. -/
theorem exists_sheaves_equivalence_closedSubtopos_sheafPullback (p : C(X, Y)) (U : Opens Y) :
    let i : C(↥(U.comap p : Set X)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
    ∃ e : (sheavesOfSpace ↥(U.comap p : Set X)ᶜ spaces.{u} : SSet.{u + 1}) ⟶
        (closedSubtopos (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
          ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)) : SSet.{u + 1}),
      categoricalEquivalences e ∧
        e ≫ (closedSubtopos _ ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U))).ι =
          sheafDirectImage i spaces.{u} := by
  rw [closedSubtopos_sheafPullback_openSubterminal]
  exact (ClosedSubtoposLocalization.isClosedImmersion_sheafDirectImage_compl (U.comap p)).2

end HigherToposTheory.ClosedSubtoposPullback
