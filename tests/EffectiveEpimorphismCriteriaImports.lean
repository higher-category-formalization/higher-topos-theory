module

import HigherToposTheory

/-! The criteria for effective epimorphisms of HTT Corollary 6.2.3.5 and Lemma 6.2.3.13 are
available through the Book root. The legs of a cone unfold for a caller with a plain import, so
the hypothesis of Lemma 6.2.3.13 can be checked for a concrete map. -/

open CategoryTheory HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

variable {K C : SSet.{u}} (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) (x : K _⦋0⦌)

example : (joinConeLeg p x).edge = SSet.yonedaEquiv (joinConeLegMap x ≫ p) :=
  rfl

example : joinConeLegMap x = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
  rfl

example : List Lean.Name :=
  [``isFinal_iff_forall_nonempty_edge_of_isTruncatedObject, ``exists_overcategoryVertex_eq,
    ``isFinal_iff_nonempty_edge_overcategoryVertex_id,
    ``CechTruncation.isColimitDiagram_outer_iff_isEquivalenceEdge_apexEdge,
    ``CechTruncation.isFinal_apex_iff_isEffectiveEpimorphism, ``isFinal_iff_isEffectiveEpimorphism,
    ``exists_isTruncatedObject_overcategory_of_universal, ``joinConeLegMap, ``joinConeLeg,
    ``joinConeLeg_edge, ``yonedaEquiv_symm_joinConeLeg_edge,
    ``InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le,
    ``isEffectiveEpimorphism_of_forall_joinConeLeg_factors]
