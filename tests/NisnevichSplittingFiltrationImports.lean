module

import HigherToposTheory

open Set TopologicalSpace Topology HigherToposTheory.NisnevichSplittingFiltration

example : List Lean.Name :=
  [``HitsComponents, ``extend_in_closed, ``ChainLengthBound,
    ``chainLengthBound_univ, ``chainLengthBound_succ, ``eq_empty_of_chainLengthBound,
    ``exists_bounded_filtration, ``core, ``core_open, ``core_subset, ``cores_disjoint,
    ``exists_disjoint_component_pieces, ``HasSectionOn, ``component_section_step,
    ``finite_component_splitting_filtration, ``noetherian_component_splitting_filtration,
    ``remainder_empty_of_hits_t2, ``not_hits_proper_singleton]

-- The full Book root exposes the noetherian-space specialization with the
-- actual continuous right inverses on the original differences of closed sets.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NoetherianSpace X]
    (p : C(Y, X)) {d : ℕ} (hDim : topologicalKrullDim X ≤ ((d : ℕ∞) : WithBot ℕ∞))
    (sections : ∀ Z : Set X, IsClosed Z → Z.Nonempty →
      ∀ C : irreducibleComponents Z, ∃ U : Set Z, IsOpen U ∧ (C.val ∩ U).Nonempty ∧
        ∃ f : C(↥(C.val ∩ U), Y), ∀ x, p (f x) = x.val.val) :
    ∃ Z : ℕ → Set X, Z 0 = univ ∧ (∀ i, IsClosed (Z i)) ∧ Antitone Z ∧
      Z (d + 1) = ∅ ∧ (∀ i, HasSectionOn p (Z i \ Z (i + 1))) ∧
      (∀ i, ChainLengthBound (Z i) i d) ∧
      (∀ i, HitsComponents (Z i) (Z (i + 1))) :=
  noetherian_component_splitting_filtration p hDim sections
