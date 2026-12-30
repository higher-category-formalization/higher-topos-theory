module

import HigherToposTheory.Chapter5.PresentablePosets
import Mathlib.Data.ENat.Lattice

/-!
# Presentable and non-presentable partially ordered sets

The subsets of `ℕ`, and the natural numbers with a largest element, have presentable nerves.
The nerves of `ℕ` and of the partially ordered set of finite subsets of `ℕ` are accessible and
have colimits of all diagrams with finitely many vertices. They are not presentable, because
they lack colimits of some infinite diagrams.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheoryExamples.PresentablePosets

/-! ### Presentable examples -/

/-- The partially ordered set of subsets of `ℕ` is presentable. -/
theorem isPresentableQuasicategory_nerve_set_nat :
    IsPresentableQuasicategory.{0, 0} (nerve (Set ℕ)) :=
  isPresentableQuasicategory_nerve_completeLattice _

/-- A cone on a diagram of subsets of `ℕ` is a limit diagram exactly when its cone point is the
intersection of the subsets in the diagram. -/
theorem isLimitDiagram_nerve_set_nat_iff {K : SSet.{0}}
    (c : simplicialLeftCone K ⟶ nerve (Set ℕ)) :
    IsLimitDiagram c ↔
      leftConeApex c = ⋂ k, posetNerveEval (simplicialLeftConeDiagram.app K ≫ c) k :=
  (isLimitDiagram_nerve_iff c).trans ⟨fun h ↦ h.unique isGLB_iInf, fun h ↦ h ▸ isGLB_iInf⟩

/-- Adding a largest element to `ℕ` gives a presentable partially ordered set. -/
theorem isPresentableQuasicategory_nerve_withTop_nat :
    IsPresentableQuasicategory.{0, 0} (nerve (WithTop ℕ)) :=
  isPresentableQuasicategory_nerve_completeLattice ℕ∞

/-! ### Accessible examples with finite colimits that are not presentable -/

/-- In the nerve of a join-semilattice with a least element, every diagram with finitely many
vertices has a colimit. -/
theorem exists_isColimitDiagram_nerve_of_finite {A : Type} [SemilatticeSup A] [OrderBot A]
    {K : SSet.{0}} [Finite (K _⦋0⦌)] (p : K ⟶ nerve A) :
    ∃ c : simplicialRightCone K ⟶ nerve A,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c := by
  refine (exists_isColimitDiagram_nerve_iff_isLUB p).2 ?_
  have hs := Set.finite_range (posetNerveEval p)
  exact ⟨hs.toFinset.sup id, by simpa using hs.toFinset.isLUB_sup_id⟩

/-- `ℕ` is not presentable: the set of all natural numbers has no upper bound. -/
theorem not_isPresentableQuasicategory_nerve_nat :
    ¬ IsPresentableQuasicategory.{0, 0} (nerve ℕ) := by
  rw [isPresentableQuasicategory_nerve_iff_isLUB]
  intro h
  obtain ⟨n, hn⟩ := h Set.univ
  exact n.lt_succ_self.not_ge (hn.1 (Set.mem_univ _))

/-- The finite subsets of `ℕ` do not form a presentable partially ordered set: the singletons
have no common finite upper bound. -/
theorem not_isPresentableQuasicategory_nerve_finset_nat :
    ¬ IsPresentableQuasicategory.{0, 0} (nerve (Finset ℕ)) := by
  rw [isPresentableQuasicategory_nerve_iff_isLUB]
  intro h
  obtain ⟨t, ht⟩ := h (Set.range fun n ↦ {n})
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
  exact hn (Finset.singleton_subset_iff.1 (ht.1 ⟨n, rfl⟩))

/-- For the finite subsets of `ℕ` only infinite colimits are missing: the nerve is accessible and
every diagram with finitely many vertices has a colimit, but the nerve is not presentable. -/
theorem nerve_finset_nat_accessible_finiteColimits_not_presentable :
    IsAccessibleQuasicategory.{0, 0} (nerve (Finset ℕ)) ∧
      (∀ (K : SSet.{0}) [Finite (K _⦋0⦌)] (p : K ⟶ nerve (Finset ℕ)),
        ∃ c : simplicialRightCone K ⟶ nerve (Finset ℕ),
          simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c) ∧
      ¬ IsPresentableQuasicategory.{0, 0} (nerve (Finset ℕ)) :=
  ⟨isAccessibleQuasicategory_nerve_poset _, fun _ _ ↦ exists_isColimitDiagram_nerve_of_finite,
    not_isPresentableQuasicategory_nerve_finset_nat⟩

end HigherToposTheoryExamples.PresentablePosets
