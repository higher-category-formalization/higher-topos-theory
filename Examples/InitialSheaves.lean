module

import HigherToposTheory.Chapter6.InitialSheaves
import Mathlib.CategoryTheory.Sites.Spaces

/-!
# Initial sheaves for two topologies

Instances of HTT Proposition 6.2.2.18 with `HigherToposTheory.Chapter6.InitialSheaves`.

- On the open sets of a topological space the empty sieve covers exactly the empty open set. So a
  sheaf is initial exactly when its value on `∅` is contractible and its values on the nonempty
  open sets are empty. On a one-point space the initial sheaf has both kinds of values. In
  particular it is not the initial presheaf, whose value on `∅` is empty. Here the sheaves on a
  space `T` are the objects of `sheavesOnSite (opensTopology T)`. They are not compared with the
  objects of `sheavesOfSpace T spaces`.
- For the trivial topology no object is covered by the empty sieve, and a sheaf is initial exactly
  when all its values are empty.
-/

open CategoryTheory Opposite SSet TopologicalSpace HigherToposTheory HigherToposTheory.SiteSheaves
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.InitialSheaves

/-- The topology of open covers on the nerve of the poset of open sets. -/
noncomputable abbrev opensTopology (T : Type u) [TopologicalSpace T] :
    InfinityGrothendieckTopology (nerve (Opens T)) :=
  (infinityGrothendieckTopologyNerveEquiv (Opens T)).symm (Opens.grothendieckTopology T)

/-- The empty sieve covers exactly the empty open set. -/
theorem emptyCoverSieve_opens_iff (T : Type u) [TopologicalSpace T] (U : Opens T) :
    (emptyCoverSieve (opensTopology T)).obj
      (HomotopyCategory.mk (ComposableArrows.mk₀ U : (nerve (Opens T)) _⦋0⦌)) ↔ U = ⊥ := by
  rw [emptyCoverSieve_nerve_iff]
  constructor
  · intro h
    refine (Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_))
    obtain ⟨V, f, hf, -⟩ := h x hx
    exact hf
  · rintro rfl x hx
    exact hx.elim

/-- A sheaf on a space is initial exactly when its value on the empty open set is contractible and
its values on the nonempty open sets are empty. -/
theorem isInitial_opens_iff (T : Type u) [TopologicalSpace T]
    (F : (sheavesOnSite (opensTopology T) : SSet.{u + 1}) _⦋0⦌) :
    IsInitial (sheavesOnSite (opensTopology T) : SSet.{u + 1}) F ↔
      IsWeaklyContractible (presheaves.kanValue F.val
        (ComposableArrows.mk₀ (⊥ : Opens T) : (nerve (Opens T)) _⦋0⦌)).obj ∧
      ∀ U : Opens T, U ≠ ⊥ → IsEmpty ((presheaves.kanValue F.val
        (ComposableArrows.mk₀ U : (nerve (Opens T)) _⦋0⦌)).obj _⦋0⦌) := by
  rw [isInitial_sheavesOnSite_iff]
  constructor
  · exact fun h ↦ ⟨h.1 _ ((emptyCoverSieve_opens_iff T ⊥).2 rfl),
      fun U hU ↦ h.2 _ (mt (emptyCoverSieve_opens_iff T U).1 hU)⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩ <;> obtain ⟨U, rfl⟩ := ComposableArrows.mk₀_surjective c
    · obtain rfl := (emptyCoverSieve_opens_iff T U).1 hc
      exact h₁
    · exact h₂ U (mt (emptyCoverSieve_opens_iff T U).2 hc)

/-- The initial sheaf on a nonempty space has a point over the empty open set and no point over
the whole space. -/
theorem emptyCoverSheaf_opens_values (T : Type u) [TopologicalSpace T] [Nonempty T] :
    Nonempty ((presheaves.kanValue (emptyCoverSheaf (opensTopology T)).val
        (ComposableArrows.mk₀ (⊥ : Opens T) : (nerve (Opens T)) _⦋0⦌)).obj _⦋0⦌) ∧
      IsEmpty ((presheaves.kanValue (emptyCoverSheaf (opensTopology T)).val
        (ComposableArrows.mk₀ (⊤ : Opens T) : (nerve (Opens T)) _⦋0⦌)).obj _⦋0⦌) := by
  refine ⟨nonempty_kanValue_ofSieve_iff.2 ((emptyCoverSieve_opens_iff T ⊥).2 rfl), ?_⟩
  exact not_nonempty_iff.1 fun h ↦ top_ne_bot
    ((emptyCoverSieve_opens_iff T ⊤).1 (nonempty_kanValue_ofSieve_iff.1 h))

/-- The initial sheaf on a one-point space is not an initial presheaf. -/
theorem not_isInitial_presheaves_emptyCoverSheaf :
    ¬ IsInitial (presheaves (nerve (Opens PUnit.{u + 1})))
      (emptyCoverSheaf (opensTopology PUnit.{u + 1})).val := by
  intro h
  have hE (c : (nerve (Opens PUnit.{u + 1})) _⦋0⦌) : IsEmpty ((presheaves.kanValue
      (presheaves.ofSieve (⊥ : InfinitySieve (nerve (Opens PUnit.{u + 1})))) c).obj _⦋0⦌) :=
    not_nonempty_iff.1 fun h ↦ InfinitySieve.bot_obj _ (nonempty_kanValue_ofSieve_iff.1 h)
  obtain ⟨g, h₁, h₀⟩ := h.exists_hom
    (presheaves.ofSieve (⊥ : InfinitySieve (nerve (Opens PUnit.{u + 1}))))
  exact not_isEmpty_iff.2 (presheaves.nonempty_kanValue_of_edge (Edge.mk g h₁ h₀) _
    (emptyCoverSheaf_opens_values PUnit.{u + 1}).1) (hE _)

/-- For the trivial topology no object is covered by the empty sieve. -/
theorem emptyCoverSieve_trivial (C : SSet.{u}) [C.Quasicategory] (c : C _⦋0⦌) :
    ¬ (emptyCoverSieve (trivialInfinityGrothendieckTopology C)).obj (HomotopyCategory.mk c) := by
  intro h
  have hbot : (⊥ : ObjectSieve c) = ⊤ := h
  let v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.const c)).symm ⟨SSet.const c, SSet.comp_const _ _⟩
  have hv : (⊤ : ObjectSieve c).obj (HomotopyCategory.mk v) := trivial
  rw [← hbot] at hv
  exact hv

/-- For the trivial topology a sheaf is initial exactly when all its values are empty. -/
theorem isInitial_trivial_iff (C : SSet.{u}) [C.Quasicategory]
    (F : (sheavesOnSite (trivialInfinityGrothendieckTopology C) : SSet.{u + 1}) _⦋0⦌) :
    IsInitial (sheavesOnSite (trivialInfinityGrothendieckTopology C) : SSet.{u + 1}) F ↔
      ∀ c : C _⦋0⦌, IsEmpty ((presheaves.kanValue F.val c).obj _⦋0⦌) := by
  rw [isInitial_sheavesOnSite_iff]
  exact ⟨fun h c ↦ h.2 c (emptyCoverSieve_trivial C c),
    fun h ↦ ⟨fun c hc ↦ (emptyCoverSieve_trivial C c hc).elim, fun c _ ↦ h c⟩⟩

end HigherToposTheory.Examples.InitialSheaves
