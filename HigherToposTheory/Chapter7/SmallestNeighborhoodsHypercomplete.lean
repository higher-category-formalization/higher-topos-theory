module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.SheafBasisEquivalences

/-!
# Hypercompleteness for spaces with smallest neighbourhoods

Let `U` be a topological space with a point `y` whose only neighbourhood is `U`. Then `U` is normal,
paracompact and of covering dimension `0`, because every open covering of `U` has `U` as a member.
So an `∞`-connective morphism of sheaves of spaces is an equivalence on the sections over `U`.

We deduce that `Shv(X)` is hypercomplete if `X` has a basis which is closed under binary
intersections and consists of open subsets of this kind (`hypercompletion_eq_top_of_smallest_nhds`).
An example is a finite product of copies of the space with an open point and two closed points. If
there is at least one factor, then this space is neither Hausdorff nor normal.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

section SmallestNeighborhood

variable {U : Type u} [TopologicalSpace U] {y : U} (hy : ∀ V : Set U, IsOpen V → y ∈ V → V = .univ)

include hy

private theorem normalSpace_of_smallest : NormalSpace U where
  normal s t hs ht hst := by
    have key (s : Set U) (hs : IsClosed s) : s = ∅ ∨ y ∈ s := by
      by_contra! h
      have := hy sᶜ hs.isOpen_compl h.2
      exact h.1.ne_empty (Set.compl_univ_iff.1 this)
    rcases key s hs with rfl | hs
    · exact SeparatedNhds.empty_left t
    rcases key t ht with rfl | ht
    · exact SeparatedNhds.empty_right s
    · exact (Set.disjoint_left.1 hst hs ht).elim

private theorem exists_refinement_of_smallest {α : Type*} (W : α → Set U) (hW : ∀ a, IsOpen (W a))
    (h : ⋃ a, W a = .univ) : ∃ a, W a = .univ := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (h ▸ Set.mem_univ y)
  exact ⟨a, hy _ (hW a) ha⟩

private theorem paracompactSpace_of_smallest : ParacompactSpace U where
  locallyFinite_refinement α W hW h := by
    obtain ⟨a, ha⟩ := exists_refinement_of_smallest hy W hW h
    exact ⟨PUnit, fun _ ↦ .univ, fun _ ↦ isOpen_univ, Set.iUnion_const _,
      locallyFinite_of_finite _, fun _ ↦ ⟨a, ha.ge⟩⟩

private theorem hasCoveringDimLE_of_smallest : HasCoveringDimLE U 0 := by
  rw [hasCoveringDimLE_iff_exists_refinement]
  intro α W hW h
  obtain ⟨a, ha⟩ := exists_refinement_of_smallest hy W hW h
  refine ⟨PUnit, fun _ ↦ .univ, fun _ ↦ a, fun _ ↦ isOpen_univ, Set.iUnion_const _,
    fun _ ↦ ha.ge, ?_⟩
  rw [hasCoverOrderLE_iff_forall_notMem]
  exact fun _ f hf _ ↦ Fin.zero_ne_one (hf (Subsingleton.elim (f 0) (f 1)))

end SmallestNeighborhood

variable {X : Type u} [TopologicalSpace X]

/-- **Whitehead's theorem for spaces with smallest neighbourhoods.** Let `B` be a basis of `X` which
is closed under binary intersections. Suppose that every `U` in `B` contains a point `y` such that
`U` is the smallest neighbourhood of `y`. Then `∞`-connective morphisms of sheaves of spaces on `X`
are equivalences. -/
theorem IsNConnective.isIso_homMk_of_smallest_nhds {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) (h : ∀ U ∈ B, ∃ y ∈ U, ∀ V : Opens X, y ∈ V → U ≤ V)
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌} {f : Edge F G}
    (hf : IsNConnective ⊤ f) : IsIso (homMk f) := by
  let φ := (Homeomorph.ulift.{u + 1, u} (X := X)).opensCongr
  refine isIso_homMk_of_forall_mem_basis (B := {V | φ V ∈ B}) (Opens.isBasis_iff_nbhd.2 ?_)
    (fun U hU V hV ↦ hinf _ hU _ hV) fun V hV ↦ ?_
  · intro U x hx
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 hB (U := φ U) (x := x.down) hx
    obtain ⟨V, rfl⟩ := φ.surjective V
    exact ⟨V, hV, hxV, φ.le_iff_le.1 hVU⟩
  · obtain ⟨y, hy, hV'⟩ := h _ hV
    have hy' (W : Set (φ V)) (hW : IsOpen W) (hyW : (⟨y, hy⟩ : φ V) ∈ W) : W = .univ := by
      obtain ⟨W', hW', rfl⟩ := hW
      exact Set.eq_univ_of_forall fun x ↦ hV' ⟨W', hW'⟩ hyW x.2
    have := normalSpace_of_smallest hy'
    have := paracompactSpace_of_smallest hy'
    exact hf.isIso_homMk_sheafValueMap V (hasCoveringDimLE_of_smallest hy')

/-- **Hypercompleteness for spaces with smallest neighbourhoods.** Let `B` be a basis of `X` which
is closed under binary intersections. Suppose that every `U` in `B` contains a point `y` such that
`U` is the smallest neighbourhood of `y`. Then `Shv(X)` is hypercomplete. -/
theorem hypercompletion_eq_top_of_smallest_nhds {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) (h : ∀ U ∈ B, ∃ y ∈ U, ∀ V : Opens X, y ∈ V → U ≤ V) :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  hypercompletion_eq_top_iff.2 fun _ hf ↦ IsNConnective.isIso_homMk_of_smallest_nhds hB hinf h hf

end HigherToposTheory
