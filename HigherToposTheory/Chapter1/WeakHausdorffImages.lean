module

public import HigherToposTheory.Chapter1.CompactlyGeneratedWeakHausdorff

import Mathlib.Topology.Separation.Regular

/-!
# Compact Hausdorff images in weakly Hausdorff spaces

The image of a compact Hausdorff space in a weakly Hausdorff space is closed
and Hausdorff in its subspace topology. In the cartesian product construction
for the enriching category of HTT Definition 1.1.1.6, this applies to the two
projections of a compact Hausdorff test map.
-/

public section

open scoped Topology

universe u

namespace HigherToposTheory

variable {X : Type u} [TopologicalSpace X]

/-- Singletons are closed in a weakly Hausdorff space. -/
theorem IsWeakHausdorff.isClosed_singleton (h : IsWeakHausdorff X) (x : X) :
    IsClosed ({x} : Set X) := by
  let K := CompHaus.of PUnit.{u + 1}
  let f : C(K, X) := ContinuousMap.const K x
  have hRange : Set.range f = {x} := by
    change Set.range (fun _ : PUnit.{u + 1} ↦ x) = {x}
    exact Set.range_const
  simpa only [hRange] using h K f

/-- A continuous map from a compact Hausdorff space to a weakly Hausdorff
space is closed. -/
theorem IsWeakHausdorff.isClosedMap (h : IsWeakHausdorff X) (K : CompHaus.{u})
    (f : C(K, X)) : IsClosedMap f := by
  intro A hA
  have : CompactSpace (↥A) := isCompact_iff_compactSpace.1 hA.isCompact
  let L := CompHaus.of (↥A)
  let g : C(L, X) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hRange : Set.range g = f '' A := by
    change Set.range ((f : K → X) ∘ (Subtype.val : ↥A → K)) = f '' A
    rw [Set.range_comp, Subtype.range_val]
  rw [← hRange]
  exact h L g

/-- The image of a compact Hausdorff test map is Hausdorff in the subspace topology. -/
theorem IsWeakHausdorff.t2Space_range (h : IsWeakHausdorff X) (K : CompHaus.{u})
    (f : C(K, X)) : T2Space (↥(Set.range f)) where
  t2 x y hxy := by
    have hx := (h.isClosed_singleton x.val).preimage f.continuous
    have hy := (h.isClosed_singleton y.val).preimage f.continuous
    have hFibers : Disjoint (f ⁻¹' {x.val}) (f ⁻¹' {y.val}) := by
      refine Set.disjoint_left.2 (fun a hax hay ↦ hxy (Subtype.ext ?_))
      exact (Set.mem_singleton_iff.1 hax).symm.trans (Set.mem_singleton_iff.1 hay)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation hx hy hFibers
    -- The points whose entire fibers lie in an open set form an open set.
    have hOpen (s : Set K) (hs : IsOpen s) :
        IsOpen (Set.kernImage (f : K → X) s) :=
      (isClosedMap_iff_kernImage (f := (f : K → X))).1 (h.isClosedMap K f) (u := s) hs
    refine ⟨Subtype.val ⁻¹' Set.kernImage f U, Subtype.val ⁻¹' Set.kernImage f V,
      (hOpen U hU).preimage continuous_subtype_val,
      (hOpen V hV).preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · exact (Set.subset_kernImage_iff.2 hxU) (Set.mem_singleton x.val)
    · exact (Set.subset_kernImage_iff.2 hyV) (Set.mem_singleton y.val)
    · refine Set.disjoint_left.2 (fun z hzU hzV ↦ ?_)
      obtain ⟨a, ha⟩ := z.property
      change z.val ∈ Set.kernImage f U at hzU
      change z.val ∈ Set.kernImage f V at hzV
      exact Set.disjoint_left.1 hUV (hzU ha) (hzV ha)

example : T2Space (↥(Set.range (ContinuousMap.id (Fin 2)))) ∧
    ContinuousMap.id (Fin 2) 0 ≠ ContinuousMap.id (Fin 2) 1 :=
  ⟨(isWeakHausdorff_of_t2 _).t2Space_range (CompHaus.of (Fin 2)) _, by decide⟩

end HigherToposTheory
