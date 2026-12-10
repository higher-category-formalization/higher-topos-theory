module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Category.CompactlyGenerated

/-!
# The enriching category of HTT Definition 1.1.1.6

The underlying category CG consists of compactly generated weakly Hausdorff
spaces and continuous maps. The test spaces and underlying spaces lie in the
same universe.
-/

@[expose] public section

open CategoryTheory
open scoped Topology

universe u

namespace HigherToposTheory

/-- A space is weakly Hausdorff if every image of a compact Hausdorff space is closed. -/
def IsWeakHausdorff (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (K : CompHaus.{u}) (f : C(K, X)), IsClosed (Set.range f)

/-- The category CG, as the full subcategory of the compactly generated spaces
whose objects are weakly Hausdorff. -/
abbrev CompactlyGeneratedWeakHausdorff :=
  ObjectProperty.FullSubcategory (fun X : CompactlyGenerated.{u, u} ↦ IsWeakHausdorff X)

/-- Every Hausdorff space is weakly Hausdorff. -/
theorem isWeakHausdorff_of_t2 (X : Type u) [TopologicalSpace X] [T2Space X] :
    IsWeakHausdorff X :=
  fun _ f ↦ (isCompact_range f.continuous).isClosed

example : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Fin 2), isWeakHausdorff_of_t2 (Fin 2)⟩

-- A point can have a nonclosed image in the indiscrete two-point space.
local instance : TopologicalSpace Bool := ⊤ in
example : ¬IsWeakHausdorff Bool := by
  intro h
  let K := CompHaus.of (Fin 1)
  let f : C(K, Bool) := ContinuousMap.const K false
  have hc := TopologicalSpace.isOpen_top_iff (Set.range f)ᶜ |>.mp (h K f).isOpen_compl
  have hTrue : true ∈ (Set.range f)ᶜ := by simp [f]
  have hFalse : false ∉ (Set.range f)ᶜ := by
    exact fun hn ↦ hn ⟨0, rfl⟩
  rcases hc with he | he
  · rw [he] at hTrue
    exact hTrue
  · apply hFalse
    rw [he]
    exact Set.mem_univ _

end HigherToposTheory
