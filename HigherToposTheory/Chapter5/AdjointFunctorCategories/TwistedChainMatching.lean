module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Erase

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HigherToposTheory.AdjointFunctorCategories

/-- The support of a chain of nested intervals is the union of its endpoint sets. -/
def intervalChainSupport {ι : Type*} [DecidableEq ι] (s : Finset (ι × ι)) : Finset ι :=
  s.image Prod.fst ∪ s.image Prod.snd

/-- The interval inserted by the horn attachment may be erased again without
changing support. Its right endpoint occurs on the first interval after it,
and its left endpoint occurs on the right side of the chain. -/
theorem intervalChainSupport_erasePivot {ι : Type*} [DecidableEq ι]
    {s : Finset (ι × ι)} {m k j : ι} (hmk : m ≠ k) (hstep : (k, j) ∈ s)
    (hm : m ∈ s.image Prod.snd) :
    intervalChainSupport (s.erase (m, j)) = intervalChainSupport s := by
  classical
  have hne : (k, j) ≠ (m, j) := fun h ↦ hmk (congrArg Prod.fst h).symm
  have hstep' : (k, j) ∈ s.erase (m, j) := Finset.mem_erase.mpr ⟨hne, hstep⟩
  have hm' : m ∈ (s.erase (m, j)).image Prod.snd := by
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp hm
    by_cases hp : x = (m, j)
    · subst x
      exact Finset.mem_image.mpr ⟨(k, j), hstep', hxm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hp, hx⟩, hxm⟩
  apply Finset.Subset.antisymm
  · exact Finset.union_subset_union (Finset.image_mono _ (Finset.erase_subset _ _))
      (Finset.image_mono _ (Finset.erase_subset _ _))
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      by_cases hp : x = (m, j)
      · subst x
        exact Finset.mem_union_right _ hm'
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hp, hx⟩, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_union_right
      by_cases hp : x = (m, j)
      · subst x
        exact Finset.mem_image.mpr ⟨(k, j), hstep', rfl⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hp, hx⟩, rfl⟩

end HigherToposTheory.AdjointFunctorCategories
