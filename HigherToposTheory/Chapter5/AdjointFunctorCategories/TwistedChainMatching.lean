module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Basic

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
  have hj : j ∈ intervalChainSupport (s.erase (m, j)) :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, j), hstep', rfl⟩)
  have hm' : m ∈ intervalChainSupport (s.erase (m, j)) := by
    by_cases hmj : m = j
    · simpa only [hmj] using hj
    · exact Finset.mem_union_right _ ((Finset.erase_image_subset_image_erase Prod.snd s (m, j))
        (Finset.mem_erase.mpr ⟨hmj, hm⟩))
  by_cases hp : (m, j) ∈ s
  · calc
      intervalChainSupport (s.erase (m, j)) =
          insert j (insert m (intervalChainSupport (s.erase (m, j)))) := by
            rw [Finset.insert_eq_of_mem hm', Finset.insert_eq_of_mem hj]
      _ = intervalChainSupport (insert (m, j) (s.erase (m, j))) := by
        simp only [intervalChainSupport, Finset.image_insert, Finset.insert_union,
          Finset.union_insert]
      _ = intervalChainSupport s := congrArg intervalChainSupport (Finset.insert_erase hp)
  · rw [Finset.erase_eq_of_notMem hp]

end HigherToposTheory.AdjointFunctorCategories
