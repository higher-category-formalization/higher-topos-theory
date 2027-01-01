module

public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import HigherToposTheory.Chapter3.MarkedLimits
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

/-!
# Base change of the natural marking

The natural marking of a Cartesian fibration pulls back along any simplicial
map to the natural marking of the pulled-back fibration. This combines
[HTT Proposition 2.4.1.3(2), printed p. 115](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=133)
with the agreement between Cartesian and locally Cartesian edges in a Cartesian
fibration. Pullback along a vertex gives the marked object used for the fiber
restriction of [HTT Proposition 3.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174).
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

variable {X' X S' S : SSet.{u}} {q : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}

/-- An edge of the base change of a Cartesian fibration is naturally marked exactly when
its projection to the original total space is naturally marked. -/
theorem mem_natural_baseChange_iff (h : IsPullback q p' p g) (hp : IsCartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ X') :
    e ∈ (natural p' (isCartesianFibration_of_isPullback h hp)).marked ↔
      e ≫ q ∈ (natural p hp).marked := by
  rw [mem_natural_marked_iff, mem_natural_marked_iff,
    ← (isCartesianFibration_of_isPullback h hp).isLocallyCartesianEdge_iff,
    ← hp.isLocallyCartesianEdge_iff]
  exact isLocallyCartesianEdge_iff_of_isPullback h e

/-- The total-space projection from the base change of a Cartesian fibration preserves
the natural markings. -/
@[expose, simps]
def naturalBaseChangeMap (h : IsPullback q p' p g) (hp : IsCartesianFibration p) :
    natural p' (isCartesianFibration_of_isPullback h hp) ⟶ natural p hp where
  hom := q
  map_mem {e} he := (mem_natural_baseChange_iff h hp e).1 he

/-- The natural marking on the pullback of a Cartesian fibration gives the marked
pullback along the maximally marked base map. -/
theorem isPullback_naturalHom_of_isPullback (h : IsPullback q p' p g)
    (hp : IsCartesianFibration p) :
    IsPullback (naturalBaseChangeMap h hp)
      (naturalHom p' (isCartesianFibration_of_isPullback h hp)) (naturalHom p hp) (sharp.map g) := by
  apply MarkedSSet.isPullback_of_marked_iff h
  intro e
  exact ⟨fun he ↦ ⟨(mem_natural_baseChange_iff h hp e).1 he, mem_sharp_marked _ _⟩,
    fun he ↦ (mem_natural_baseChange_iff h hp e).2 he.1⟩

end HigherToposTheory.MarkedSSet
