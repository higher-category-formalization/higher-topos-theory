module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# The shuffle basis in degree zero

The only vertex of a based tuple is the identity, so the distinguished
word with no steps accounts for the entire basis up to translation.
-/

public section

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange CategoryTheory CategoryTheory.Limits SSet

/-- Every based vertex is the distinguished word of the empty shuffle. -/
theorem based_zero (x : Based 0) : x.val = word (initial (0 : Fin 1)) := by
  funext i
  rw [Fin.eq_zero i, x.property.1, word, Function.comp_apply, Walk.path_zero, embed_zero]

/-- There are no complementary orbits in degree zero. -/
theorem other_empty : IsEmpty (Other 0) :=
  ⟨fun x => x.property 0 (based_zero x.val)⟩

end HigherToposTheory.WielandTower.ShuffleBasis
