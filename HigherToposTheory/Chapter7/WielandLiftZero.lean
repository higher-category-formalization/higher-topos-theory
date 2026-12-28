module

public import HigherToposTheory.Chapter7.WielandLiftBase
import HigherToposTheory.Chapter7.WielandLiftEdge
import HigherToposTheory.Chapter7.WielandLiftPoint

/-!
# Filling complementary edges

Each representative starts at the identity, so its boundary compares the
prescribed vertex with the translate indexed by the final permutation.
-/

public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

variable {A : Target} {P : Data A}

/-- The vertex condition supplies a primitive for each complementary edge. -/
theorem fillable_zero (u : Level P 0) : Fillable u := by
  intro j
  rw [extra, ← Category.assoc, edge, j.val.property.1, Preadditive.add_comp]
  simp only [point, Category.assoc, u.equiv, P.one, HomologicalComplex.id_f, Category.comp_id]
  rw [← Category.assoc, u.value]
  exact P.vertex (j.val.val 1)

end HigherToposTheory.WielandTower.ShuffleLift
