module

public import HigherToposTheory.Chapter7.WielandOnePrimitive
public import HigherToposTheory.Chapter7.WielandEMPositive
public import HigherToposTheory.Chapter7.WielandEMTranslate

/-!
# The first positive Adem relation relative to a subcomplex

The integral lift supplies a primitive for the double square. Pulling it
back along the input keeps the contraction fixed wherever the input vanishes.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

/-- The composite of two first squares is null relative to the zero locus
of any input cocycle, including inputs of degree zero. -/
theorem sqOne_sqOne_relative {X : SSet.{0}} {n : ℕ} (A : X.Subcomplex)
    (f : X ⟶ EM n) (hf : A.ι ≫ f = emZero n) :
    RelCylinder A (f ≫ steenrodSq 1 n ≫ steenrodSq 1 (n + 1)) (emZero (n + 2)) := by
  rw [relCylinder_iff_emZero_emAdd, emAdd_emZero, relCylinder_emZero_succ_iff]
  exact ⟨f ≫ sqOnePrimitive n, by rw [← Category.assoc, hf, emZero_comp_sqOnePrimitive],
    by rw [Category.assoc, sqOnePrimitive_coboundary]⟩

/-- The universal double square has a contraction fixed at the zero vertex. -/
theorem sqOne_sqOne_pointed (n : ℕ) :
    RelCylinder (Subcomplex.ofSimplex (zeroVertex (ZMod 2) n))
      (steenrodSq 1 n ≫ steenrodSq 1 (n + 1)) (emZero (n + 2)) := by
  simpa only [Category.id_comp] using
    sqOne_sqOne_relative (Subcomplex.ofSimplex (zeroVertex (ZMod 2) n)) (𝟙 (EM n))
      (by rw [Category.comp_id, Subcomplex.ofSimplex_ι]; rfl)

end HigherToposTheory.WielandTower
