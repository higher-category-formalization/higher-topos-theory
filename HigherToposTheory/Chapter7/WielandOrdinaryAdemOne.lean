module

public import HigherToposTheory.Chapter7.WielandFirstAdem

/-!
# The first positive Adem relation on ordinary cohomology

For the Sullivan argument in HTT Warning 7.2.2.31, we pass the relative
contraction of the double first square to ordinary homotopy classes.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- The first square has square zero on ordinary mod-two cohomology. -/
theorem ordinarySq_one_one (X : SSet.{0}) (n : ℕ) (x : Mod2Cohomology X n) :
    mod2CohomologySq X 1 (n + 1) (mod2CohomologySq X 1 n x) = 0 := by
  refine Quotient.inductionOn x fun f ↦ ?_
  apply Quotient.sound
  change Nonempty (SSet.Homotopy ((f ≫ steenrodSq 1 n) ≫ steenrodSq 1 (n + 1))
    (emZero (n + 2)))
  rw [Category.assoc]
  exact (RelCylinder.iff_homotopy (RelativeMorphism.botEquiv.symm _)
    (RelativeMorphism.botEquiv.symm _)).mp (sqOne_sqOne_relative ⊥ f (Subsingleton.elim _ _))

end HigherToposTheory.WielandTower
