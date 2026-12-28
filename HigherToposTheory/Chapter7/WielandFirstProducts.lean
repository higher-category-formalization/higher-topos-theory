module

public import HigherToposTheory.Chapter7.WielandFirstRelative
public import HigherToposTheory.Chapter7.WielandGEM

/-!
# First-index squares on represented cohomology

For the free resolution in the Sullivan argument of HTT Warning 7.2.2.31,
the relation must hold on all classes of a product, including classes that
do not come from a single factor.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- On ordinary mod-two cohomology, applying the first square after the
`b`-th square gives the next square for even `b` and zero for odd `b`. -/
theorem ordinarySq_one (X : SSet.{0}) (b n : ℕ) (x : Mod2Cohomology X n) :
    mod2CohomologySq X 1 (n + b) (mod2CohomologySq X b n x) =
      if Even b then mod2CohomologySq X (b + 1) n x else 0 := by
  by_cases hb : b ≤ n
  · refine Quotient.inductionOn x fun f ↦ ?_
    have h := sqOne_relative hb ⊥ f (Subsingleton.elim _ _)
    rw [← Category.assoc] at h
    split at h <;> simp only [*] <;>
      exact Quotient.sound ((RelCylinder.iff_homotopy (RelativeMorphism.botEquiv.symm _)
        (RelativeMorphism.botEquiv.symm _)).mp h)
  · rw [mod2CohomologySq_of_gt X (Nat.lt_of_not_ge hb), map_zero,
      mod2CohomologySq_of_gt X (by omega : n < b + 1), ite_self]

/-- The operation identity on a product of Eilenberg–MacLane spaces
requires no bound on the number or degrees of its factors. -/
theorem gemSq_one {ι : Type} (d : ι → ℕ) (b n : ℕ) :
    (mod2CohomologySq (gem d) 1 (n + b)).comp (mod2CohomologySq (gem d) b n) =
      if Even b then mod2CohomologySq (gem d) (b + 1) n else 0 := by
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.comp_apply, ordinarySq_one]
  split <;> rfl

end HigherToposTheory.WielandTower
