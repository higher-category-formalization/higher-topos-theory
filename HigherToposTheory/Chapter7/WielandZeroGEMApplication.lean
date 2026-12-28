module

public import HigherToposTheory.Chapter7.WielandZeroGEMDegree
public import HigherToposTheory.Chapter7.WielandZeroGEMHigh
public import HigherToposTheory.Chapter7.WielandGEMBasisApplication

/-!
# Generation for finite discrete products

For HTT Warning 7.2.2.31, a finite spanning product concentrated in
degree zero leaves only mixed products to test at the first stage.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ZeroGEM

open SeedKernel JointTower StartTower SeedCup SeedBasis GEMBasis FiniteGEM

/-- The coordinate functions generate all pointed classes on a finite discrete product. -/
theorem generates (ι : Type) [Finite ι] : Generates (deg0 ι) := by
  apply (generates_iff _).mpr
  intro k a
  cases k with
  | zero => exact degree_zero ι a
  | succ n =>
    rw [(high ι _ (Nat.succ_pos n)).elim a 0]
    exact Hull.zero _

/-- With all selected degrees zero, generation follows from finiteness. -/
theorem kernel_iff_zero {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z} (D : Split E)
    (S : ∀ k, Set (PointH z k)) [Finite (Subtype (keep S))]
    (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤) (hd : ∀ i, deg S i = 0) :
    E.R.Kernel ↔ Mixed D S := by
  apply kernel_iff_restricted D S hs
  rw [show deg S = deg0 _ from funext hd]
  exact generates _

end HigherToposTheory.WielandTower.ZeroGEM
