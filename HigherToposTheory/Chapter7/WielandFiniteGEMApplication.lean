module

public import HigherToposTheory.Chapter7.WielandGEMBasisApplication
public import HigherToposTheory.Chapter7.WielandFiniteGEMInduction
public import HigherToposTheory.Chapter7.WielandFiniteGEMFinite

/-!
# A finite product test for the initial comparison

For HTT Warning 7.2.2.31, bounded degreewise finite pointed cohomology
allows induction on the nonzero members of a homogeneous spanning family.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open SeedKernel JointTower StartTower SeedCup SeedBasis GEMBasis

/-- Under unary generation and binary splitting, it suffices to test mixed
products on the chosen family. The degree bound may be zero. -/
theorem kernel_iff_finite {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z} (D : Split E)
    (S : ∀ k, Set (PointH z k)) (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤)
    (hz : ∀ k, (0 : PointH z k) ∉ S k) (hf : ∀ k, Finite (PointH z k))
    (d : ℕ) (hd : ∀ k, d < k → Subsingleton (PointH z k))
    (hb : Splits (deg S)) (hu : ∀ i k a, UnaryGenerated (deg S i) k a) :
    E.R.Kernel ↔ Mixed D S := by
  let := finite_keep S hz hf d hd
  exact kernel_iff_restricted D S hs (generate_finite (deg S) hb hu)

end HigherToposTheory.WielandTower.FiniteGEM
