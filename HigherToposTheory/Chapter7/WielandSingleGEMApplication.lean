module

public import HigherToposTheory.Chapter7.WielandSingleGEMProper
public import HigherToposTheory.Chapter7.WielandSingleGEMMixed
public import HigherToposTheory.Chapter7.WielandSingleGEMKeep
public import HigherToposTheory.Chapter7.WielandSingleGEMSmall
public import HigherToposTheory.Chapter7.WielandGEMBasisApplication

/-!
# The initial comparison with at most one selected coordinate

For HTT Warning 7.2.2.31, in this case neither binary generation nor a
mixed product identity is required. Only unary generation in the retained
degrees is needed.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleGEM

open SeedKernel JointTower StartTower SeedCup SeedBasis GEMBasis FiniteGEM

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- For a subsingleton spanning product, unary generation suffices. -/
theorem kernel_single (E : Evaluated z) (S : ∀ k, Set (PointH z k))
    [Subsingleton (Subtype (keep S))] (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤)
    (hu : ∀ i k a, UnaryGenerated (deg S i) k a) : E.R.Kernel := by
  obtain ⟨D⟩ := exists_split E
  have hg := generate_finite (deg S) ((splits_iff _).mpr (proper_single _)) hu
  exact (kernel_iff_restricted D S hs hg).mpr (mixed_single D S)

/-- A single possible nonzero class in degree `d` requires only generation
for that degree, even if the class itself vanishes. -/
theorem kernel_degree (E : Evaluated z) (d : ℕ)
    (ho : ∀ k, k ≠ d → Subsingleton (PointH z k))
    (hd : ∃ u : PointH z d, ∀ a, a = 0 ∨ a = u)
    (hu : ∀ k a, UnaryGenerated d k a) : E.R.Kernel := by
  let := single_keep z (unique_class z d ho hd)
  apply kernel_single E (nonzero z) (span_nonzero z)
  intro i
  have he : deg (nonzero z) i = d := by
    by_contra h
    exact i.property ((ho _ h).elim _ _)
  rw [he]
  exact hu

end HigherToposTheory.WielandTower.SingleGEM
