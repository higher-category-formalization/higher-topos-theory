module

public import HigherToposTheory.Chapter7.WielandGEMBasisImage
public import HigherToposTheory.Chapter7.WielandGEMBasisGenerated
import HigherToposTheory.Chapter7.WielandGEMBasisFree
public import HigherToposTheory.Chapter7.WielandSeedBasisTest
public import HigherToposTheory.Chapter7.WielandSeedCupApplication

/-!
# Testing both generation and products on the same spanning family

For HTT Warning 7.2.2.31, first restrict to the product indexed by chosen
spanning classes. Generation is required only on this smaller product. The
comparison kernel can then be tested on distinct pairs in this family.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GEMBasis

open SeedKernel JointTower StartTower SeedCup SeedBasis

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z} (D : Split E)
  (S : ∀ k, Set (PointH z k)) (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤)

include hs in
/-- Test the kernel using only the spanning product and its mixed pairs. -/
theorem kernel_iff_restricted (hg : Generates (deg S)) : E.R.Kernel ↔ Mixed D S := by
  rw [← multiplicative_iff_mixed D S hs]
  refine ⟨fun hk => multiplicative_of_kernel E hk D, fun hm => ?_⟩
  apply (kernel_iff_image D).mpr
  intro k a
  constructor
  · intro h
    obtain ⟨b, _, hb⟩ := (image_iff D k a).mp h
    exact ⟨b, hb⟩
  · rw [restriction_image E S hs k]
    rintro ⟨b, rfl⟩
    refine pull_generated D (deg S) (restrict E S) hg hm ?_ k b
    intro i
    rw [pull_cls]
    exact (image_iff D _ _).mpr ⟨_, free_cls E i.val, rfl⟩

include hs in
/-- The resulting comparison still has the original stage and base map. -/
theorem initial_restricted (hg : Generates (deg S)) (hm : Mixed D S) :
    ∃ U : Compared (input z 0) 0 z 0, U.A = E.R.stage ∧ HEq U.base E.R.j := by
  have hk := (kernel_iff_restricted D S hs hg).mpr hm
  exact ⟨compared E.R hk, compared_stage E.R hk, heq_of_eq (compared_base E.R hk)⟩

end HigherToposTheory.WielandTower.GEMBasis
