module

public import HigherToposTheory.Chapter7.WielandVertexMixRealize
public import HigherToposTheory.Chapter7.WielandVertexMixSupport
public import HigherToposTheory.Chapter7.WielandVertexMixReduce
public import HigherToposTheory.Chapter7.WielandZeroGEMApplication
public import HigherToposTheory.Chapter7.WielandSeedBasisLinear

/-!
# The initial comparison detected on vertices

For HTT Warning 7.2.2.31, when the pointed cohomology of the input is
finite and concentrated in degree zero, a fiber vertex must behave as one
input vertex on all degree-zero classes simultaneously.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.VertexMix

open SeedKernel JointTower StartTower SeedCup SeedBasis GEMBasis

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z} (D : Split E)


/-- The same input vertex works for all the values read at a given fiber vertex. -/
@[expose] def ReadsVertices : Prop :=
  ∀ y, ∃ x, ∀ a : PointH z 0, ev (D.value 0 a) y = ev a x

/-- Vertex realization detects degree-zero product preservation. -/
theorem product_iff_reads [Finite (PointH z 0)] :
    (∀ a b : PointH z 0, D.value 0 (product a b) = product (D.value 0 a) (D.value 0 b)) ↔
      ReadsVertices D := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := realize z (fun a => ev (D.value 0 a) y)
      (fun a b => by rw [value_add, ev_add]) (fun a b => by rw [h, ev_product])
    exact ⟨x, fun a => (hx a).symm⟩
  · intro h a b
    apply ev_ext
    intro y
    obtain ⟨x, hx⟩ := h y
    rw [hx, ev_product, ev_product, hx, hx]

/-- With positive cohomology zero, the kernel test is exactly vertex realization. -/
theorem kernel_iff_reads [Finite (PointH z 0)]
    (ho : ∀ k, 0 < k → Subsingleton (PointH z k)) :
    E.R.Kernel ↔ ReadsVertices D := by
  let := finite_support z ho
  exact (ZeroGEM.kernel_iff_zero D _ (span_support z) (supported z ho)).trans
    ((mixed_iff D ho).trans (product_iff_reads D))

end HigherToposTheory.WielandTower.VertexMix
