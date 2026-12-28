module

public import HigherToposTheory.Chapter7.WielandClassCalculus
public import HigherToposTheory.Chapter7.WielandClassCongruence

/-!
# Pointed nullhomotopies on the image of a map

For HTT Warning 7.2.2.31, exactness gives a factorization through the connecting
map only on pointed classes. The Kan condition on the obstruction target
recovers a nullhomotopy of the given representative.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {U V W Z : SSet.{0}} {u : U _⦋0⦌} {v : V _⦋0⦌} {w : W _⦋0⦌}

/-- If `f` kills `k` by a pointed homotopy, it kills every pointed family
whose class lies in the image of postcomposition by `k`. -/
theorem relCylinder_of_push_image [W.KanComplex] (z : Z _⦋0⦌)
    (k : U ⟶ V) (hk : k.app _ u = v) (f : V ⟶ W) (hf : f.app _ v = w)
    (a : Z ⟶ V) (ha : a.app _ z = v)
    (h : RelCylinder (.ofSimplex u) (k ≫ f) (SSet.const w))
    (hi : ∃ b, pushClass k hk b = (RelativeMorphism.ofSimplex₀ a z v ha).homotopyClass) :
    RelCylinder (.ofSimplex z) (a ≫ f) (SSet.const w) := by
  obtain ⟨b, hb⟩ := hi
  have e : pushClass f hf (RelativeMorphism.ofSimplex₀ a z v ha).homotopyClass =
      RelativeMorphism.const.homotopyClass := by
    rw [← hb, pushClass_comp, pushClass_of_relCylinder _ (by simp) h b]
    obtain ⟨p, rfl⟩ := b.eq_homotopyClass
    rw [pushClass_mk]
    apply congrArg RelativeMorphism.homotopyClass
    exact RelativeMorphism.ext (SSet.comp_const p.map w)
  rw [pushClass_mk, null_class_iff_rel] at e
  let g := RelativeMorphism.ofSimplex₀ (a ≫ f) z w ((congrArg (f.app _) ha).trans hf)
  exact (RelCylinder.iff_homotopy g RelativeMorphism.const).mpr
    ((rel_iff g RelativeMorphism.const).mp e)

end HigherToposTheory.WielandTower
