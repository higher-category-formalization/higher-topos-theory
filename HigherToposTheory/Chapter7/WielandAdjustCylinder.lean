module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandPointedMaps
import HigherToposTheory.Chapter7.WielandPointCylinder

/-!
# Fixing the basepoint of a simplicial homotopy

For the pointed cohomology comparison in HTT Warning 7.2.2.31, translate
each slice by the value of the homotopy at the basepoint. Over ℤ/2 this
translation cancels that value and leaves both endpoints unchanged.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Ordinary homotopy between pointed cocycles implies pointed homotopy,
including in degree zero. -/
theorem based_of_homotopy {X : SSet.{0}} (x : X _⦋0⦌) {n : ℕ}
    (f g : PMap x (zeroVertex (ZMod 2) n))
    (h : Nonempty (SSet.Homotopy f.map g.map)) : Nonempty (f.Homotopy g) := by
  obtain ⟨H⟩ := h
  have hf : f.map.app _ x = zeroVertex (ZMod 2) n := (pointedMapEquiv _ _ f).property
  have hg : g.map.app _ x = zeroVertex (ZMod 2) n := (pointedMapEquiv _ _ g).property
  have h₀ : ι₀ ≫ H.h = f.map := H.h₀
  have h₁ : ι₁ ≫ H.h = g.map := H.h₁
  apply (RelCylinder.iff_homotopy f g).mp
  apply (relCylinder_ofSimplex_iff x _ _).mpr
  refine ⟨emAdd H.h ((SSet.const (X := X) x) ▷ Δ[1] ≫ H.h), ?_, ?_, ?_⟩
  · rw [comp_emAdd, ι₀_comp_assoc, h₀, const_comp, hf]
    exact emAdd_emZero _
  · rw [comp_emAdd, ι₁_comp_assoc, h₁, const_comp, hg]
    exact emAdd_emZero _
  · rw [comp_emAdd, lift_whiskerRight_assoc, comp_const, emAdd_self, hf]
    rfl

end HigherToposTheory.WielandTower
