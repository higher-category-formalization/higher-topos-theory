module

public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Restricting a pointed homotopy along a map

For HTT Warning 7.2.2.31, a pointed comparison can be pulled back along
a loop family while keeping the whole loop boundary fixed.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

/-- A pointed cylinder pulls back relative to any subcomplex sent to the basepoint. -/
theorem RelCylinder.precomp_pointed {X Y Z : SSet.{0}} {x : X _⦋0⦌} {f g : X ⟶ Y}
    (h : RelCylinder (.ofSimplex x) f g) (A : Z.Subcomplex) (p : Z ⟶ X)
    (hp : A.ι ≫ p = SSet.const x) : RelCylinder A (p ≫ f) (p ≫ g) := by
  let q : (A : SSet) ⟶ Subcomplex.ofSimplex x :=
    SSet.const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩
  have e : A.ι ≫ p = q ≫ (Subcomplex.ofSimplex x).ι := by
    simp [hp, q]
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨p ▷ Δ[1] ≫ H, by rw [ι₀_comp_assoc, h₀], by rw [ι₁_comp_assoc, h₁], ?_⟩
  rw [← comp_whiskerRight_assoc, ← Category.assoc A.ι, e, comp_whiskerRight_assoc,
    hH, whiskerRight_fst_assoc, Category.assoc]

end HigherToposTheory.WielandTower
