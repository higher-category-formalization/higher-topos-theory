module

public import HigherToposTheory.Chapter7.WielandLoopCoboundary
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Pulling back pointed loop representatives

In the tower argument for HTT Warning 7.2.2.31, a loop reduction on a mapping
fiber can be tested along a pointed map from the cyclic nerve. Pullback keeps
the homotopy fixed on both ends and the basepoint path, and carries the
chosen representative to the one for the pulled-back cocycle.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}}

/-- A pointed map of sources preserves homotopies relative to all three loop sides. -/
theorem RelCylinder.precomp_loopSides {x : X _⦋0⦌} {y : Y _⦋0⦌}
    {H K : Y ⊗ Δ[1] ⟶ Z} (h : RelCylinder (loopSides y) H K)
    (f : X ⟶ Y) (hf : f.app _ x = y) :
    RelCylinder (loopSides x) (f ▷ Δ[1] ≫ H) (f ▷ Δ[1] ≫ K) := by
  have hs : Subcomplex.range ((loopSides x).ι ≫ f ▷ Δ[1]) ≤ loopSides y := by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
    unfold loopSides
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, ι₀_comp,
        Subcomplex.range_comp]
      exact Subcomplex.image_le_range _ _ |>.trans (le_sup_left.trans le_sup_left)
    · rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, ι₁_comp,
        Subcomplex.range_comp]
      exact Subcomplex.image_le_range _ _ |>.trans (le_sup_right.trans le_sup_left)
    · rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, lift_whiskerRight,
        const_comp, hf]
      exact le_sup_right
  obtain ⟨L, h₀, h₁, hL⟩ := h
  refine ⟨(f ▷ Δ[1]) ▷ Δ[1] ≫ L, by rw [ι₀_comp_assoc, h₀],
    by rw [ι₁_comp_assoc, h₁], ?_⟩
  rw [← comp_whiskerRight_assoc, ← Category.assoc (loopSides x).ι,
    ← Subcomplex.lift_ι _ hs, comp_whiskerRight_assoc, hL, whiskerRight_fst_assoc,
    Category.assoc]

/-- The canonical loop of a cocycle commutes with change of source. -/
theorem comp_loopCoboundary {m : ℕ} (f : X ⟶ Y) (a : Y ⟶ EM m) :
    f ▷ Δ[1] ≫ loopCoboundary a = loopCoboundary (f ≫ a) := by
  unfold loopCoboundary
  rw [coPath_naturality_assoc, Category.assoc]

end HigherToposTheory.WielandTower
