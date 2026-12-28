module

public import HigherToposTheory.Chapter7.WielandLoopSides
public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Chapter7.WielandRelativeSides

/-!
# Pulling a pointed loop homotopy back to a relative family

For HTT Warning 7.2.2.31, a family of loops on the mapping fiber can be
based on a whole subcomplex, including the sides of another loop.
-/

public section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}}

/-- If `f` sends all of `A` to `y`, the pulled-back homotopy fixes both
ends and the whole cylinder over `A`. -/
theorem RelCylinder.precomp_relativeSides {A : X.Subcomplex} {y : Y _⦋0⦌}
    {H K : Y ⊗ Δ[1] ⟶ Z} (h : RelCylinder (loopSides y) H K)
    (f : X ⟶ Y) (hf : A.ι ≫ f = SSet.const y) :
    RelCylinder (relativeSides A) (f ▷ Δ[1] ≫ H) (f ▷ Δ[1] ≫ K) := by
  have hs : Subcomplex.range ((relativeSides A).ι ≫ f ▷ Δ[1]) ≤ loopSides y := by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
    unfold relativeSides loopSides
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, ι₀_comp,
        Subcomplex.range_comp]
      exact Subcomplex.image_le_range _ _ |>.trans (le_sup_left.trans le_sup_left)
    · rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, ι₁_comp,
        Subcomplex.range_comp]
      exact Subcomplex.image_le_range _ _ |>.trans (le_sup_right.trans le_sup_left)
    · have e : (SSet.const y : (A : SSet) ⟶ Y) ▷ Δ[1] =
          snd _ _ ≫ lift (SSet.const y) (𝟙 (Δ[1] : SSet.{0})) := by
        ext <;> simp
      rw [← Subcomplex.image_le_iff, ← Subcomplex.range_comp, ← comp_whiskerRight,
        hf, e, Subcomplex.range_comp]
      exact (Subcomplex.image_le_range _ _).trans le_sup_right
  obtain ⟨L, h₀, h₁, hL⟩ := h
  refine ⟨(f ▷ Δ[1]) ▷ Δ[1] ≫ L, by rw [ι₀_comp_assoc, h₀],
    by rw [ι₁_comp_assoc, h₁], ?_⟩
  rw [← comp_whiskerRight_assoc, ← Category.assoc (relativeSides A).ι,
    ← Subcomplex.lift_ι _ hs, comp_whiskerRight_assoc, hL, whiskerRight_fst_assoc,
    Category.assoc]

end HigherToposTheory.WielandTower
