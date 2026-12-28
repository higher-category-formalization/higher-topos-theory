module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Relative additivity with a nullhomotopic summand

For the suspension argument in HTT Warning 7.2.2.31, the second summand
need only be nullhomotopic after forgetting the boundary condition.
-/

@[expose] public noncomputable section

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A pointed operation distributes over addition up to homotopy relative
to the vanishing locus of the first summand if the second is freely null. -/
theorem operation_add_of_null {X : SSet.{0}} {p q : ℕ} (A : X.Subcomplex)
    (u v : X ⟶ EM p) (F : EM p ⟶ EM q) (hu : A.ι ≫ u = emZero p)
    (hv : RelCylinder ⊥ (emZero p) v)
    (hF : F.app _ (zeroVertex (ZMod 2) p) = zeroVertex (ZMod 2) q) :
    RelCylinder A (emAdd u v ≫ F) (emAdd (u ≫ F) (v ≫ F)) := by
  obtain ⟨V, h₀, h₁, _⟩ := hv
  -- Translation by v gives a cylinder from v to zero.
  let W := emAdd (fst X Δ[1] ≫ v) V
  have w₀ : ι₀ ≫ W = v := by
    unfold W
    rw [comp_emAdd, ι₀_fst_assoc, h₀, emAdd_emZero]
  have w₁ : ι₁ ≫ W = emZero p := by
    unfold W
    rw [comp_emAdd, ι₁_fst_assoc, h₁, emAdd_self]
  have hz : (emZero p : X ⟶ EM p) ≫ F = emZero q := by
    rw [emZero, SSet.const_comp, hF, emZero]
  -- On A the two terms involving W coincide and cancel.
  refine ⟨emAdd (emAdd (fst _ _ ≫ u) W ≫ F) (emAdd (W ≫ F) (fst _ _ ≫ v ≫ F)), ?_, ?_, ?_⟩
  · rw [comp_emAdd, ← Category.assoc, comp_emAdd, ι₀_fst_assoc, w₀,
      comp_emAdd, ← Category.assoc, w₀, ι₀_fst_assoc, emAdd_self, emAdd_emZero]
  · rw [comp_emAdd, ← Category.assoc, comp_emAdd, ι₁_fst_assoc, w₁, emAdd_emZero,
      comp_emAdd, ← Category.assoc, w₁, hz, ι₁_fst_assoc, emZero_emAdd]
  · rw [comp_emAdd, ← Category.assoc, comp_emAdd, whiskerRight_fst_assoc, hu,
      comp_emZero, emZero_emAdd, comp_emAdd _ (W ≫ F),
      ← Category.assoc _ W F, emAdd_left_cancel,
      whiskerRight_fst_assoc, ← Category.assoc A.ι (emAdd u v), comp_emAdd, hu,
      emZero_emAdd, Category.assoc]

end HigherToposTheory.WielandTower
