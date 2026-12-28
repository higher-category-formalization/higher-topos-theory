module

public import HigherToposTheory.Chapter7.WielandCocycle
public import HigherToposTheory.Chapter7.WielandGEMBoundary
public import HigherToposTheory.Chapter7.WielandPointCylinder

/-!
# The cocycle comparison for the Wieland tower

This identifies the relative homotopy relation on maps into a product of
Eilenberg–MacLane complexes. Identifying the attaching maps of a particular
tower with operations on cochains requires a separate comparison.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

variable {ι : Type} {X : SSet.{0}} {d : ι → ℕ}

/-- A map to the product is a family of normalized cocycles on its source. -/
noncomputable def gemCycleEquiv (d : ι → ℕ) (X : SSet.{0}) :
    (X ⟶ gem d) ≃ (∀ i, NCycle X (d i)) :=
  (gemHomEquiv d X).trans (Equiv.piCongrRight fun i => cycleEquiv X (d i))

lemma gemCycleEquiv_apply (f : X ⟶ gem d) (i : ι) (x : X _⦋d i⦌) :
    (gemCycleEquiv d X f i).val.val x = emEval (f ≫ gemProjection d i) x := rfl

/-- Compare Mathlib relative homotopies directly with normalized cochains. -/
theorem gem_homotopy_iff {A : X.Subcomplex} {B : (gem d).Subcomplex}
    {φ : (A : SSet) ⟶ (B : SSet)} (u v : RelativeMorphism A B φ) :
    Nonempty (u.Homotopy v) ↔ ∀ i, IsRelBoundary A (d i)
      (fun x => (gemCycleEquiv d X u.map i).val.val x +
        (gemCycleEquiv d X v.map i).val.val x) :=
  (RelCylinder.iff_homotopy u v).symm.trans (relCylinder_gem_boundary_iff A u.map v.map)

/-- A pointed map contracts through pointed maps precisely when every
coordinate is a coboundary with a primitive vanishing at the basepoint. -/
theorem gem_pointed_null_iff (x : X _⦋0⦌) (f : X ⟶ gem d)
    (hx : f.app _ x = gemPoint d) :
    (∃ H : X ⊗ Δ[1] ⟶ gem d, ι₀ ≫ H = f ∧ ι₁ ≫ H = SSet.const (gemPoint d) ∧
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫ H = SSet.const (gemPoint d)) ↔
      ∀ i, IsRelBoundary (.ofSimplex x) (d i) (gemCycleEquiv d X f i).val.val := by
  have h := relCylinder_ofSimplex_iff x f (SSet.const (gemPoint d))
  rw [hx] at h
  rw [← h, relCylinder_gem_boundary_iff]
  apply forall_congr'
  intro i
  change IsRelBoundary _ _ (fun y => emEval (f ≫ gemProjection d i) y +
    emEval (emZero (d i)) y) ↔ _
  simp only [emEval_emZero, add_zero]
  rfl

end HigherToposTheory.WielandTower
