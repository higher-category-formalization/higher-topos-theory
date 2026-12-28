module

public import HigherToposTheory.Chapter7.WielandCochainNull
public import HigherToposTheory.Chapter7.WielandEMAdd
import HigherToposTheory.Chapter7.WielandCylinderLift

/-!
# Relative nullhomotopies in positive Eilenberg–MacLane degrees

In the Wieland tower, lifting a relative cylinder along the coboundary fibration
produces a primitive at its final endpoint. Conversely, a primitive vanishing on
the subcomplex contracts there, and its cylinder descends by coboundary.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

private lemma coZero_coboundary (m : ℕ) :
    coZero (X := X) m ≫ coboundaryToCocycles (ZMod 2) m = emZero (m + 1) := by
  ext n x
  apply Subtype.ext
  apply Subtype.ext
  funext β
  change cobdry (0 : (⦋m⦌ ⟶ n.unop) → ZMod 2) β = 0
  simp [cobdry]

/-- A positive-degree cocycle is nullhomotopic relative to `A` precisely when
it has a primitive restricting to zero on `A`. -/
theorem relCylinder_emZero_succ_iff (A : X.Subcomplex) (g : X ⟶ EM (m + 1)) :
    RelCylinder A (emZero _) g ↔ ∃ u : X ⟶ cochains (ZMod 2) m,
      A.ι ≫ u = coZero m ∧ u ≫ coboundaryToCocycles (ZMod 2) m = g := by
  constructor
  · rintro ⟨H, h₀, h₁, hA⟩
    rw [← coZero_coboundary] at h₀ hA
    obtain ⟨L, hL, _, hLA⟩ :=
      exists_relCylinder_lift A (coboundaryToCocycles (ZMod 2) m) (coZero m) H h₀ hA
    refine ⟨ι₁ ≫ L, ?_, by rw [Category.assoc, hL, h₁]⟩
    rw [← ι₁_comp_assoc, hLA, ι₁_fst_assoc]
    rfl
  · rintro ⟨u, hu, rfl⟩
    have h := (relCylinder_coZero A u hu).postcomp (coboundaryToCocycles (ZMod 2) m)
    rwa [coZero_coboundary] at h

end HigherToposTheory.WielandTower
