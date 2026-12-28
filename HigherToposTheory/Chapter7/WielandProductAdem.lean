module

public import HigherToposTheory.Chapter7.WielandFirstAdem
public import HigherToposTheory.Chapter7.WielandGEMCylinder

/-!
# The first Adem relation on products of cocycle complexes

The factors may have different degrees. Their relative contractions assemble
into one cylinder fixed on the common zero locus.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

variable {ι : Type} (d : ι → ℕ)

/-- Apply the first Steenrod square to every coordinate. -/
noncomputable def gemSqOne : gem d ⟶ gem (fun i => d i + 1) :=
  gemLift _ fun i => gemProjection d i ≫ steenrodSq 1 (d i)

@[simp]
theorem gemSqOne_projection (i : ι) :
    gemSqOne d ≫ gemProjection (fun j => d j + 1) i =
      gemProjection d i ≫ steenrodSq 1 (d i) :=
  gemLift_projection _ (fun j => gemProjection d j ≫ steenrodSq 1 (d j)) i

/-- Two successive first squares admit a simultaneous nullhomotopy relative
to any subcomplex on which the input family is zero. -/
theorem gemSqOne_gemSqOne_relative {X : SSet.{0}} (A : X.Subcomplex)
    (f : X ⟶ gem d) (hf : A.ι ≫ f = SSet.const (gemPoint d)) :
    RelCylinder A (f ≫ gemSqOne d ≫ gemSqOne (fun i => d i + 1))
      (SSet.const (gemPoint (fun i => d i + 2))) := by
  apply (relCylinder_gem_iff _ A _ _).2
  intro i
  exact sqOne_sqOne_relative A (f ≫ gemProjection d i) (by rw [← Category.assoc, hf]; rfl)

end HigherToposTheory.WielandTower
