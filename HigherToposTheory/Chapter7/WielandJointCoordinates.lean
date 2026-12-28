module

public import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Joint coordinates for the Wieland tower

After restriction to the next fiber, the joint map and the zero section have
the same first coordinate. A pointed nullhomotopy of the restricted attachment
can therefore compare them while keeping that coordinate fixed.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

variable {X V W Y : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {w : W _⦋0⦌} {y : Y _⦋0⦌}

/-- Pair the stage projection with its pointed attachment. -/
def jointMap (π : PMap v x) (f : V ⟶ Y) (hf : f.app _ v = y) :
    PMap (Y := X ⊗ Y) v ⟨x, y⟩ :=
  RelativeMorphism.ofSimplex₀ (lift π.map f) v _ (by
    exact Prod.ext (pointedMapEquiv v x π).property hf)

/-- Include the preceding stage at the basepoint of the attaching space. -/
def jointZero (x : X _⦋0⦌) (y : Y _⦋0⦌) : PMap (Y := X ⊗ Y) x ⟨x, y⟩ :=
  RelativeMorphism.ofSimplex₀ (lift (𝟙 X) (SSet.const y)) x _ (by
    refine Prod.ext rfl ?_
    change (SSet.const (X := X) y).app _ x = y
    simp)

/-- Restrict both coordinates along the next projection. -/
theorem comp_jointMap_map (q : PMap w v) (π : PMap v x) (f : V ⟶ Y) (hf : f.app _ v = y) :
    (q.comp (jointMap π f hf) (SSet.comp_const _ _) : PMap (Y := X ⊗ Y) w ⟨x, y⟩).map =
      lift (q.map ≫ π.map) (q.map ≫ f) :=
  comp_lift q.map π.map f

/-- Restricting the zero section leaves the second coordinate constant. -/
theorem comp_jointZero_map (q : PMap w v) (π : PMap v x) (y : Y _⦋0⦌) :
    ((q.comp π (SSet.comp_const _ _) : PMap w x).comp (jointZero x y) (SSet.comp_const _ _) :
      PMap (Y := X ⊗ Y) w ⟨x, y⟩).map = lift (q.map ≫ π.map) (SSet.const y) := by
  change (q.map ≫ π.map) ≫ lift (𝟙 X) (SSet.const y) = _
  rw [comp_lift, Category.comp_id, SSet.comp_const]

end HigherToposTheory.WielandTower
