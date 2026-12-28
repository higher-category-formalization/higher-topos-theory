module

public import HigherToposTheory.Chapter7.WielandGEM
public import HigherToposTheory.Chapter7.WielandTowerPointClasses

/-!
# Restriction and extension by zero on Wieland products

The factors indexed by a predicate form a pointed retract of the full product.
The projection formulas describe which coordinates a comparison must kill
for it to factor up to pointed homotopy through this retract.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {ι : Type} (d : ι → ℕ) (P : ι → Prop)

local notation "D" => (fun i : Subtype P => d (Subtype.val i))

/-- Keep just the coordinates satisfying `P`. -/
def gemRestrict : PMap (gemPoint d) (gemPoint D) :=
  SSet.RelativeMorphism.ofSimplex₀ (gemLift D fun i ↦ gemProjection d i.val) _ _ rfl

theorem gemRestrict_projection (i : Subtype P) :
    (gemRestrict d P).map ≫ gemProjection D i = gemProjection d i.val := rfl

/-- Extend a tuple by the zero cocycle outside `P`. -/
def gemExtend : PMap (gemPoint D) (gemPoint d) := by
  classical
  let q : ∀ i, gem D ⟶ (cocycles (ZMod 2) (d i) : SSet.{0}) := fun i ↦
    if hi : P i then gemProjection D ⟨i, hi⟩ else SSet.const (zeroVertex (ZMod 2) (d i))
  refine SSet.RelativeMorphism.ofSimplex₀ (gemLift d q) _ _ (funext fun i ↦ ?_)
  change (q i).app _ (gemPoint D) = zeroVertex (ZMod 2) (d i)
  unfold q
  split <;> rfl

theorem gemExtend_projection_of_mem (i : ι) (hi : P i) :
    (gemExtend d P).map ≫ gemProjection d i = gemProjection D ⟨i, hi⟩ := by
  simp only [gemExtend, SSet.RelativeMorphism.ofSimplex₀, gemLift_projection, dite_eq_left hi]

theorem gemExtend_projection_of_not_mem (i : ι) (hi : ¬ P i) :
    (gemExtend d P).map ≫ gemProjection d i = SSet.const (zeroVertex (ZMod 2) (d i)) := by
  simp only [gemExtend, SSet.RelativeMorphism.ofSimplex₀, gemLift_projection, dite_eq_right hi]

/-- Restriction recovers every tuple extended by zero. -/
theorem gemExtend_restrict :
    (gemExtend d P).map ≫ (gemRestrict d P).map = 𝟙 (gem D) := by
  refine Fan.IsLimit.hom_ext (gemIsLimit D) _ _ fun i ↦ ?_
  change ((gemExtend d P).map ≫ (gemRestrict d P).map) ≫ gemProjection D i =
    𝟙 (gem D) ≫ gemProjection D i
  rw [Category.assoc, Category.id_comp, gemRestrict_projection,
    gemExtend_projection_of_mem d P i.val i.property]

end HigherToposTheory.WielandTower
