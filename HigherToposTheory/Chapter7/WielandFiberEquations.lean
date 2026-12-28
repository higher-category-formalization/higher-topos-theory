module

public import HigherToposTheory.Chapter7.WielandMappingFiberLift

/-!
# Projection equations for Wieland mapping path fibers

The two projections recover the endpoint conditions needed by the universal
property of the fiber. These equations hold for any choice of endpoint maps.
-/

public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y P Z W : SSet.{0}} (f : X ⟶ Y) (y : Y _⦋0⦌) (e₀ e₁ : P ⟶ Y)

/-- The path starts at the image of the projected simplex. -/
theorem fiberPath_start :
    fiberPath f y e₀ e₁ ≫ e₀ = fiberProj f y e₀ e₁ ≫ f := by
  apply SSet.hom_ext
  intro k
  exact ConcreteCategory.hom_ext _ _ fun p ↦ p.property.1

/-- The path ends at the chosen vertex. -/
theorem fiberPath_end :
    fiberPath f y e₀ e₁ ≫ e₁ = SSet.const y := by
  apply SSet.hom_ext
  intro k
  exact ConcreteCategory.hom_ext _ _ fun p ↦ p.property.2

/-- Two maps into the fiber agree if they agree after both projections. -/
theorem fiber_ext {g h : Z ⟶ fiberOf f y e₀ e₁}
    (hp : g ≫ fiberProj f y e₀ e₁ = h ≫ fiberProj f y e₀ e₁)
    (hq : g ≫ fiberPath f y e₀ e₁ = h ≫ fiberPath f y e₀ e₁) : g = h := by
  refine fiberLift_unique f y e₀ e₁ _ _ ?_ ?_ g hp hq
  · rw [Category.assoc, fiberPath_start, Category.assoc]
  · rw [Category.assoc, fiberPath_end, SSet.comp_const]

/-- A vertex of the fiber is determined by its underlying vertex and path. -/
theorem fiber_vertex_ext {u v : (fiberOf f y e₀ e₁) _⦋0⦌}
    (hp : (fiberProj f y e₀ e₁).app _ u = (fiberProj f y e₀ e₁).app _ v)
    (hq : (fiberPath f y e₀ e₁).app _ u = (fiberPath f y e₀ e₁).app _ v) : u = v :=
  Subtype.ext (Prod.ext hp hq)

/-- Precomposing a lift precomposes its projected map and its path. -/
theorem fiberLift_naturality (a : Z ⟶ X) (b : Z ⟶ P)
    (h₀ : b ≫ e₀ = a ≫ f) (h₁ : b ≫ e₁ = SSet.const y) (k : W ⟶ Z) :
    k ≫ fiberLift f y e₀ e₁ a b h₀ h₁ =
      fiberLift f y e₀ e₁ (k ≫ a) (k ≫ b)
        (by rw [Category.assoc, h₀, Category.assoc])
        (by rw [Category.assoc, h₁, SSet.comp_const]) := by
  apply fiberLift_unique
  · rw [Category.assoc, fiberLift_proj]
  · rw [Category.assoc, fiberLift_path]

end HigherToposTheory.WielandTower
