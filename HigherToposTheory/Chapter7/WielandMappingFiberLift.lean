module

public import HigherToposTheory.Chapter7.WielandMappingFiber

/-!
# Maps into a Wieland mapping path fiber

A map into the next stage of the tower consists of a map into the preceding
stage and a path from its composite with the attaching map to the chosen vertex.
-/

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y P Z : SSet.{0}} (f : X ⟶ Y) (y : Y _⦋0⦌) (e₀ e₁ : P ⟶ Y)
  (a : Z ⟶ X) (b : Z ⟶ P) (h₀ : b ≫ e₀ = a ≫ f) (h₁ : b ≫ e₁ = SSet.const y)

/-- Lift a map together with a path satisfying the two endpoint equations. -/
noncomputable def fiberLift : Z ⟶ fiberOf f y e₀ e₁ where
  app k := ↾fun z ↦ ⟨(a.app k z, b.app k z),
    ConcreteCategory.congr_hom (NatTrans.congr_app h₀ k) z,
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ k) z⟩
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · exact a.naturality_apply θ z
    · exact b.naturality_apply θ z

@[simp]
theorem fiberLift_proj : fiberLift f y e₀ e₁ a b h₀ h₁ ≫ fiberProj f y e₀ e₁ = a := rfl

@[simp]
theorem fiberLift_path : fiberLift f y e₀ e₁ a b h₀ h₁ ≫ fiberPath f y e₀ e₁ = b := rfl

/-- The two projections determine a map into the mapping path fiber. -/
theorem fiberLift_unique (g : Z ⟶ fiberOf f y e₀ e₁)
    (ha : g ≫ fiberProj f y e₀ e₁ = a) (hb : g ≫ fiberPath f y e₀ e₁ = b) :
    g = fiberLift f y e₀ e₁ a b h₀ h₁ := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app ha k) z
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hb k) z

end HigherToposTheory.WielandTower
