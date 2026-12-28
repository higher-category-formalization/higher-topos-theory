module

public import HigherToposTheory.Chapter7.WielandGEM
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Maps and relative homotopies into Wieland's Eilenberg–MacLane products

The product has arbitrary generator degrees, including degree zero.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {ι : Type} (d : ι → ℕ)

/-- A map to the product is a family of maps to its individual cocycle complexes. -/
noncomputable def gemHomEquiv (X : SSet.{0}) :
    (X ⟶ gem d) ≃ (∀ i, X ⟶ (cocycles (ZMod 2) (d i) : SSet.{0})) where
  toFun f i := f ≫ gemProjection d i
  invFun := gemLift d
  left_inv _ := rfl
  right_inv f := funext (gemLift_projection d f)

/-- A cylinder stationary on `A` exists precisely when one exists in each factor. -/
theorem relCylinder_gem_iff {X : SSet.{0}} (A : X.Subcomplex) (f g : X ⟶ gem d) :
    RelCylinder A f g ↔ ∀ i, RelCylinder A (f ≫ gemProjection d i) (g ≫ gemProjection d i) := by
  refine ⟨fun h i ↦ h.postcomp (gemProjection d i), fun h ↦ ?_⟩
  choose H h₀ h₁ hA using h
  refine ⟨gemLift d H, (gemHomEquiv d _).injective ?_, (gemHomEquiv d _).injective ?_,
    (gemHomEquiv d _).injective ?_⟩
  · exact funext h₀
  · exact funext h₁
  · exact funext hA

end HigherToposTheory.WielandTower
