module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Paths of normalized cochains

The Wieland loop construction applies the coboundary to a path from zero
to a cocycle. Choosing the path naturally makes it stationary wherever
the cocycle restricts to zero.
-/

@[expose] public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The pointwise zero normalized cochain. -/
def coZero {X : SSet.{0}} (m : ℕ) : X ⟶ cochains (ZMod 2) m where
  app _ := TypeCat.ofHom fun _ ↦ ⟨fun _ ↦ 0, fun _ _ ↦ rfl⟩
  naturality _ _ _ := rfl

open MonoidalCategory CartesianMonoidalCategory

variable {X Y : SSet.{0}} {m : ℕ}

/-- Retain the cochain on a test simplex exactly when its first vertex has time one.
By monotonicity this means the whole test simplex has time one. -/
def coPath (u : X ⟶ cochains (ZMod 2) m) : X ⊗ Δ[1] ⟶ cochains (ZMod 2) m where
  app := fun k ↦ TypeCat.ofHom fun y ↦
    ⟨fun α ↦ if stdSimplex.asOrderHom y.2 (α.toOrderHom 0) = 1 then
      (u.app k y.1).val α else 0, by
      intro α hα
      simp [(u.app k y.1).property α hα]⟩
  naturality := by
    intro k l θ
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    funext α
    have h := ConcreteCategory.congr_hom (u.naturality θ) y.1
    change u.app l (X.map θ y.1) = _ at h
    change (if _ then (u.app l (X.map θ y.1)).val α else 0) = _
    rw [h]
    rfl

@[reassoc (attr := simp)]
theorem ι₀_coPath (u : X ⟶ cochains (ZMod 2) m) :
    ι₀ ≫ coPath u = coZero m := rfl

@[reassoc (attr := simp)]
theorem ι₁_coPath (u : X ⟶ cochains (ZMod 2) m) :
    ι₁ ≫ coPath u = u := rfl

@[simp]
theorem coPath_coZero (m : ℕ) :
    coPath (coZero (X := X) m) = coZero m := by
  ext k y
  apply Subtype.ext
  funext α
  exact ite_self _

@[reassoc]
theorem coPath_naturality (f : Y ⟶ X) (u : X ⟶ cochains (ZMod 2) m) :
    f ▷ Δ[1] ≫ coPath u = coPath (f ≫ u) := rfl

/-- The path is stationary along any map on which the primitive vanishes. -/
@[reassoc]
theorem coPath_stationary (f : Y ⟶ X) (u : X ⟶ cochains (ZMod 2) m)
    (h : f ≫ u = coZero m) : f ▷ Δ[1] ≫ coPath u = coZero m := by
  rw [coPath_naturality, h, coPath_coZero]

end HigherToposTheory.WielandTower
