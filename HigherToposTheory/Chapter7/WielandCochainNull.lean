module

public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Relative nullhomotopies of normalized cochains

For the Wieland tower, a primitive vanishing on a subcomplex must contract relative
to that subcomplex before applying the coboundary map.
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

/-- A cochain vanishing on a subcomplex admits a homotopy from zero fixed there.
On each test simplex, retain the cochain exactly when its first vertex has time one.
Monotonicity then forces time one on the entire test simplex. -/
theorem relCylinder_coZero {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex)
    (u : X ⟶ cochains (ZMod 2) m) (hu : A.ι ≫ u = coZero m) :
    RelCylinder A (coZero m) u := by
  let H : X ⊗ Δ[1] ⟶ cochains (ZMod 2) m :=
    { app := fun k ↦ TypeCat.ofHom fun y ↦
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
        rfl }
  refine ⟨H, rfl, rfl, ?_⟩
  ext k y
  apply Subtype.ext
  funext α
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hu k) y.1
  change u.app k (A.ι.app k y.1) = _ at h
  change (if _ then (u.app k (A.ι.app k y.1)).val α else 0) = 0
  rw [h]
  exact ite_self _

end HigherToposTheory.WielandTower
