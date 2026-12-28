module

public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic

/-!
# Relative interpolation of normalized cochains

Two cochain lifts of a loop that coincide on its sides can be compared
by a homotopy fixed on those sides.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Interpolate between cochains agreeing on a subcomplex by reading the time
at the first vertex of each test simplex. -/
theorem relCylinder_cochains {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex)
    (f g : X ⟶ cochains (ZMod 2) m) (h : A.ι ≫ f = A.ι ≫ g) :
    RelCylinder A f g := by
  let H : X ⊗ Δ[1] ⟶ cochains (ZMod 2) m :=
    { app := fun k ↦ TypeCat.ofHom fun y ↦
        ⟨fun α ↦ if stdSimplex.asOrderHom y.2 (α.toOrderHom 0) = 1 then
          (g.app k y.1).val α else (f.app k y.1).val α, by
          intro α hα
          simp [(g.app k y.1).property α hα, (f.app k y.1).property α hα]⟩
      naturality := by
        intro k l θ
        apply ConcreteCategory.hom_ext
        intro y
        apply Subtype.ext
        funext α
        change (if _ then (g.app l (X.map θ y.1)).val α else
          (f.app l (X.map θ y.1)).val α) = _
        rw [g.naturality_apply, f.naturality_apply]
        rfl }
  refine ⟨H, rfl, rfl, ?_⟩
  ext k y
  apply Subtype.ext
  funext α
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h k) y.1
  change f.app k (A.ι.app k y.1) = g.app k (A.ι.app k y.1) at e
  change (if _ then (g.app k (A.ι.app k y.1)).val α else
    (f.app k (A.ι.app k y.1)).val α) = (f.app k (A.ι.app k y.1)).val α
  rw [← e, ite_self]

end HigherToposTheory.WielandTower
