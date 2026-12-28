module

public import HigherToposTheory.Chapter7.WielandRelativeBoundaryLift
public import HigherToposTheory.Chapter7.WielandRelativeSides

/-!
# Cochain paths fixed on a subcomplex

For the loop comparison in HTT Warning 7.2.2.31, transporting a primitive
must preserve both endpoints and the whole cylinder over the fixed subcomplex.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Lift the loop of `b` by a cochain path from zero to `a` that stays zero over `A`. -/
theorem exists_coPath_lift_subcomplex {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex) (a b : X ⟶ EM m)
    (ha : A.ι ≫ a = emZero m)
    (h : RelCylinder (relativeSides A) (loopCoboundary a) (loopCoboundary b)) :
    ∃ v : X ⊗ Δ[1] ⟶ cochains (ZMod 2) m,
      v ≫ coboundaryToCocycles (ZMod 2) m = loopCoboundary b ∧
      ι₀ ≫ v = coZero m ∧ ι₁ ≫ v = a ≫ (cocycles (ZMod 2) m).ι ∧
      (A.ι ▷ (Δ[1] : SSet.{0})) ≫ v = coZero m := by
  obtain ⟨v, hv, hs⟩ := exists_boundary_lift_rel (relativeSides A)
    (coPath (a ≫ (cocycles (ZMod 2) m).ι)) (loopCoboundary b) h
  obtain ⟨h₀, h₁, hA⟩ := (relativeSides_eq_iff A _ _).mp hs
  refine ⟨v, hv, h₀.trans (ι₀_coPath _), h₁.trans (ι₁_coPath _),
    hA.trans (coPath_stationary A.ι _ ?_)⟩
  rw [← Category.assoc, ha]
  rfl

end HigherToposTheory.WielandTower
