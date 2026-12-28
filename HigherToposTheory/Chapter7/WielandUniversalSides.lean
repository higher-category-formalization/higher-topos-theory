module

public import HigherToposTheory.Chapter7.WielandUniversalPrimitive

/-!
# Comparing cochain paths on the sides of the loop cylinder

The universal primitive carries the path to the universal cocycle to a path
with the same fixed sides as the canonical path to its fiber restriction.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The two paths agree at both endpoints and along the zero vertex. -/
theorem UniversalPrimitive.path_sides {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}
    {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k} (h : UniversalPrimitive f u)
    (g : EM n ⟶ EM k) (he : g ≫ (cocycles (ZMod 2) k).ι = (cocycles (ZMod 2) n).ι ≫ u) :
    (loopSides (zeroVertex (ZMod 2) n)).ι ≫ coPath (cocycles (ZMod 2) n).ι ≫ u =
      (loopSides (zeroVertex (ZMod 2) n)).ι ≫ coPath (g ≫ (cocycles (ZMod 2) k).ι) := by
  have hz {X : SSet.{0}} : coZero (X := X) n ≫ u = coZero k :=
    congrArg (coZero (X := X) n ≫ ·) h.zero
  rw [he]
  refine (loopSides_eq_iff _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [ι₀_coPath_assoc, ι₀_coPath, hz]
  · rw [ι₁_coPath_assoc, ι₁_coPath]
  · let p : Δ[1] ⟶ EM n := SSet.const (zeroVertex (ZMod 2) n)
    have hp : p ≫ (cocycles (ZMod 2) n).ι = coZero n := rfl
    have hpu : p ≫ (cocycles (ZMod 2) n).ι ≫ u = coZero k := by
      rw [← Category.assoc, hp, hz]
    -- Restrict both stationary paths along the diagonal of the parameter square.
    exact congrArg (lift (𝟙 _) (𝟙 _) ≫ ·)
      ((coPath_stationary_assoc p _ hp u).trans (hz.trans (coPath_stationary p _ hpu).symm))

end HigherToposTheory.WielandTower
