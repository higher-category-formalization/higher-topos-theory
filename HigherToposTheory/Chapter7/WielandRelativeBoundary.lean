module

public import HigherToposTheory.Chapter7.WielandCochainDelta
public import HigherToposTheory.Chapter7.WielandCochainNull
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Relative coboundaries in the Wieland tower

The positive-degree criterion identifies the lifts used for relative nullhomotopy
with normalized primitives that vanish on the given subcomplex.
-/

@[expose] public section

open CategoryTheory Simplicial SSet Opposite

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A relative boundary has a normalized primitive vanishing on the subcomplex.
In degree zero the only boundary is zero. -/
def IsRelBoundary {X : SSet.{0}} (A : X.Subcomplex) :
    (m : ℕ) → (X _⦋m⦌ → ZMod 2) → Prop
  | 0, f => ∀ x, f x = 0
  | m + 1, f => ∃ u : NC X m, (∀ x ∈ A.obj (op ⦋m⦌), u.val x = 0) ∧
      ∀ x, (ncDelta u).val x = f x

/-- A positive-degree cocycle is a relative boundary exactly when its representing
map lifts through the coboundary by a map that is zero on the subcomplex. -/
theorem isRelBoundary_iff_exists_lift {X : SSet.{0}} (A : X.Subcomplex) {m : ℕ}
    (g : X ⟶ EM (m + 1)) :
    IsRelBoundary A (m + 1) (fun x => (g.app _ x).val.val (𝟙 _)) ↔
      ∃ u : X ⟶ cochains (ZMod 2) m, A.ι ≫ u = coZero m ∧
        u ≫ coboundaryToCocycles (ZMod 2) m = g := by
  rw [IsRelBoundary, ← (ncEquiv X m).exists_congr_right]
  refine exists_congr fun u => and_congr ?_ ?_
  · rw [← (ncEquiv (A : SSet) m).injective.eq_iff]
    exact ⟨fun h => Subtype.ext (funext fun x => h x.val x.property),
      fun h x hx => congrArg (fun v : NC (A : SSet) m => v.val ⟨x, hx⟩) h⟩
  · rw [← cancel_mono (cocycles (ZMod 2) (m + 1)).ι,
      ← (ncEquiv X (m + 1)).injective.eq_iff]
    simp only [ncDelta, Equiv.symm_apply_apply]
    exact ⟨fun h => Subtype.ext (funext h),
      fun h x => congrArg (fun v : NC X (m + 1) => v.val x) h⟩

end HigherToposTheory.WielandTower
