module

public import HigherToposTheory.Chapter7.WielandDesuspensionRead
public import HigherToposTheory.Chapter7.WielandRelativeLoopPull
public import HigherToposTheory.Chapter7.WielandRelativeReflection

/-!
# Reading a desuspension on a family fixed along a subcomplex

The first loop comparison for a mapping fiber involves a family on a
cylinder. Its entire boundary must stay fixed when we remove the second
loop parameter. In degree zero there is no second parameter to remove.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X Z : SSet.{0}} {x : X _⦋0⦌}

/-- A prescribed relative representative one degree lower. At the truncated
degree only the zero representative is admissible. -/
def RelativeDescent (A : Z.Subcomplex) :
    (m : ℕ) → (Z ⊗ Δ[1] ⟶ EM m) → (Z ⟶ EM (m - 1)) → Prop
  | 0, _, b => b = emZero 0
  | _ + 1, K, b => RelCylinder (relativeSides A) K (loopCoboundary b)

/-- Pull the chosen desuspension back to any family constant on `A`.
The comparison of its loops determines the relative class of the pullback. -/
theorem Desuspends.readRelative {m : ℕ} {H : X ⊗ Δ[1] ⟶ EM m} {c : X ⟶ EM (m - 1)}
    (h : Desuspends x m H c) (hc : c.app _ x = zeroVertex (ZMod 2) (m - 1))
    (A : Z.Subcomplex) (a : Z ⟶ X) (ha : A.ι ≫ a = SSet.const x)
    (b : Z ⟶ EM (m - 1)) (hb : A.ι ≫ b = emZero (m - 1))
    (hk : RelativeDescent A m (a ▷ Δ[1] ≫ H) b) :
    RelCylinder A (a ≫ c) b := by
  cases m with
  | zero =>
    change c = emZero 0 at h
    change b = emZero 0 at hk
    rw [h, hk, comp_emZero]
    exact .refl _ _
  | succ n =>
    change RelCylinder (loopSides x) H (loopCoboundary c) at h
    change RelCylinder (relativeSides A) _ (loopCoboundary b) at hk
    have he := h.precomp_relativeSides a ha
    rw [comp_loopCoboundary] at he
    refine relCylinder_of_relative_loopCoboundary A (a ≫ c) b ?_ hb (he.symm_trans_kan hk)
    rw [← Category.assoc, ha, SSet.const_comp, hc]
    rfl

end HigherToposTheory.WielandTower
