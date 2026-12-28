module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandGEMBasisFree
public import HigherToposTheory.Chapter7.WielandSeedBasisLinear

/-!
# Realizing section values on a restricted product

For HTT Warning 7.2.2.31, retaining a spanning family in each degree
suffices to realize every value of the initial section by pullback.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GEMBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup SeedBasis

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- The pullback from the restricted product contains every section value. -/
theorem restriction_contains (D : Split E) (S : ∀ k, Set (PointH z k))
    (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤) (k : ℕ) (a : PointH z k) :
    D.value k a ∈ LinearMap.range (pointPullLinear (restrict E S) k) := by
  let v := (AddMonoidHom.mk' (D.value k) (value_add D k)).toZModLinearMap 2
  have hle : Submodule.span (ZMod 2) (S k) ≤
      (LinearMap.range (pointPullLinear (restrict E S) k)).comap v := by
    apply Submodule.span_le.mpr
    intro b hb
    let i : Subtype (keep S) := ⟨⟨k, fun _ => b⟩, hb⟩
    exact ⟨cls (deg S) i, (pull_cls E S i).trans (projection_value D i.val)⟩
  exact hle (Submodule.eq_top_iff'.mp (hs k) a)

end HigherToposTheory.WielandTower.GEMBasis
