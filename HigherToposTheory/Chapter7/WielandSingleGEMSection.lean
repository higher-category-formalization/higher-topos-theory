module

public import HigherToposTheory.Chapter7.WielandFiniteGEMData

/-!
# The unique coordinate of a Wieland product

For the finite product test in HTT Warning 7.2.2.31, projection from a
singleton product recovers the whole tuple by a pointed map.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open FiniteGEM SeedKernel SeedCup GEMBasis StartTower JointTower SimplicialEilenbergMacLane

/-- On a singleton product, the chosen coordinate determines every simplex. -/
theorem proj_retract {ι : Type} [Subsingleton ι] (e : ι → ℕ) (i : ι) :
    ∃ s : PMap (zeroVertex (ZMod 2) (e i)) (gemPoint e), (proj e i).map ≫ s.map = 𝟙 _ := by
  let q : ∀ j, (cocycles (ZMod 2) (e i) : SSet.{0}) ⟶
      (cocycles (ZMod 2) (e j) : SSet.{0}) := fun j ↦ Subsingleton.elim i j ▸ 𝟙 _
  refine ⟨RelativeMorphism.ofSimplex₀ (gemLift e q) _ _ ?_, ?_⟩
  · funext j
    cases Subsingleton.elim i j
    rfl
  · refine Fan.IsLimit.hom_ext (gemIsLimit e) _ _ fun j ↦ ?_
    cases Subsingleton.elim i j
    rfl

end HigherToposTheory.WielandTower.SingleGEM
