module

public import HigherToposTheory.Chapter7.WielandCupAnnihilation
public import HigherToposTheory.Chapter7.WielandOneCupStep
public import HigherToposTheory.Chapter7.WielandUnaryGenerated

/-!
# Cup powers of the degree-one fundamental class

For HTT Warning 7.2.2.31, we keep track of a pointed representative of each
positive cup power so that we can compare it with other maps out of `EM 1`.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The degree-`k` cup power is generated and evaluates to one on every simplex
whose consecutive edges all have value one. -/
theorem one_power (k : ℕ) (hk : 0 < k) :
    ∃ (f : EM 1 ⟶ EM k) (hf : f.app _ (zeroVertex (ZMod 2) 1) = zeroVertex (ZMod 2) k),
      UnaryGenerated 1 k (pointRep _ f hf) ∧
      ∀ x : (EM 1) _⦋k⦌, (∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 1) →
        (f.app _ x).1.1 (𝟙 _) = 1 := by
  change 1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨𝟙 (EM 1), rfl, .fundamental, ?_⟩
    intro x h
    change x.1.1 (𝟙 _) = 1
    simpa only [SimplexCategory.mkOfSucc_eq_id] using h 0
  | succ k _ ih =>
    obtain ⟨f, hf, hgen, heval⟩ := ih
    have hc := cup_point _ f (𝟙 (EM 1)) hf rfl
    exact ⟨cupKCocycles f (𝟙 (EM 1)), hc,
      .cup f (𝟙 (EM 1)) hf rfl hc hgen .fundamental, one_cup_step f heval⟩

end HigherToposTheory.WielandTower
