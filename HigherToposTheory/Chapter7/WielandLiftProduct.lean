module

public import HigherToposTheory.Chapter7.WielandLiftData

/-!
# Assembling the corrected coordinates on the mapping fiber

For HTT Warning 7.2.2.31, a realization supplies the coordinates in grades
at least `u + 1`. Below this cutoff the upper degree is already zero, so
relative descent forces the proposed lower representative to be zero.
-/

@[expose] public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LiftedStage

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "D" => (fun i : Σ k, M.grade k => Sigma.fst i - u)
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

private theorem truncated_action {m n : ℕ} (hm : m = 0) (hn : n = m - 1)
    (a : Y ⟶ EM m) :
    RelativeAction f x y hf m a (emZero n ≫ eqToHom (congrArg EM hn)) := by
  subst n
  subst m
  intro Z A l _ b _ hb
  change b = emZero 0 at hb
  rw [eqToHom_refl, Category.comp_id, comp_emZero, hb]
  exact .refl _ _

/-- Assemble a pointed product realizing the given module map on visible grades
and satisfying the relative action on every coordinate. -/
theorem Realized.product {g : Y ⟶ gem D} {G : M.Hom B}
    (H : Realized f x y hf M u g G) :
    ∃ q : F ⟶ gem E, ∃ hq : q.app _ v = gemPoint _,
      Reads M u v q hq ∧ ∀ i, RelativeAction f x y hf (D i) (g ≫ gemProjection D i)
        ((q ≫ gemProjection E i) ≫ eqToHom (congrArg EM (Nat.sub_sub i.1 u 1).symm)) := by
  have coord (i : Σ k, M.grade k) : ∃ c : F ⟶ EM (E i),
      ∃ hc : c.app _ v = zeroVertex (ZMod 2) _,
        RelativeAction f x y hf (D i) (g ≫ gemProjection D i)
          (c ≫ eqToHom (congrArg EM (Nat.sub_sub i.1 u 1).symm)) ∧
        ∀ h : u + 1 ≤ i.1, pointRep v c hc = G.map i.1 i.2 h := by
    by_cases h : u + 1 ≤ i.1
    · obtain ⟨c, hc, ha, hr⟩ := H i.1 i.2 h
      exact ⟨c, hc, ha, fun _ => hr⟩
    · exact ⟨emZero _, rfl, truncated_action f x y hf (Nat.sub_eq_zero_of_le (by omega))
        (Nat.sub_sub i.1 u 1).symm _, fun h' => (h h').elim⟩
  choose c hc ha hr using coord
  exact ⟨gemLift E c, funext hc, ⟨G, fun k a h => hr ⟨k, a⟩ h⟩, ha⟩

end HigherToposTheory.WielandTower.LiftedStage
