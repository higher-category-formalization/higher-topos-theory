module

public import HigherToposTheory.Chapter7.WielandActualData

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ActualRange

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (t : ℕ) (M : UnstableModule)

local notation "C" => shiftedModule (pointedSquares y) t (pointedSquares_adem y)
local notation "D" => (fun j : Σ k, M.grade k => Sigma.fst j - t)

/-- Read the visible upper projections from the given pointed map and project
its relative nullhomotopy to each of these coordinates. -/
theorem exists_inputs (g : Y ⟶ gem D) (hg : g.app _ y = gemPoint D)
    (hn : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint D)))
    (L : M.Hom C)
    (hl : ∀ j : Σ k, M.grade k, ∀ h : t ≤ j.1,
      pointRep y (g ≫ gemProjection D j) (congrArg ((gemProjection D j).app _) hg) =
        (L.map j.1 j.2) h) :
    ∃ p, Projects t M p g ∧ Inputs f x y t M p L := by
  let p : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1)) := fun k a =>
    if e : t + 1 ≤ k then
      (g ≫ gemProjection D ⟨k, a⟩) ≫
        eqToHom (congrArg EM (show k - t = k - (t + 1) + 1 by omega))
    else emZero _
  have proj : Projects t M p g := fun _ _ e => dite_eq_left e
  have transport (j : Σ k, M.grade k) (m : ℕ) (e : j.1 - t = m) (h : t ≤ j.1) :
      let q := (g ≫ gemProjection D j) ≫ eqToHom (congrArg EM e)
      ∃ hq : q.app _ y = zeroVertex (ZMod 2) m,
        RelCylinder (.ofSimplex x) (f ≫ q) (emZero m) ∧
        pointRep y q hq = cast (congrArg (PointH y) e) (L.map j.1 j.2 h) := by
    subst m
    refine ⟨congrArg ((gemProjection D j).app _) hg, ?_, hl j h⟩
    have hj := hn.postcomp (gemProjection D j)
    rw [Category.assoc, SSet.const_comp] at hj
    exact hj
  have hp : ∀ k a, (p k a).app _ y = zeroVertex (ZMod 2) _ := by
    intro k a
    by_cases e : t + 1 ≤ k
    · rw [proj k a e]
      exact (transport ⟨k, a⟩ _ (by dsimp; omega) (by dsimp; omega)).choose
    · rw [show p k a = emZero _ from dite_eq_right e]
      rfl
  refine ⟨p, proj, hp, ?_⟩
  intro k a e
  have h := transport ⟨k, a⟩ (k - (t + 1) + 1) (by dsimp; omega) (by dsimp; omega)
  dsimp only at h
  rw [← proj k a e] at h
  exact h.choose_spec

end HigherToposTheory.WielandTower.ActualRange
