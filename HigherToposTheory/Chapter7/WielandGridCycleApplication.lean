module

public import HigherToposTheory.Chapter7.WielandGridCyclePaired
public import HigherToposTheory.Chapter7.WielandGridCycleFixed
public import HigherToposTheory.Chapter7.WielandGridCycleDelta
public import HigherToposTheory.Chapter7.WielandGridCycleVanish
public import HigherToposTheory.Chapter7.WielandGridCycleDegenerate
public import HigherToposTheory.Chapter7.WielandGridCycleForward
public import HigherToposTheory.Chapter7.WielandGridCycleReverse
public import HigherToposTheory.Chapter7.WielandGridCycleUnequal
public import HigherToposTheory.Chapter7.WielandCycleLinear
import HigherToposTheory.Chapter7.WielandBoundaryPair
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import Mathlib.Data.Fintype.BigOperators

/-!
# The shuffle cycle of two spherical simplices

On a product of two positive-dimensional simplices, the projections to
the axes are degenerate. Thus removing the axis restrictions of a cochain
does not change its coboundary on any shuffle. This handles degree one,
where an unpaired face itself need not be degenerate.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} {p q : ℕ} {x : X _⦋0⦌} {y : Y _⦋0⦌}
  {u : X _⦋p + 1⦌} {v : Y _⦋q + 1⦌}

local notation "m" => p + 1 + q
local notation "G" => Grid (p + 1) (q + 1)

/-- The sum over all shuffles annihilates coboundaries. -/
theorem cycle (hu : Sphere x u) (hv : Sphere y v) (c : C (X ⊗ Y) m) :
    ∑ a : G, emEval (c ≫ coboundaryToCocycles (ZMod 2) m)
      (shuffle (p := p + 1) (q := q + 1) u v a) = 0 := by
  let d := red (U x Y) (V X y) c
  have eq (a : G) : de d (shuffle (p := p + 1) (q := q + 1) u v a) =
      de c (shuffle (p := p + 1) (q := q + 1) u v a) := by
    obtain ⟨ha, hb, hab⟩ := axes_zero x y u v a (c ≫ coboundaryToCocycles (ZMod 2) m)
    unfold d
    rw [de_red]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (rfl : de c (shuffle (p := p + 1) (q := q + 1) u v a) = _) ha) hb) hab).trans
        (by simp)
  let term := fun t : G × Fin (m + 2) =>
    (d.app _ ((X ⊗ Y).δ t.2 (shuffle (p := p + 1) (q := q + 1) u v t.1))).1 (𝟙 _)
  let τ := fun t : G × Fin (m + 2) => (flip t.1 t.2, t.2)
  have h : ∑ t, term t = 0 := by
    apply boundary_pair term τ
    · rintro ⟨a, i⟩
      exact Prod.ext (twice a i) rfl
    · rintro ⟨a, i⟩
      have e := paired (p := p + 1) (q := q + 1) u v a i m (SimplexCategory.δ i)
        (fun j => Fin.succAbove_ne i j)
      exact congrArg (fun w => (d.app _ w).1 (𝟙 _)) e
    · rintro ⟨a, i⟩ ht
      exact red_zero _ _ (commute x y) c _
        (on_axis hu hv a i (congrArg Prod.fst ht) m (SimplexCategory.δ i)
          (fun j => Fin.succAbove_ne i j))
  change ∑ a : G, de c (shuffle (p := p + 1) (q := q + 1) u v a) = 0
  simp_rw [← eq]
  simp only [de, boundary_evaluation]
  rw [Fintype.sum_prod_type] at h
  exact h

/-- A pointed linear detector with the shuffle evaluation formula. -/
theorem detector (hu : Sphere x u) (hv : Sphere y v) (w : (X ⊗ Y) _⦋0⦌) :
    ∃ L : PointH w (m + 1) →ₗ[ZMod 2] ZMod 2,
      ∀ (f : X ⊗ Y ⟶ EM (m + 1)) (hf : f.app _ w = zeroVertex (ZMod 2) (m + 1)),
        L (pointRep w f hf) = ∑ a : G, emEval f (shuffle (p := p + 1) (q := q + 1) u v a) :=
  exists_cycle_linear w (shuffle (p := p + 1) (q := q + 1) u v) (cycle hu hv)

end HigherToposTheory.WielandTower.GridCycle
