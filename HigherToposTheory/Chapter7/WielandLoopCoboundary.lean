module

public import HigherToposTheory.Chapter7.WielandCochainPath
public import HigherToposTheory.Chapter7.WielandEndpointCycle
public import HigherToposTheory.Chapter7.WielandLoopSides

/-!
# Pointed loops from normalized cocycles

For the Wieland tower, taking the coboundary of a path from zero to a
cocycle gives a loop in the next degree.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

/-- The cylinder obtained by taking the coboundary along the cochain path to `c`. -/
def loopCoboundary (c : X ⟶ EM m) : X ⊗ Δ[1] ⟶ EM (m + 1) :=
  coPath (c ≫ (cocycles (ZMod 2) m).ι) ≫ coboundaryToCocycles (ZMod 2) m

/-- The zero cocycle gives the constant loop, including in degree zero. -/
@[simp]
theorem loopCoboundary_emZero (m : ℕ) :
    loopCoboundary (emZero (X := X) m) = emZero (m + 1) := by
  change coPath (coZero m) ≫ _ = _
  rw [coPath_coZero, coZero_comp_coboundary]

/-- Both ends are zero by closedness, and the path over the basepoint stays zero. -/
theorem isLoopAt_loopCoboundary (x : X _⦋0⦌) (c : X ⟶ EM m)
    (hc : c.app _ x = zeroVertex (ZMod 2) m) :
    IsLoopAt x (zeroVertex (ZMod 2) (m + 1)) (loopCoboundary c) := by
  unfold loopCoboundary
  refine ⟨?_, ?_, ?_⟩
  · rw [ι₀_coPath_assoc, coZero_comp_coboundary]
    rfl
  · rw [ι₁_coPath_assoc, Category.assoc, cocycles_ι_coboundary, comp_emZero]
    rfl
  · let I := (Δ[1] : SSet.{0})
    have h := coPath_stationary (SSet.const (X := I) x)
      (c ≫ (cocycles (ZMod 2) m).ι) (by
        rw [← Category.assoc, SSet.const_comp, hc]
        rfl)
    -- Pull back along the diagonal to trace just the path over x.
    have h' := congrArg (fun u ↦ lift (𝟙 I) (𝟙 I) ≫ u ≫ coboundaryToCocycles (ZMod 2) m) h
    rw [coZero_comp_coboundary, comp_emZero] at h'
    exact h'

end HigherToposTheory.WielandTower
