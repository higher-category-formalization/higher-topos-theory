module

public import HigherToposTheory.Chapter7.WielandCycleDetectRepresent
public import HigherToposTheory.Chapter7.WielandCycleDetectSeparate
public import HigherToposTheory.Chapter7.WielandCycleDetectBoundary
public import HigherToposTheory.Chapter7.WielandCycleLinear

/-!
# Finite cycles detect positive-degree pointed cohomology

A linear functional on pointed classes extends to simplex coordinates.
The coordinates with coefficient one form a cycle, since the original
functional vanishes on coboundaries. Only the degree under test needs
finitely many simplices.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleDetect

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ} [Finite (X _⦋n + 1⦌)]

/-- The same finite cycle evaluates all representatives of the corresponding classes. -/
theorem by_cycle (L : PointH x (n + 1) →ₗ[ZMod 2] ZMod 2) :
    ∃ t : Finset (X _⦋n + 1⦌),
      (∀ c : X ⟶ cochains (ZMod 2) n,
        ∑ i ∈ t, emEval (c ≫ coboundaryToCocycles (ZMod 2) n) i = 0) ∧
      ∀ (f : X ⟶ EM (n + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (n + 1)),
        L (pointRep x f hf) = ∑ i ∈ t, emEval f i := by
  obtain ⟨t, ht⟩ := represent L
  refine ⟨t, fun c => ?_, ht⟩
  have := subsingleton_cocycles_obj (A := ZMod 2) (show 0 < n + 1 by omega)
  have h : (c ≫ coboundaryToCocycles (ZMod 2) n).app _ x = zeroVertex (ZMod 2) (n + 1) :=
    Subsingleton.elim _ _
  rw [← ht _ h, boundary_zero x c h, map_zero]

/-- A nonzero class pairs to one with some finite cycle. -/
theorem detect (f : X ⟶ EM (n + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (n + 1))
    (hne : pointRep x f hf ≠ 0) :
    ∃ t : Finset (X _⦋n + 1⦌),
      (∀ c : X ⟶ cochains (ZMod 2) n,
        ∑ i ∈ t, emEval (c ≫ coboundaryToCocycles (ZMod 2) n) i = 0) ∧
      ∑ i ∈ t, emEval f i = 1 := by
  obtain ⟨L, hL⟩ := separate _ hne
  obtain ⟨t, ht, he⟩ := by_cycle L
  exact ⟨t, ht, (he f hf).symm.trans hL⟩

end HigherToposTheory.WielandTower.CycleDetect
