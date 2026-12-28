module

public import HigherToposTheory.Chapter7.WielandFreeCycleClosed
public import HigherToposTheory.Chapter7.WielandFreeCycleRealize
import HigherToposTheory.Chapter7.WielandFreeCycleExtend
import HigherToposTheory.Chapter7.WielandCycleDetectBoundary

/-!
# Finite cycles detect pointed classes on arbitrary small simplicial sets

The face columns of simplices lie in the space of functions on normalized
cochains. Vanishing on finite cycles makes evaluation well defined on the
span of these columns. A linear extension then gives a primitive.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeCycle

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- Vanishing on finite cycles suffices to construct a normalized primitive. -/
theorem primitive (f : X ⟶ EM (n + 1))
    (h : ∀ s : Finset (X _⦋n + 1⦌), CycleProduct.Closed s → ∑ i ∈ s, emEval f i = 0) :
    ∃ c : X ⟶ cochains (ZMod 2) n, f = c ≫ coboundaryToCocycles _ _ := by
  obtain ⟨L, hL⟩ := extend (column (X := X) (n := n)) (emEval f)
    (fun s hs => h s ((closed_iff s).mpr hs))
  obtain ⟨c, hc⟩ := realize (X := X) (n := n) L
  exact ⟨c, emEval_ext (fun i => (hL i).symm.trans (hc i).symm)⟩

/-- A nonzero pointed class in positive degree pairs to one with a finite cycle. -/
theorem detect (f : X ⟶ EM (n + 1)) (hf : f.app _ x = zeroVertex (ZMod 2) (n + 1))
    (hne : pointRep x f hf ≠ 0) :
    ∃ s : Finset (X _⦋n + 1⦌), CycleProduct.Closed s ∧ ∑ i ∈ s, emEval f i = 1 := by
  by_contra h
  apply hne
  obtain ⟨c, rfl⟩ := primitive f (fun s hs => by
    have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (binary _).resolve_right (fun e => h ⟨s, hs, e⟩))
  exact CycleDetect.boundary_zero x c hf

end HigherToposTheory.WielandTower.FreeCycle
