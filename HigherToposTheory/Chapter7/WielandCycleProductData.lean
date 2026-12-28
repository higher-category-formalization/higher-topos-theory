module

public import HigherToposTheory.Chapter7.WielandGridCycleData
public import HigherToposTheory.Chapter7.WielandGridNormalApplication
public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Evaluating cocycles on products of finite mod-two cycles

Each simplex in a cycle carries coefficient one. In the product, we sum
over all shuffles of each pair, retaining multiplicities modulo two.
-/

public section
noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open SimplicialEilenbergMacLane GridPath GridCycle

variable {X Y : SSet.{0}} {p q : ℕ}

/-- A finite sum of positive-dimensional simplices annihilates every coboundary. -/
@[expose] def Closed (s : Finset (X _⦋p + 1⦌)) : Prop :=
  ∀ c : X ⟶ cochains (ZMod 2) p, ∑ u ∈ s, emEval (c ≫ coboundaryToCocycles (ZMod 2) p) u = 0

/-- Evaluate a cocycle on the shuffle product of two finite sums of simplices. -/
@[expose] def total (s : Finset (X _⦋p⦌)) (t : Finset (Y _⦋q⦌))
    (f : X ⊗ Y ⟶ EM (p + q)) : ZMod 2 :=
  ∑ u ∈ s, ∑ v ∈ t, ∑ a : Grid p q, emEval f (shuffle (p := p) (q := q) u v a)

end HigherToposTheory.WielandTower.CycleProduct
