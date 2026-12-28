module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Data.ZMod.Basic

/-!
# Two alternating directions in the normalized homogeneous bar complex

A subset of the step positions records the horizontal moves. Each move
toggles one of the coordinates of the Klein group.
-/

@[expose] public section
open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.Walk
noncomputable section

abbrev V := ZMod 2 × ZMod 2
abbrev R := ModuleCat.of (ZMod 2) (ZMod 2)
abbrev E := nerve (Codiscrete V)
abbrev B (n : ℕ) := R ⟶ (E.normalizedChainComplex R).X n

variable {n : ℕ}

/-- The generator represented by an ordered sequence of vertices. -/
def gen (x : Fin (n+1) → V) : B n :=
  E.ιNormalizedChainComplex (Codiscrete.equivFun.symm x)

/-- A horizontal or vertical move. -/
def step (A : Finset (Fin n)) (i : Fin n) : V :=
  if i ∈ A then (1,0) else (0,1)

/-- Successive vertices starting at `v`. -/
def path (A : Finset (Fin n)) (v : V) (j : Fin (n+1)) : V :=
  v + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), step A i

/-- The homogeneous shuffle of two alternating strings. -/
def shuffle (n p : ℕ) (v : V) : B n :=
  ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard p, gen (path A v)

end
end HigherToposTheory.WielandTower.Walk
