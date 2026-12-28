module

public import HigherToposTheory.Chapter7.WielandExchangeGroup
public import HigherToposTheory.Chapter7.WielandExchangeShuffle
public import HigherToposTheory.Chapter7.WielandWalkStep

/-!
# A distinguished word in each alternating shuffle

Every translated homogeneous simplex has a preferred starting point
after dividing by its first vertex. Among the walks with a fixed number
of horizontal steps we distinguish the one taking those steps first.
-/

@[expose] public section
open CategoryTheory SSet CategoryTheory.Limits
namespace HigherToposTheory.WielandTower.ShuffleBasis
open Exchange
noncomputable section

abbrev Tuple (n : ℕ) := Fin (n+1) → Exchange.S

variable {n : ℕ}

/-- Nondegenerate homogeneous tuples change at each step. -/
def Reduced (x : Tuple n) : Prop := ∀ i : Fin n, x i.castSucc ≠ x i.succ

abbrev Based (n : ℕ) := {x : Tuple n // x 0 = 1 ∧ Reduced x}

/-- The homogeneous generator of a tuple. -/
def gen (x : Tuple n) : Chain n :=
  (E Exchange.S).ιNormalizedChainComplex (Codiscrete.equivFun.symm x)

/-- Simultaneous left multiplication. -/
def move (g : Exchange.S) (x : Tuple n) : Tuple n := fun i => g * x i

/-- The tuple obtained by embedding the two alternating directions. -/
def word (A : Finset (Fin n)) : Tuple n := embed ∘ Walk.path A 0

/-- The horizontal positions of the distinguished word. -/
def initial (p : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < p.val)

/-- Complementary representatives avoid the distinguished words. -/
abbrev Other (n : ℕ) := {x : Based n // ∀ p : Fin (n+1), x.val ≠ word (initial p)}

/-- The cofan with one translated copy of each new generator. -/
def adapted (n : ℕ) (J : Type) (u : J → Chain n) :
    Cofan (fun _ : Exchange.S × (Fin (n+1) ⊕ J) => R) :=
  Cofan.mk (C.X n) fun z =>
    Sum.elim (fun p : Fin (n+1) => image n p.val) u z.2 ≫ (N (L z.1)).f n

end
end HigherToposTheory.WielandTower.ShuffleBasis
