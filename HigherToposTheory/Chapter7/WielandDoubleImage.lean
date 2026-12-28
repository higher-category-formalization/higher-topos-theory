module

public import HigherToposTheory.Chapter7.WielandCyclicLoopImage
public import HigherToposTheory.Chapter7.WielandDoubleCoefficient
public import HigherToposTheory.Chapter7.WielandSimultaneousAction

/-!
# Reading two successive loop coordinates on one attachment

An outgoing map on products can be tested before desuspension. A family
which gives the prescribed double loop then supplies a preimage of the
single loop under the attachment. The original connecting action is retained.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} {ι : Type}

/-- A family realizing the required coefficients after two loops. The
separate degree function allows the successor stage to keep its own indices. -/
def DoubleReads (y : Y _⦋0⦌) (d : ι → ℕ) (g : Y ⟶ gem d) (E : ι → ℕ)
    (b : PositiveTuple (fun i => E i - 1)) : Prop :=
  ∃ (u : B2 ⊗ Δ[1] ⟶ loopFiber y) (a : PositiveTuple (fun i => d i - 1 - 1)),
    (loopSides b2).ι ≫ u = SSet.const (loopPoint y) ∧
    (∀ i, (a i).val = (b i).val) ∧
    ∀ i, RelCylinder (relativeSides (loopSides b2))
      (u ▷ Δ[1] ≫ loopEval y ≫ g ≫ gemProjection d i) (doubleLoopCoordinate (d i) (a i))

/-- The relative comparison can replace the actual double representative
by any cylinder with the same fixed sides. -/
theorem relativeDescent_of_double {m : ℕ} {K : (B2 ⊗ Δ[1]) ⊗ Δ[1] ⟶ EM m}
    (a : {z : ZMod 2 // m - 1 - 1 = 0 → z = 0})
    (h : RelCylinder (relativeSides (loopSides b2)) K (doubleLoopCoordinate m a)) :
    RelativeDescent (loopSides b2) m K (cyclicLoopCoordinate (m - 1) a) := by
  cases m with
  | zero => exact doubleLoopCoordinate_descent 0 a
  | succ n => exact h

/-- One attachment works for all ordinary connecting classes and all
double families for which the outgoing comparison has been established. -/
theorem exists_double_image (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) (d : ι → ℕ) (g : Y ⟶ gem d) (hg : g.app _ y = gemPoint d)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint d)))
    {E : ι → ℕ} (hE : E = fun i => d i - 1) :
    ∃ (q : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ gem E)
      (hq : q.app _ (fiberPoint f x y hf) = gemPoint E),
      ConnectingAction f x y hf d g hg q hq ∧
      ∀ b : PositiveTuple (fun i => E i - 1), DoubleReads y d g E b →
        ∃ l : PClass b2 (loopPoint (fiberPoint f x y hf)),
          pushClass (loopMap q _ _ hq) (loopMap_point q _ _ hq) l = cyclicLoopClass E b := by
  subst E
  obtain ⟨q, hq, hq'⟩ := exists_relative_attachment f x y hf d g hg h
  refine ⟨q, hq, connectingAction_of_relativeAction f x y hf d g hg q hq hq', ?_⟩
  rintro b ⟨u, a, hu, hab, ha⟩
  have he : a = b := funext fun i => Subtype.ext (hab i)
  subst b
  apply cyclicLoopClass_mem_range _ _ q hq _ (loopFamily_inclusion_zero f x y hf u _ hu) a
  intro i
  exact hq' i _ u hu _ ((isLoopAt_iff _ _ _).mp (cyclicLoopCoordinate_loop _ (a i)))
    (relativeDescent_of_double (a i) (ha i))

end HigherToposTheory.WielandTower
