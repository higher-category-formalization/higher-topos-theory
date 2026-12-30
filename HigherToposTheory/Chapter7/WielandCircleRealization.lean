module

public import HigherToposTheory.Chapter1.RealizedAdditiveCircle
public import HigherToposTheory.Chapter7.WielandCircleDiagram

/-!
# Realization and singular evaluation of the Wieland circles

The actual positive-period circles of HTT Warning 7.2.2.31 are realizations of
the one-edge simplicial circle; their actual singular evaluation maps are
continuous homotopy equivalences. This is an input for comparing the native
loop spaces with internal simplicial mapping spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime]

/-- Every circle in the original diagram is a geometric realization. -/
def wielandCircleRealizationIso (n : ℕ) : toTop.obj simplicialCircle ≅ (wielandCircleFunctor p).obj ⟨n⟩ :=
  realizedAdditiveCircleIso ((p : ℝ) ^ n) (wielandCircle_period_pos n)

/-- The genuine singular evaluation on each original circle is a continuous
homotopy equivalence. -/
def wielandCircleSingularCounitHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (toTop.obj (TopCat.toSSet.obj ((wielandCircleFunctor p).obj ⟨n⟩)))
      ((wielandCircleFunctor p).obj ⟨n⟩) :=
  singularCounitHomotopyEquivOfRealization (wielandCircleRealizationIso p n)

/-- Its forward map is the actual native singular evaluation counit. -/
theorem wielandCircleSingularCounitHomotopyEquiv_toFun (n : ℕ) :
    (wielandCircleSingularCounitHomotopyEquiv p n).toFun =
      (sSetTopAdj.counit.app ((wielandCircleFunctor p).obj ⟨n⟩)).hom :=
  singularCounitHomotopyEquivOfRealization_toFun (wielandCircleRealizationIso p n)

end HigherToposTheory.WielandProfiniteSite
