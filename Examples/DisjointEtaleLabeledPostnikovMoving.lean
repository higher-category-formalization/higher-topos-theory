module

public import Examples.DisjointEtaleChartPostnikovMoving
public import HigherToposTheory.Chapter7.DisjointEtaleLabeledShape

/-! Use the leg-compatible comparison in the original moving chart consumer. -/

public noncomputable section

open Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

/-- The checked split readback and both original augmentation and radial legs
are transported at both vertices of the actual moving scheme-swap test by the
comparison with the leg-specified coproduct factor. -/
theorem exists_chartLabeledPostnikov_moving (L : Type u) [Field L] [IsSepClosed L]
    (a : ChartGeneratedStrict (twoFields L)) (i : Two.{u})
    (x : ((originalSummandDiagram (twoFields L) i).obj a.obj).obj (op ⦋0⦌)) :
    ChartPostnikovMovingSquare L a (chartLabeledPostnikovIsoDiscrete (twoFields L)) :=
  exists_chartSelectedPostnikov_moving L a i x (chartLabeledPostnikovIsoDiscrete (twoFields L))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
