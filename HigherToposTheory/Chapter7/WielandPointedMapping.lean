module

public import HigherToposTheory.Chapter4.PointedCompactOpenComparison
public import HigherToposTheory.Chapter7.WielandSingularHomotopyQuotient
public import HigherToposTheory.Chapter7.WielandCircleRealization

import all HigherToposTheory.Chapter4.PointedCompactOpenComparison
import all HigherToposTheory.Chapter7.WielandCircleRealization
import all HigherToposTheory.Chapter1.RealizedAdditiveCircle

/-!
# The pointed mapping spaces in the Wieland example

For each actual finite deck group, the pointed simplicial mapping space at
the unique vertex of its classifying nerve is the singular complex of the
based compact-open mapping space on its realization. For the one-edge
simplicial circle the realized basepoint is the zero of each period circle.
These are comparisons of mapping spaces for HTT Warning 7.2.2.31, independent
of the contractibility assertion in the Sullivan theorem.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PointedCompactOpen
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

set_option backward.isDefEq.respectTransparency false

local instance : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

variable (p : ℕ) (K : CompactlyGeneratedWeakHausdorff.{0})

section Deck

variable {m n : ℕ} (h : n ≤ m)

/-- The distinguished vertex of the nerve of the actual finite deck group. -/
def deckClassifyingVertex : (nerve (SingleObj (singularCoverGroup p h))) _⦋0⦌ :=
  nerveVertex (SingleObj.star (singularCoverGroup p h))

/-- The pointed mapping space for the classifying nerve of the kernel
of the actual period projection, at a specified target point. -/
def deckBasedMappingIso (y : cgForgetToTop.obj K) :
    TopCat.toSSet.obj (basedMaps (PointedCompactOpen.realizedVertex _ (deckClassifyingVertex p h)) y) ≅
      pointedMappingFiber _ K (deckClassifyingVertex p h) y :=
  basedMappingIso _ K (deckClassifyingVertex p h) y

/-- The topological weak contractibility test for based maps out of the
realized finite classifying space is precisely the native simplicial test. -/
theorem deckPointedMappingFiber_weaklyContractible_iff (y : cgForgetToTop.obj K) :
    IsWeaklyContractible (pointedMappingFiber _ K (deckClassifyingVertex p h) y) ↔
      IsWeakHomotopyEquivalence
        (TopCat.const (X := basedMaps (PointedCompactOpen.realizedVertex _ (deckClassifyingVertex p h)) y)
          (Y := TopCat.of PUnit.{1}) PUnit.unit).hom :=
  pointedMappingFiber_weaklyContractible_iff _ K (deckClassifyingVertex p h) y

end Deck

variable [Fact p.Prime]

/-- The simplicial circle's basepoint is represented by the left endpoint. -/
def circleBaseVertex : simplicialCircle _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ simplicialCircle_edge)

/-- The actual period-scaled realization sends that vertex to zero. -/
theorem wielandCircleRealizationIso_basepoint (n : ℕ) :
    (wielandCircleRealizationIso p n).hom (PointedCompactOpen.realizedVertex simplicialCircle circleBaseVertex) =
      (0 : wielandCircle p n) := by
  unfold PointedCompactOpen.realizedVertex circleBaseVertex
  rw [Equiv.symm_apply_apply, Functor.map_comp]
  let t := toTop.map (stdSimplex.δ (1 : Fin 2)) (default : toTop.obj (Δ[0] : SSet.{0}))
  change (realizedAdditiveCircleIso ((p : ℝ) ^ n) (wielandCircle_period_pos n)).hom
    (toTop.map simplicialCircle_edge t) = _
  have ht : realizedCircleIntervalChart t = ⟨0, by norm_num⟩ :=
    realizedCircleIntervalChart_endpoint_one _
  rw [← realizedCircleIntervalChart.symm_apply_apply t, realizedAdditiveCircleIso_hom_edge_apply, ht]
  simp

/-- The strict pointed mapping space of the one-edge simplicial circle is
the singular complex of the based loop space of each original period circle. -/
def periodBasedMappingIso (n : ℕ) (y : cgForgetToTop.obj K) :
    TopCat.toSSet.obj (basedMaps (X := (wielandCircleFunctor p).obj ⟨n⟩) (0 : wielandCircle p n) y) ≅
      pointedMappingFiber simplicialCircle K circleBaseVertex y := by
  rw [← wielandCircleRealizationIso_basepoint p n]
  exact basedMappingIsoOfRealization _ K (wielandCircleRealizationIso p n) circleBaseVertex y

/-- The pointed circle test uses the compact-open based loops in the
original period circle itself. -/
theorem periodPointedMappingFiber_weaklyContractible_iff (n : ℕ) (y : cgForgetToTop.obj K) :
    IsWeaklyContractible (pointedMappingFiber simplicialCircle K circleBaseVertex y) ↔
      IsWeakHomotopyEquivalence
        (TopCat.const (X := basedMaps (X := (wielandCircleFunctor p).obj ⟨n⟩)
          (0 : wielandCircle p n) y) (Y := TopCat.of PUnit.{1}) PUnit.unit).hom :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences.of_isIso (periodBasedMappingIso p K n y).hom)).symm.trans
      (singular_weaklyContractible_iff _)

end HigherToposTheory.WielandProfiniteSite
