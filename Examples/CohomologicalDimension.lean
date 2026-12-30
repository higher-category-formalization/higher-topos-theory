module

import HigherToposTheory.Chapter7.GrothendieckVanishing
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SpacesPointClasses
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Examples for the cohomological dimension

1. In the `∞`-topos of spaces, which has homotopy dimension `0`, the Eilenberg-MacLane object
   `B(ℤ/2)` of degree `1` has exactly one global section up to homotopy, although it is not final.
2. The bound `k > n` in the vanishing theorem cannot be replaced by `k ≥ n`. The discrete space with
   two points and a base point is an Eilenberg-MacLane object of degree `0` in spaces, and it has
   two global sections which are not homotopic.
3. Grothendieck's vanishing theorem for `Spec ℤ`, with the bound `1`.
4. For the spectrum of the ring `ℚ⟦X⟧` of power series the bound by the Krull dimension is not
   sharp: the Krull dimension is `1`, and the cohomological dimension is `≤ 0`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_one)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (spacesTopos)
open scoped Simplicial PowerSeries

namespace HigherToposTheory.Examples.CohomologicalDimension

noncomputable section

/-! ### Spaces -/

/-- The one-point space as an object of `spaces`. -/
abbrev one : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace

theorem hasHomotopyDimensionLE_one : HasHomotopyDimensionLE spaces.{0} one ((0 : ℕ) : WithBot ℕ) :=
  hasHomotopyDimensionLE_zero_spaces isFinal_onePointSpace

/-- `B(ℤ/2)` is not final, but it has only one global section up to homotopy. -/
example : ¬ IsFinal spaces.{0} xB2 ∧
    Nonempty (Unique (HomotopyCategory.mk one ⟶ HomotopyCategory.mk xB2)) := by
  refine ⟨not_isFinal_xB2, ?_⟩
  have h := spacesTopos.nonempty_unique_of_isEilenbergMacLaneObject isFinal_onePointSpace
    hasHomotopyDimensionLE_one (k := 1) (by decide) isEilenbergMacLaneObject_pointedB2
  rwa [pointedB2, arrowVertexOfEdge_endpoint_one] at h

/-- The space with two points, with the base point `false`, is an Eilenberg-MacLane object of degree
`0`. -/
theorem isEilenbergMacLaneObject_bool :
    IsEilenbergMacLaneObject 0 (arrowVertexOfEdge (spacesEdge inlBool)) := by
  have := spacesAmbient.quasicategory
  refine (isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).2 ⟨isFinal_pt,
    isTruncatedObject_ofKan_discreteKan Bool,
    (isNConnectiveObject_iff isFinal_pt (spacesEdge (toPt discBool))).2
      ((isNConnective_zero_iff _).2 (spacesAmbient.isEffectiveEpimorphism_of_comp (comp_eq inlBool)
        (isEffectiveEpimorphism_of_isIso _ ?_)))⟩
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-- In the degree `k = n = 0` the vanishing fails: the space with two points has two global sections
which are not homotopic. -/
theorem not_subsingleton_globalSection_bool :
    ¬ Subsingleton (HomotopyCategory.mk one ⟶ HomotopyCategory.mk xBool) := by
  intro h
  refine not_surjective_mapπ₀_inlBool fun c ↦ ?_
  obtain ⟨b, rfl⟩ := π₀.mk_surjective c
  obtain ⟨v⟩ : Nonempty (pt _⦋0⦌) := ⟨PUnit.unit⟩
  obtain ⟨e, he⟩ := exists_edge_onePointSpace xBool (inlBool.app (op ⦋0⦌) v)
  obtain ⟨e', he'⟩ := exists_edge_onePointSpace xBool b
  have := congrFun (mapπ₀_spacesHom_eq_of_homMk_eq (h.elim (homMk e) (homMk e')))
    (π₀.mk (X := onePointSpace.obj) PUnit.unit)
  exact ⟨π₀.mk v, ((congrArg π₀.mk he).symm.trans this).trans (congrArg π₀.mk he')⟩

/-! ### Spectra of rings -/

/-- Grothendieck's vanishing theorem for the spectrum of the integers. -/
example : ∃ t, IsFinal (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}) t ∧
    HasCohomologicalDimensionLE
      (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}) t (1 : ℕ) := by
  obtain ⟨⟨t, ht⟩, h⟩ := hasCohomologicalDimensionLE_sheavesOfSpace_of_noetherianSpace
    (PrimeSpectrum ℤ) (n := (1 : ℕ)) (by
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      have h : Ring.KrullDimLE 1 ℤ := inferInstance
      exact Ring.krullDimLE_iff.1 h)
  exact ⟨t, ht, h t ht⟩

/-- The spectrum of `ℚ⟦X⟧` has Krull dimension `1` and cohomological dimension `≤ 0`. -/
example : topologicalKrullDim (PrimeSpectrum ℚ⟦X⟧) = 1 ∧
    ∃ t, IsFinal (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧)) spaces.{0} : SSet.{1}) t ∧
      HasCohomologicalDimensionLE
        (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℚ⟦X⟧)) spaces.{0} : SSet.{1}) t 0 := by
  obtain ⟨-, ⟨t, ht⟩, h, -⟩ :=
    homotopyDimension_and_heytingDim_primeSpectrum_of_isDiscreteValuationRing ℚ⟦X⟧
  refine ⟨(PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
    (IsDiscreteValuationRing.ringKrullDim_eq_one _), t, ht, ?_⟩
  exact (isInfinityTopos_sheavesOfSpace _).hasCohomologicalDimensionLE ht (h t ht).1

end

end HigherToposTheory.Examples.CohomologicalDimension
