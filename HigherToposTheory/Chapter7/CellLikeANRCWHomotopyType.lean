module

public import HigherToposTheory.Chapter7.CellLikeANRMaps

import HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter7.CellLikeANRHaverProof
import HigherToposTheory.Chapter7.CellLikeANRSections
import HigherToposTheory.Chapter7.LocallyFiniteSimplicialComplexCW

/-!
# CW homotopy type of open subsets of locally compact ANRs

Open subsets are locally compact normed neighborhood retracts and the Sections nerve
dominates them by a locally finite simplicial complex. Its CW structure shows that singular
evaluation is a homotopy equivalence. Applying the two-target section test to the resulting
Kan models gives (1) ⇒ (2) of [HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800).
-/

public section

open CategoryTheory SSet Set Topology TopologicalSpace
open HigherToposTheory.CellLikeANRSections
open scoped Simplicial unitInterval

namespace HigherToposTheory

universe u

private theorem exists_singularCounitHomotopyEquiv_of_normedNeighborhoodRetract
    (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X]
    (hX : IsNormedNeighborhoodRetract X) :
    ∃ e : ContinuousMap.HomotopyEquiv |TopCat.toSSet.obj (TopCat.of X)| X,
      e.toFun = (sSetTopAdj.counit.app (TopCat.of X)).hom := by
  obtain ⟨N, hN, φ, ψ, H, h0, h1, _⟩ :=
    exists_locallyFiniteComplex_domination hX (𝒰 := fun _ ↦ Set.univ)
      (fun _ ↦ ⟨isOpen_univ, trivial⟩)
  let : CWComplex (Set.univ : Set (LocallyFiniteSimplicialComplexes.Realization N)) :=
    LocallyFiniteSimplicialComplexes.realizationCWComplex N hN
  let h : (ContinuousMap.id X).Homotopy (ψ.comp φ) :=
    ⟨H.comp .prodSwap, h0, h1⟩
  exact CWSpacesModelEquivalence.exists_singularCounitHomotopyEquiv_of_cwDomination
    (CWSpacesModelEquivalence.classicalCWComplex (LocallyFiniteSimplicialComplexes.Realization N))
    φ ψ ⟨h.symm⟩

/-- The ordinary singular evaluation on an open subset of a locally compact ANR is a
homotopy equivalence. -/
theorem exists_singularCounitHomotopyEquiv_of_openSubset_locallyCompact_anr
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X)
    (U : Opens X) :
    ∃ e : ContinuousMap.HomotopyEquiv |TopCat.toSSet.obj (TopCat.of U)| U,
      e.toFun = (sSetTopAdj.counit.app (TopCat.of U)).hom := by
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact exists_singularCounitHomotopyEquiv_of_normedNeighborhoodRetract U
    ((isNormedNeighborhoodRetract_of_locallyCompact_anr hX).openSubset U)

/-- Every open subset of a locally compact ANR is homotopy equivalent to the realization of a
Kan complex in the same universe. -/
theorem openSubset_hasKanRealization_of_locallyCompact_anr
    {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X)
    (U : Opens X) :
    ∃ (K : SSet.{u}) (_ : K.KanComplex), Nonempty (ContinuousMap.HomotopyEquiv U |K|) := by
  obtain ⟨e, _⟩ := exists_singularCounitHomotopyEquiv_of_openSubset_locallyCompact_anr hX U
  exact ⟨TopCat.toSSet.obj (TopCat.of U), singularSet_kanComplex _, ⟨e.symm⟩⟩

/-- The full-faithfulness implication (1) ⇒ (2) of HTT Proposition 7.3.6.6. -/
theorem restrictsToHomotopyEquivalences_of_isFullyFaithful_locallyCompact_anr
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] {p : C(X, Y)}
    (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y)
    (h : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p))) :
    RestrictsToHomotopyEquivalences p := by
  have := hX.metrizableSpace
  have := hY.metrizableSpace
  intro U
  let V : Opens X := ⟨p ⁻¹' (U : Set Y), U.isOpen.preimage p.continuous⟩
  obtain ⟨K₁, _, ⟨a⟩⟩ := openSubset_hasKanRealization_of_locallyCompact_anr hX V
  obtain ⟨K₂, _, ⟨b⟩⟩ := openSubset_hasKanRealization_of_locallyCompact_anr hY U
  exact isHomotopyEquivalence_restrictPreimage_of_kanRealizations
    p U (K₁ := K₁) (K₂ := K₂) a b
    ((isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence p).1 h U)

/-- For a proper map of locally compact ANRs, full faithfulness of sheaf inverse image,
homotopy equivalences on all open restrictions, and trivial sheaf shape of every fiber
are equivalent. -/
theorem cellLike_tfae_locallyCompact_anr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] {p : C(X, Y)}
    (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y)
    (hp : IsProperMap p) :
    [SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE :=
  cellLike_tfae_of_restriction_implication CellLikeANRSections.homotopyEquivalenceSectionsEquivalence
    CellLikeANRHaverProof.cellLikeRestrictionHomotopyEquivalence hX hY hp
    (restrictsToHomotopyEquivalences_of_isFullyFaithful_locallyCompact_anr hX hY)

end HigherToposTheory
