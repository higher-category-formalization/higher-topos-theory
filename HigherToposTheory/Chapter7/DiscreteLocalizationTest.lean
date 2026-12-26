module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologyCorrespondence
public import HigherToposTheory.Chapter7.HomotopyCategorySheaves

import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.TruncationConnectivityDescent

/-!
# Discrete arrows detecting a topological localization

[HTT Remark 7.2.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=741)
(April 9, 2017, printed p. 723), with the qualification **as a left exact localization**.
Let `C` be a small ∞-category. For every topological localization `L` of `P(C)` we give a
small set of monomorphisms between discrete presheaves inverted by `L`. A left exact left adjoint
from `P(C)` to an ∞-topos inverts these maps exactly when it inverts every arrow inverted by `L`.

By HTT Proposition 6.2.2.17 the original class of arrows is the sheaf class of a topology `J`.
We use one canonical monomorphism for each covering sieve on `N(hC)` and restrict it along
`C ⟶ N(hC)`. The comparison in `HomotopyCategorySheaves` applies to all representatives. Locality
of the right adjoint's values lets us pass to the canonical representatives on both sites.

The test concerns geometric inverse images. The ledger for 7.2.1.16 records counterexamples
to the ordinary localization interpretation and to unconditional 1-localicity.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.CoveringSievePlus (restrict)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C : SSet.{u}} [C.Quasicategory]

namespace HomotopyCategorySheaves

/-- One restricted monomorphism for each covering sieve on the nerve of the homotopy category. -/
@[expose] noncomputable def discreteCoveringMonos (J : InfinityGrothendieckTopology C) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :=
  (· ≫ restrict (toNerve C)) '' coveringMonos (nerveTopology J)

/-- The canonical representatives form a small set in the universe of the site. -/
theorem small_discreteCoveringMonos (J : InfinityGrothendieckTopology C) :
    Small.{u} (discreteCoveringMonos J) := by
  have := small_coveringMonos (nerveTopology J)
  exact small_image _ _

/-- Each canonical representative is one of the discrete covering maps. -/
theorem discreteCoveringMonos_subset_discreteCoveringMaps (J : InfinityGrothendieckTopology C) :
    discreteCoveringMonos J ⊆ discreteCoveringMaps J := by
  apply Set.image_mono
  rintro w ⟨c, R, hR, rfl⟩
  exact ⟨(isTruncatedMorphism_iff_of_edge_eq (k := -1)
    (f := Edge.mk' (SSet.yonedaEquiv (monoOfSieve R))) (f' := edgeOfMap (monoOfSieve R))
    rfl).1 (isMonomorphism_monoOfSieve R), c, R, hR, correspondsToSieve_monoOfSieve R⟩

private theorem subset_invertedArrows_iff {X Y : SSet.{u}} [Y.Quasicategory]
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) (F : X ⟶ Y) :
    S ⊆ invertedArrows F ↔ ∀ w ∈ S, IsIso (homMk ((edgeOfMap w).map F)) := by
  have key (w : (Δ[1] : SSet.{u}) ⟶ X) :
      w ∈ invertedArrows F ↔ IsIso (homMk ((edgeOfMap w).map F)) := by
    have h : (Edge.mk' (SSet.yonedaEquiv (w ≫ F))).edge = ((edgeOfMap w).map F).edge :=
      SSet.yonedaEquiv_comp w F
    exact (isIso_homMk_iff_nonempty_invStruct _).symm.trans
      ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩
  exact ⟨fun h w hw ↦ (key w).1 (h hw), fun h w hw ↦ (key w).2 (h w hw)⟩

/-- A left adjoint inverts the entire sheaf class if and only if its right adjoint takes
values in the sheaves. -/
theorem sheafClass_subset_invertedArrows_iff_range_le (J : InfinityGrothendieckTopology C)
    {Y : SSet.{u + 1}} {F : presheaves C ⟶ Y} {p : Y ⟶ presheaves C}
    (adj : IsQuasicategoryLeftAdjoint F p) :
    sheafClass J ⊆ invertedArrows F ↔ Subcomplex.range p ≤ SiteSheaves.sheavesOnSite J := by
  obtain ⟨A, -, -⟩ := id adj
  have := A.targetQuasicategory
  rw [subset_invertedArrows_iff, ← forall_isLocal_iff adj, ← siteSheaves_eq_sheavesOnSite]
  simp_rw [← isLocal_coveringMonos_iff_isLocal_sheafClass]
  exact ⟨fun h ↦ range_le_fullSubcategory_of_vertices _ _ h,
    fun h y ↦ (mem_fullSubcategory_obj_zero (siteSheafProperty J) _).1 (h _ ⟨y, rfl⟩)⟩

/-- A geometric inverse image inverts the sheaf class of `J` exactly when it inverts the
small set of restricted canonical covering monomorphisms on `N(hC)`. -/
theorem sheafClass_subset_invertedArrows_iff_discreteCoveringMonos
    (J : InfinityGrothendieckTopology C) {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    {F : presheaves C ⟶ Y} {p : Y ⟶ presheaves C} (adj : IsQuasicategoryLeftAdjoint F p)
    (hF : IsLeftExact F) :
    sheafClass J ⊆ invertedArrows F ↔ discreteCoveringMonos J ⊆ invertedArrows F := by
  have := hF.2.1
  obtain ⟨R, hR, -⟩ := exists_restrict_rightAdjoint (toNerve C)
  have h := forall_isIso_map_coveringSubobjectMaps_iff J hY adj hF
  rw [← forall_isLocal_iff adj, ← forall_isLocal_iff adj, discreteCoveringMaps] at h
  rw [subset_invertedArrows_iff, subset_invertedArrows_iff, ← forall_isLocal_iff adj,
    ← forall_isLocal_iff adj, discreteCoveringMonos]
  simp_rw [← SmallSetLocality.isLocal_rightAdjoint_iff hR] at h ⊢
  simp_rw [← isSiteSheaf_iff_isLocal_coveringSubobjectMaps] at h
  simp_rw [← isLocal_coveringMonos_iff_isLocal_sheafClass]
  exact h

end HomotopyCategorySheaves

open HomotopyCategorySheaves

variable {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C)}

/-- The test on the topology recovered by HTT Proposition 6.2.2.17 detects inversion of the
original topological strongly saturated class `W`. -/
theorem IsTopologicalStronglySaturated.subset_invertedArrows_iff_discreteCoveringMonos
    (hW : IsTopologicalStronglySaturated.{u + 1, u} W)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    {F : presheaves C ⟶ Y} {p : Y ⟶ presheaves C} (adj : IsQuasicategoryLeftAdjoint F p)
    (hF : IsLeftExact F) :
    W ⊆ invertedArrows F ↔ discreteCoveringMonos (topologyOfClass hW) ⊆ invertedArrows F := by
  have hJ : sheafClass (topologyOfClass hW) = W :=
    congrArg Subtype.val ((topologyEquivTopologicalClasses C).apply_symm_apply ⟨W, hW⟩)
  conv_lhs => rw [← hJ]
  exact sheafClass_subset_invertedArrows_iff_discreteCoveringMonos _ hY adj hF

/-- The discrete test recovers `W` arrow by arrow. For the converse, sheafification for
`topologyOfClass hW` is itself a geometric inverse image and inverts exactly `W`. -/
theorem IsTopologicalStronglySaturated.mem_iff_forall_inverts_discreteCoveringMonos
    (hW : IsTopologicalStronglySaturated.{u + 1, u} W)
    (f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :
    f ∈ W ↔ ∀ {Y : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Y →
      ∀ {F : presheaves C ⟶ Y} {p : Y ⟶ presheaves C}, IsQuasicategoryLeftAdjoint F p →
        IsLeftExact F → discreteCoveringMonos (topologyOfClass hW) ⊆ invertedArrows F →
          f ∈ invertedArrows F := by
  constructor
  · intro hf Y hY F p adj hF h
    exact (hW.subset_invertedArrows_iff_discreteCoveringMonos hY adj hF).2 h hf
  · intro h
    let J := topologyOfClass hW
    obtain ⟨L, adj, hTop⟩ := isTopologicalReflectiveSubcategory_siteSheaves J
    have hL := (isLeftExact_iff_isPullbackStable_invertedArrows L (presheaves_hasFiniteLimits C)
      (isLocalizationFunctor_of_leftAdjoint_fullSubcategory _ adj)).2 hTop.pullbackStable
    have hLW : invertedArrows L = W :=
      (invertedArrows_sheafification_eq_stronglySaturatedClosure J adj).trans
        (stronglySaturatedClosure_coveringMonos_topologyOfClass hW)
    have hY := isInfinityTopos_siteSheaves J
    exact hLW.le (h hY adj hL
      ((hW.subset_invertedArrows_iff_discreteCoveringMonos hY adj hL).1 hLW.ge))

/-- Every canonical test arrow belongs to the original class. -/
theorem IsTopologicalStronglySaturated.discreteCoveringMonos_subset
    (hW : IsTopologicalStronglySaturated.{u + 1, u} W) :
    discreteCoveringMonos (topologyOfClass hW) ⊆ W := by
  intro w hw
  apply (hW.mem_iff_forall_inverts_discreteCoveringMonos w).2
  intro Y hY F p adj hF h
  exact h hw

/-- **HTT Remark 7.2.1.16, corrected first assertion.** Every topological localization of
`P(C)`, as a left exact localization, is detected by a small set of monomorphisms between
discrete presheaves. The localization itself inverts those arrows. A geometric inverse image
inverts all the arrows of the localization if and only if it inverts this small set. -/
theorem IsTopologicalLocalization.exists_small_discrete_monomorphisms
    {X : SSet.{u + 1}} {L : presheaves C ⟶ X} (hL : IsTopologicalLocalization.{u + 1, u} L) :
    ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C), Small.{u} S ∧ S ⊆ invertedArrows L ∧
      (∀ w ∈ S, IsMonomorphism (edgeOfMap w) ∧ IsTruncatedObject 0 (edgeVertex w 0) ∧
        IsTruncatedObject 0 (edgeVertex w 1)) ∧
      ∀ {Y : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Y →
        ∀ {F : presheaves C ⟶ Y} {p : Y ⟶ presheaves C}, IsQuasicategoryLeftAdjoint F p →
          IsLeftExact F → (invertedArrows L ⊆ invertedArrows F ↔ S ⊆ invertedArrows F) := by
  let J := topologyOfClass hL.2
  refine ⟨discreteCoveringMonos J, small_discreteCoveringMonos J,
    hL.2.discreteCoveringMonos_subset, ?_, ?_⟩
  · intro w hw
    exact isTruncatedObject_of_mem_discreteCoveringMaps
      (discreteCoveringMonos_subset_discreteCoveringMaps J hw)
  · intro Y hY F p adj hF
    exact hL.2.subset_invertedArrows_iff_discreteCoveringMonos hY adj hF

end HigherToposTheory
