module

public import HigherToposTheory.Chapter7.CalibratedValuativeQuotient
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.ProperDirectImage
public import HigherToposTheory.Chapter7.SpaceSheafSubterminalOpens

import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import all HigherToposTheory.Chapter7.CalibratedValuativeQuotient
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos

/-!
# The space-valued counit on open subterminals of a calibrated valuation family

For a closed continuous map `p`, the direct image of the subterminal sheaf of an open `U`
is the subterminal sheaf of the open of points whose whole fiber lies in `U`. The actual
counit of `sheafPullback p ⊣ sheafDirectImage p spaces` at this sheaf is the inclusion of
the largest saturated open contained in `U`. In particular it is an equivalence precisely
when `U` is a union of fibers.

We apply the calculation to the calibrated point map with its rational-domain topology and
pointwise seminorm target. This is the open-subterminal part of the counit comparison toward
[HTT Remark 7.3.6.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=804). The
whole-affinoid comparison of the rational site and the full faithfulness on all sheaves
are separate inputs.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.SpaceSheafSubterminalOpens
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section ClosedMap

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]

/-- The largest open of the target whose inverse image is contained in `U`. -/
def openOfFibersIn (p : C(X, Y)) (hp : IsClosedMap p) (U : Opens X) : Opens Y :=
  ⟨Set.kernImage p U, isClosedMap_iff_kernImage.1 hp U.isOpen⟩

theorem le_openOfFibersIn_iff (p : C(X, Y)) (hp : IsClosedMap p) (U : Opens X) (V : Opens Y) :
    V ≤ openOfFibersIn p hp U ↔ preimageOpens p V ≤ U :=
  (Set.preimage_kernImage (f := p) (V : Set Y) (U : Set X)).symm

/-- The direct image of the open subterminal of `U` is the open subterminal of
the locus of fibers contained in `U`. -/
def openSubterminalDirectImageIso (p : C(X, Y)) (hp : IsClosedMap p) (U : Opens X) :
    HomotopyCategory.mk (openSubterminal.{u} (openOfFibersIn p hp U)) ≅
      HomotopyCategory.mk ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) (openSubterminal U)) := by
  let F := (sheafDirectImage p spaces.{u}).app (op ⦋0⦌) (openSubterminal.{u} U)
  have hF := isTruncatedObject_directImage p (isTruncatedObject_openSubterminal.{u} U)
  have hV (V : Opens Y) : Nonempty ((sheafSections F V) _⦋0⦌) ↔ V ≤ openOfFibersIn p hp U := by
    rw [sheafSections, sheafValue_sheafDirectImage, ← sheafSections,
      nonempty_sheafSections_openSubterminal_iff, le_openOfFibersIn_iff]
  have hs : sectionSupport F = openOfFibersIn p hp U :=
    le_antisymm ((hV _).1 ((nonempty_sheafSections_iff_le_support hF _).2 le_rfl))
      ((nonempty_sheafSections_iff_le_support hF _).1 ((hV _).2 le_rfl))
  exact hs ▸ (nonempty_iso_openSubterminal hF).some

/-- The inclusion of open subterminals associated to an inclusion of opens. -/
def openSubterminalInclusion {U V : Opens X} (h : U ≤ V) :
    HomotopyCategory.mk (openSubterminal.{u} U) ⟶ HomotopyCategory.mk (openSubterminal.{u} V) :=
  HomotopyCategory.homMk (nonempty_edge_openSubterminal
    (fun _ hW ↦ isFinal_sheafValue_openSubterminal (hW.trans h))).some

variable [Small.{u} X] [Small.{u} Y]

/-- The source of the counit at the open subterminal of `U` is the open subterminal of
the largest saturated open inside `U`. -/
def openSubterminalCounitSourceIso (p : C(X, Y)) (hp : IsClosedMap p) (U : Opens X) :
    HomotopyCategory.mk (openSubterminal.{u} (preimageOpens p (openOfFibersIn p hp U))) ≅
      (mapHomotopyCategory (sheafPullback p)).obj
        ((mapHomotopyCategory (sheafDirectImage p spaces.{u})).obj
          (HomotopyCategory.mk (openSubterminal U))) :=
  (ClosedSubtoposPullback.nonempty_iso_sheafPullback_openSubterminal p
    (openOfFibersIn p hp U)).some.symm ≪≫
      (mapHomotopyCategory (sheafPullback p)).mapIso (openSubterminalDirectImageIso p hp U)

/-- The actual counit is the inclusion of the largest saturated open inside `U`,
under the comparison of its source with that open subterminal. -/
theorem counit_openSubterminal (p : C(X, Y)) (hp : IsClosedMap p)
    (adj : mapHomotopyCategory (sheafPullback p) ⊣ mapHomotopyCategory (sheafDirectImage p spaces.{u}))
    (U : Opens X) :
    (openSubterminalCounitSourceIso p hp U).hom ≫ adj.counit.app
        (HomotopyCategory.mk (openSubterminal U)) =
      openSubterminalInclusion ((le_openOfFibersIn_iff p hp U _).1 le_rfl) := by
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    ((openSubterminalCounitSourceIso p hp U).hom ≫ adj.counit.app
      (HomotopyCategory.mk (openSubterminal U)))
  rw [← he]
  exact homMk_eq_of_isTruncatedObject_neg_one (isTruncatedObject_openSubterminal U) e _

/-- The counit at the open subterminal of `U` is invertible exactly when `U` contains
the whole fiber of every point it contains. -/
theorem isIso_counit_openSubterminal_iff (p : C(X, Y)) (hp : IsClosedMap p)
    (adj : mapHomotopyCategory (sheafPullback p) ⊣ mapHomotopyCategory (sheafDirectImage p spaces.{u}))
    (U : Opens X) :
    IsIso (adj.counit.app (HomotopyCategory.mk (openSubterminal U))) ↔
      ∀ ⦃x x' : X⦄, p x = p x' → x ∈ U → x' ∈ U := by
  let V := preimageOpens p (openOfFibersIn p hp U)
  have hVU : V ≤ U := (le_openOfFibersIn_iff p hp U _).1 le_rfl
  have hIso : IsIso (adj.counit.app (HomotopyCategory.mk (openSubterminal U))) ↔ V = U := by
    rw [← isIso_comp_left_iff (openSubterminalCounitSourceIso p hp U).hom,
      counit_openSubterminal p hp adj U]
    change IsIso (openSubterminalInclusion hVU) ↔ V = U
    constructor
    · intro h
      obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (inv (openSubterminalInclusion hVU))
      exact le_antisymm hVU (nonempty_sheafSections_openSubterminal_iff.1
        (nonempty_sheafSections_of_edge e U (nonempty_sheafSections_openSubterminal_iff.2 le_rfl)))
    · intro h
      have he : openSubterminalInclusion hVU = eqToHom (congrArg
          (fun W ↦ HomotopyCategory.mk (openSubterminal.{u} W)) h) := by
        obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (eqToHom
          (congrArg (fun W ↦ HomotopyCategory.mk (openSubterminal.{u} W)) h))
        rw [← he]
        exact homMk_eq_of_isTruncatedObject_neg_one (isTruncatedObject_openSubterminal U) _ e
      rw [he]
      infer_instance
  rw [hIso]
  constructor
  · intro hUV x x' h hx
    have hxV : x ∈ V := hUV.symm ▸ hx
    exact hxV h.symm
  · intro h
    exact le_antisymm hVU fun _ hx _ heq ↦ h heq.symm hx

end ClosedMap

namespace CalibratedValuativeQuotient.CalibrationData

open NNReal BoundedSpectrum

variable {A K X : Type u} {G : X → Type u}
  [CommRing A] [Field K] [PseudoMetricSpace A] [IsTopologicalRing A] [TopologicalSpace X]
  [CompactSpace X] [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
  {v : (x : X) → AddValuation A (WithTop (G x))} {i : K →+* A}
  {rk : K →*₀ ℝ≥0} {N : Control A} (D : CalibrationData v i rk N)
  (hTop : ‹TopologicalSpace X› = RationalValuationTopology.rationalTopology v)

/-- The counit on the open subterminal of `U` for the calibrated valuation map is
invertible exactly when membership in `U` is invariant under having the same real-valued
seminorm. The adjunction is the one on the actual space-valued sheaf categories. -/
theorem isIso_pointMap_counit_openSubterminal_iff
    (adj : mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} (D.pointMap hTop))) ⊣
      mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} (D.pointMap hTop)) spaces.{u}))
    (U : Opens (ULift.{u + 1} X)) :
    IsIso (adj.counit.app (HomotopyCategory.mk (openSubterminal U))) ↔
      ∀ ⦃x x' : X⦄, D.point x = D.point x' → ULift.up x ∈ U → ULift.up x' ∈ U := by
  let p := uliftContinuousMap.{u, u + 1} (D.pointMap hTop)
  rw [isIso_counit_openSubterminal_iff p p.continuous.isClosedMap adj U]
  exact ⟨fun h _ _ he ↦ h (congrArg ULift.up he),
    fun h _ _ he ↦ h (congrArg ULift.down he)⟩

end CalibratedValuativeQuotient.CalibrationData
end
end HigherToposTheory
