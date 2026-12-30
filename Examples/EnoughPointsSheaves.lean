module

import all Examples.LocalBoundaryFillers
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import HigherToposTheory.Chapter7.EnoughPointsSheaves
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LocalCoveringDimension
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Points of sheaf topoi

1. The ∞-topos `Shv([0, 1])` has enough points. The points of the interval suffice.
2. Let `S = {o, c}` be the Sierpinski space, with `{o}` open and `c` closed. It is not a T₁ space.
   Let `f` be the morphism from the skyscraper sheaf at `c` with values in a set with two elements
   to the final sheaf. The inverse image functor of the point `o` inverts `f`, and
   the one of `c` does not. So the point `o` alone does not detect equivalences. Since `f` is not
   `∞`-connective, the point `c` cannot be left out in the characterization of these morphisms by
   stalks.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.EnoughPointsSheaves

/-- `Shv([0, 1])` has enough points. -/
example : HasEnoughPoints (sheavesOfSpace (ULift.{1} unitInterval) spaces.{0} : SSet.{1}) :=
  hasEnoughPoints_sheavesOfSpace_iff.2
    hasCoveringDimLE_one_unitInterval.hypercompletion_sheavesOfSpace_eq_top_of_metrizableSpace

/-- The Sierpinski space in `Type 1`. -/
abbrev S : Type 1 := ULift.{1} Prop

/-- The closed point. -/
abbrev c : S := ⟨False⟩

/-- The open point. -/
abbrev o : S := ⟨True⟩

/-- The skyscraper sheaf at the closed point with values in `Bool`. -/
noncomputable abbrev skyscraper : (sheavesOfSpace S spaces.{0} : SSet.{1}) _⦋0⦌ :=
  skyscraperSheaf c Bool

/-- Morphisms between final objects are equivalences. -/
theorem isIso_homMk_of_isFinal {x y : spaces.{0} _⦋0⦌} (hx : IsFinal spaces.{0} x)
    (hy : IsFinal spaces.{0} y) (e : Edge x y) : IsIso (homMk e) := by
  obtain ⟨tx⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨ty⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact Limits.isIso_of_isTerminal tx ty _

/-- The values of a final sheaf are contractible. -/
theorem isFinal_sheafValue {t : (sheavesOfSpace S spaces.{0} : SSet.{1}) _⦋0⦌}
    (ht : IsFinal _ t) (V : Opens S) : IsFinal spaces.{0} (sheafValue t V) := by
  have h := (isFinal_sheavesOfSpace_iff ⟨_, isFinal_onePointSpace⟩ t).1 ht V
  rwa [sheafEvaluation_app_vertex] at h

/-- The open subset `{o}`. -/
def openPoint : Opens S :=
  ⟨ULift.down ⁻¹' {True}, isOpen_singleton_true.preimage continuous_uliftDown⟩

variable {t : (sheavesOfSpace S spaces.{0} : SSet.{1}) _⦋0⦌}

/-- The inverse image at the open point inverts the morphism. -/
theorem isIso_map_open (ht : IsFinal _ t) (f : Edge skyscraper t) :
    IsIso (homMk (f.map (pointOfSpace o).inverseImage)) := by
  refine (isIso_map_pointOfSpace_iff f o).2 (isStalkEquivalence_of_forall_exists fun V hV ↦
    ⟨V ⊓ openPoint, inf_le_left, ⟨hV, rfl⟩,
      isIso_homMk_of_isFinal ?_ (isFinal_sheafValue ht _) _⟩)
  rw [sheafValue_skyscraperSheaf]
  have : IsEmpty (PLift (c ∈ V ⊓ openPoint)) := ⟨fun h ↦ of_eq_true h.down.2⟩
  let : Unique (PLift (c ∈ V ⊓ openPoint) → Bool) := Pi.uniqueOfIsEmpty _
  exact isFinal_ofKan_discreteKan _

/-- The inverse image at the closed point does not invert the morphism: otherwise the morphism would
be `∞`-connective, but the two global sections of its source are not connected by a path. -/
theorem not_isIso_map_closed (ht : IsFinal _ t) (f : Edge skyscraper t) :
    ¬ IsIso (homMk (f.map (pointOfSpace c).inverseImage)) := by
  intro h
  refine LocalBoundaryFillers.not_isNConnective_skyscraperSheaf c Bool.false_ne_true ht f le_top
    (isNConnective_top_iff_forall_isIso_map.2 fun ⟨x⟩ ↦ ?_)
  by_cases hx : x
  · obtain rfl : x = True := eq_true hx
    exact isIso_map_open ht f
  · obtain rfl : x = False := eq_false hx
    exact h

end HigherToposTheory.Examples.EnoughPointsSheaves
