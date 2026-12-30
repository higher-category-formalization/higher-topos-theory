module

import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.OpenSubsetSlices
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafTopos
import Mathlib.Topology.Order

/-!
# The open point of the Sierpiński space as a slice

The Sierpiński space has an open point `η` and a closed point. Its ∞-topos of sheaves of spaces has
a subterminal object `s`, the sheaf which is contractible on `{η}` and empty on the whole space. The
slice over `s` is the ∞-topos of sheaves on the one-point space `{η}`, and the pullback functor
`F ↦ F × s` is the restriction to `{η}`. It is not an equivalence: the restriction of `s` to `{η}`
is final, but `s` is not. So the geometric morphism of a slice is not an equivalence in general.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.OpenSubsetSlices

/-- The Sierpiński space in `Type 1`. The point `True` is open. -/
abbrev Sierpinski : Type 1 := ULift.{1} Prop

/-- The open point of the Sierpiński space. -/
def openPoint : Opens Sierpinski :=
  ⟨{p | p.down = True}, isOpen_singleton_true.preimage continuous_uliftDown⟩

/-- The ∞-topos of sheaves of spaces on the Sierpiński space. -/
noncomputable abbrev Sheaves : SSet.{1} := (sheavesOfSpace Sierpinski spaces.{0} : SSet.{1})

/-- The restriction of sheaves to the open point. -/
noncomputable abbrev restriction : Sheaves ⟶ (sheavesOfSpace openPoint spaces.{0} : SSet.{1}) :=
  sheafOpenRestriction (j := ⟨((↑) : openPoint → Sierpinski), continuous_subtype_val⟩)
    openPoint.isOpenEmbedding' spaces.{0}

/-- The slice of the ∞-topos over the subterminal sheaf of the open point. -/
noncomputable abbrev Slice : SSet.{1} :=
  simplicialOvercategory (SSet.const (openSubterminal openPoint) : (Δ[0] : SSet.{1}) ⟶ Sheaves)

/-- The slice is equivalent to the sheaves on the open point. -/
theorem slice_equivalence : categoricalEquivalences
    ((simplicialOvercategoryProjection _ : Slice ⟶ Sheaves) ≫ restriction) :=
  categoricalEquivalences_slice_openSubterminal openPoint

/-- The restriction to the open point is not an equivalence, because the subterminal sheaf of the
open point is not final. -/
theorem not_categoricalEquivalences_restriction : ¬ categoricalEquivalences restriction := by
  intro h
  have : Sheaves.Quasicategory := (isInfinityTopos_sheavesOfSpace Sierpinski).quasicategory_ambient
  have := (isInfinityTopos_sheavesOfSpace openPoint).quasicategory_ambient
  have hfin : IsFinal Sheaves (openSubterminal openPoint) := by
    refine (isFinal_iff_of_isCategoricalEquivalence (.of_categoricalEquivalences _ h) _).1 ?_
    refine (isFinal_sheavesOfSpace_iff exists_isFinal_spaces _).2 fun O ↦ ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (sheafOpenRestriction_sheafEvaluation
        (j := ⟨((↑) : openPoint → Sierpinski), continuous_subtype_val⟩)
          openPoint.isOpenEmbedding' spaces.{0} O) (op ⦋0⦌))
        (openSubterminal openPoint)
    refine (h.trans (sheafEvaluation_app_vertex _ _)) ▸ isFinal_sheafValue_openSubterminal ?_
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htop := nonempty_sheafSections_openSubterminal_iff.1
    (nonempty_sheafSections_of_isFinal hfin ⊤)
  exact (htop (show (ULift.up False : Sierpinski) ∈ (⊤ : Opens Sierpinski) from
    trivial)).mpr trivial

/-- The slice is an ∞-topos with a geometric morphism to the ∞-topos of the Sierpiński space whose
inverse image is right adjoint to the projection, but is not an equivalence. -/
theorem exists_geometricMorphism : ∃ π : GeometricMorphism.{0, 1} Slice Sheaves,
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage ∧
      ¬ categoricalEquivalences π.inverseImage := by
  obtain ⟨π, hπ, -⟩ :=
    (isInfinityTopos_sheavesOfSpace Sierpinski).exists_geometricMorphism_slice
      (openSubterminal openPoint)
  refine ⟨π, hπ, fun h ↦ not_categoricalEquivalences_restriction ?_⟩
  exact categoricalEquivalences_of_areHomotopic
    (areHomotopic_slicePullback_openSubterminal openPoint hπ)
    (categoricalEquivalences.comp_mem _ _ h slice_equivalence)

end HigherToposTheory.Examples.OpenSubsetSlices
