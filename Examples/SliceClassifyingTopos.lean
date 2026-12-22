module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafTopos
import Mathlib.Topology.Order

/-!
# Sections and inverse image functors on a slice

The inverse image functors `F` on a slice `X_{/U}` with `F ∘ π* ≃ id` correspond to the sections
`1 ⟶ U`. Two cases are considered.

- Let `X` be the ∞-topos of spaces and let `U` be a Kan complex with a vertex. Then `U` has a
  section, and there is an inverse image functor `F` with `F ∘ π* ≃ id`.
- Let `X` be the ∞-topos of sheaves on the Sierpiński space and let `U` be the subterminal sheaf of
  the open point. Its value on the whole space is empty, so it has no section, and there is no such
  functor `F`. The slice is the ∞-topos of sheaves on the open point.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SliceClassifyingTopos

/-- The slice over `U` has an inverse image functor `F` with `F ∘ π* ≃ id`. -/
def HasRetraction {X : SSet.{u + 1}} (U : X _⦋0⦌) : Prop :=
  ∃ (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (F : simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ X),
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage ∧
      IsInverseImageFunctor F ∧ AreHomotopic (π.inverseImage ≫ F) (𝟙 X)

/-- The identity functor is an inverse image functor. -/
theorem isInverseImageFunctor_id (X : SSet.{u + 1}) [X.Quasicategory] :
    IsInverseImageFunctor (𝟙 X) :=
  ⟨fun q hq ↦ (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq,
    isLeftExact_of_isCategoricalEquivalence (.of_categoricalEquivalences _
      (categoricalEquivalences.id_mem X))⟩

/-- The universal property for the identity functor of `X`. -/
theorem hasRetraction_iff {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    HasRetraction U ↔ ∃ t : X _⦋0⦌, IsFinal X t ∧ Nonempty (Edge t U) := by
  have := hX.quasicategory_ambient
  have h (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
      (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage) :
      (∃ F, IsInverseImageFunctor F ∧ AreHomotopic (π.inverseImage ≫ F) (𝟙 X)) ↔
        ∃ t : X _⦋0⦌, IsFinal X t ∧ Nonempty (Edge t U) := by
    have := π.sourceTopos.quasicategory_ambient
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
    exact exists_inverseImageFunctor_slice_iff hX π η hη (sliceUnitSection η) rfl
      (isFinal_overcategoryVertex_id U) hX
      (isInverseImageFunctor_id X)
  constructor
  · rintro ⟨π, F, hπ, hF⟩
    exact (h π hπ).1 ⟨F, hF⟩
  · intro hU
    obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice U
    obtain ⟨F, hF⟩ := (h π hπ).2 hU
    exact ⟨π, F, hπ, hF⟩

/-- A Kan complex with a vertex has a section over the point. -/
theorem hasRetraction_spaces (K : KanCat.{u}) (x : K.obj _⦋0⦌) :
    HasRetraction (spaces.ofKan K) :=
  (hasRetraction_iff isInfinityTopos_spaces _).2
    ⟨_, isFinal_onePointSpace, ⟨spacesEdgeOfHom (ObjectProperty.homMk (SSet.const x))⟩⟩

/-- The Sierpiński space in `Type 1`. The point `True` is open. -/
abbrev Sierpinski : Type 1 := ULift.{1} Prop

/-- The open point of the Sierpiński space. -/
def openPoint : Opens Sierpinski :=
  ⟨{p | p.down = True}, isOpen_singleton_true.preimage continuous_uliftDown⟩

/-- The subterminal sheaf of the open point has no section. -/
theorem not_hasRetraction_openPoint : ¬ HasRetraction (openSubterminal openPoint) := by
  intro h
  obtain ⟨t, ht, ⟨s⟩⟩ := (hasRetraction_iff (isInfinityTopos_sheavesOfSpace Sierpinski) _).1 h
  have htop := nonempty_sheafSections_openSubterminal_iff.1
    (nonempty_sheafSections_of_edge s ⊤ (nonempty_sheafSections_of_isFinal ht ⊤))
  exact (htop (show (ULift.up False : Sierpinski) ∈ (⊤ : Opens Sierpinski) from trivial)).mpr
    trivial

end HigherToposTheory.Examples.SliceClassifyingTopos
