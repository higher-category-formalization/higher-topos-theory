module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceLeftFibrationCounterexample
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# The printed and the corrected Corollary 6.3.5.6 on the same data

Let `U` be the empty discrete space in the ∞-category `S` of spaces in universe `0`.

- There is a geometric morphism `π` whose inverse image is right adjoint to the projection
  `S_{/U} ⟶ S`, and an ∞-topos `Z`, such that the composition with `π*` is not a left fibration
  `Fun*(S_{/U}, Z) ⟶ Fun*(S, Z)`, while it is an equivalence followed by a left fibration. So the
  printed statement fails exactly where the corrected one holds.
- The hypothesis of the general criterion is met: `π*` is an inverse image functor between ∞-topoi
  which is not a monomorphism.
- The slice has parallel edges only in the trivial way, and `S` has two different parallel edges.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.SliceLeftFibrationCounterexample
open scoped Simplicial

namespace HigherToposTheory.Examples.SliceLeftFibrationCounterexample

/-- The empty discrete space. -/
noncomputable abbrev emptyVertex : spaces.{0} _⦋0⦌ := spaces.ofKan (discreteKan PEmpty.{1})

theorem isEmpty_emptyVertex : IsEmpty ((spaces.vertexEquiv emptyVertex).obj _⦋0⦌) := by
  rw [spaces.vertexEquiv_ofKan]
  exact inferInstanceAs (IsEmpty PEmpty.{1})

/-- For the same `π` and `Z` the composition with `π*` is not a left fibration, and it is an
equivalence followed by a left fibration. -/
example :
    ∃ (π : GeometricMorphism.{0, 1}
        (simplicialOvercategory (SSet.const emptyVertex : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        spaces.{0})
      (Z : SSet.{1}),
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage ∧
      IsInfinityTopos.{0, 1} Z ∧
      ¬ IsLeftFibration
        (inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism π) Z) ∧
      ∃ (E : SSet.{1}) (c : (inverseImageFunctors _ Z : SSet.{1}) ⟶ E)
        (q : E ⟶ (inverseImageFunctors spaces.{0} Z : SSet.{1})),
        categoricalEquivalences c ∧ IsLeftFibration q ∧
          c ≫ q = inverseImageRestriction (IsInverseImageFunctor.of_geometricMorphism π) Z := by
  obtain ⟨π, hπ, -⟩ := isInfinityTopos_spaces.{0}.exists_geometricMorphism_slice emptyVertex
  obtain ⟨Z, hZ, hZ'⟩ := exists_not_isLeftFibration_inverseImageRestriction_slice_of_isEmpty
    emptyVertex isEmpty_emptyVertex π
  have := π.sourceTopos.quasicategory_ambient
  obtain ⟨E, c, q, hc, hq, hcq, -⟩ :=
    exists_leftFibration_inverseImageRestriction_slice isInfinityTopos_spaces π hπ hZ
  exact ⟨π, Z, hπ, hZ, hZ', E, c, q, hc, hq, hcq⟩

/-- The right adjoint of the projection is an inverse image functor which is not a monomorphism. -/
example :
    ∃ π : GeometricMorphism.{0, 1}
        (simplicialOvercategory (SSet.const emptyVertex : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        spaces.{0},
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage ∧
      IsInverseImageFunctor π.inverseImage ∧ ¬ Mono π.inverseImage := by
  obtain ⟨π, hπ, -⟩ := isInfinityTopos_spaces.{0}.exists_geometricMorphism_slice emptyVertex
  exact ⟨π, hπ, IsInverseImageFunctor.of_geometricMorphism π,
    not_mono_of_isEmpty emptyVertex isEmpty_emptyVertex _⟩

/-- The degenerate edge is the only edge of the slice from a vertex to itself. -/
example (y : (simplicialOvercategory
      (SSet.const emptyVertex : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) _⦋0⦌)
    (e : Edge y y) : e = Edge.id y := by
  refine Edge.ext (slice_simplex_ext_of_isEmpty emptyVertex isEmpty_emptyVertex _ _ fun k ↦ ?_)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [← SimplexCategory.δ_one_eq_const]
    exact e.src_eq.trans (Edge.id y).src_eq.symm
  · rw [← SimplexCategory.δ_zero_eq_const]
    exact e.tgt_eq.trans (Edge.id y).tgt_eq.symm

end HigherToposTheory.Examples.SliceLeftFibrationCounterexample
