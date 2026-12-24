module

import all Examples.SliceClassifyingTopos
import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import HigherToposTheory.Chapter6.LTopSlicePushouts
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.SheafTopos
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.Topology.Order

/-!
# Slices in `LTop`

- For two objects `U` and `V` of an ∞-topos `X`, the slices `X_{/U}` and `X_{/V}` have a pushout
  under `X` in `LTop`: the slice of `X_{/V}` over the pullback of `U`. This applies to sheaves on a
  space and to the subterminal sheaves of two open subsets.
- Let `X` be the ∞-topos of sheaves on the Sierpiński space and let `U` be the subterminal sheaf of
  the open point, which has no global section. Then the space of pairs of an inverse image functor
  `φ : X ⟶ X` and a section of `φ(U)` has empty fibre over the identity functor. This space is
  equivalent to the mapping space of `LTop` from `X_{/U}` to `X`.
-/

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory.Examples.SliceClassifyingTopos
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.Examples.LTopSlices

/-- The slices of `X` over `U` and `V` have a pushout under `X` in `LTop`, and it is a slice of
`X_{/V}`. -/
theorem exists_isPushoutSquare_two_slices {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U V : X _⦋0⦌) : ∃ (A B D : LTopStrict.{u})
      (W : simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X) _⦋0⦌)
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}))
      (b : Edge (lTopVertex (.of hX)) (lTopVertex B))
      (a : Edge (lTopVertex (.of hX)) (lTopVertex A))
      (r : Edge (lTopVertex B) (lTopVertex D)) (k : Edge (lTopVertex A) (lTopVertex D)),
      A.val.1 = simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ∧
      B.val.1 = simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X) ∧
      D.val.1 = simplicialOvercategory (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧
      IsPushoutSquare s ∧ IsSquareWithSides s b a r k := by
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice U
  obtain ⟨p, -, -⟩ := hX.exists_geometricMorphism_slice V
  obtain ⟨ρ, hρ, -⟩ := p.sourceTopos.exists_geometricMorphism_slice (p.inverseImage.app (op ⦋0⦌) U)
  have := hX.quasicategory_ambient
  have := p.sourceTopos.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρ
  obtain ⟨s, K, hK, -, hs, h⟩ := exists_isPushoutSquare_lTop_slice p π η hη ρ θ hθ
  exact ⟨.of π.sourceTopos, .of p.sourceTopos, .of ρ.sourceTopos, _, s, _, _, _, _, rfl, rfl, rfl,
    hs, h⟩

/-- The case of sheaves on a space and of the subterminal sheaves of two open subsets. -/
theorem exists_isPushoutSquare_opens (T : Type (u + 1)) [TopologicalSpace T] [Small.{u} T]
    (U V : Opens T) : ∃ (A B D : LTopStrict.{u})
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}))
      (b : Edge (lTopVertex (.of (isInfinityTopos_sheavesOfSpace T))) (lTopVertex B))
      (a : Edge (lTopVertex (.of (isInfinityTopos_sheavesOfSpace T))) (lTopVertex A))
      (r : Edge (lTopVertex B) (lTopVertex D)) (k : Edge (lTopVertex A) (lTopVertex D)),
      A.val.1 = simplicialOvercategory
        (SSet.const (openSubterminal U) : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧
      B.val.1 = simplicialOvercategory
        (SSet.const (openSubterminal V) : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧
      IsPushoutSquare s ∧ IsSquareWithSides s b a r k := by
  obtain ⟨A, B, D, -, s, b, a, r, k, hA, hB, -, h⟩ := exists_isPushoutSquare_two_slices
    (isInfinityTopos_sheavesOfSpace T) (openSubterminal U) (openSubterminal V)
  exact ⟨A, B, D, s, b, a, r, k, hA, hB, h⟩

/-- The ∞-topos of sheaves on the Sierpiński space. -/
abbrev sierpinskiTopos : LTopStrict.{0} := .of (isInfinityTopos_sheavesOfSpace Sierpinski)

private theorem nonempty_vertex_of_categoricalEquivalence {A : SSet.{u}} {B : SSet.{u + 1}}
    (hA : A.KanComplex) (hB : B.KanComplex) (d : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ B)
    (hd : categoricalEquivalences d) (x : B _⦋0⦌) : Nonempty (A _⦋0⦌) := by
  obtain ⟨g, -⟩ := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan d).1 hd
  exact ⟨(g.app (op ⦋0⦌) x).down⟩

private theorem kanComplex_fibre {E B : SSet.{u}} {q : E ⟶ B} (hq : HomotopicalAlgebra.Fibration q)
    (b : B _⦋0⦌) : (pullback q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex :=
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have := kanFibration_pullback_snd q (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)
  HomotopicalAlgebra.isFibrant_of_fibration (pullback.snd q (SSet.const b))

/-- No global section of the open point lies over the identity functor. -/
theorem isEmpty_fibre_openPoint (h : IsInverseImageFunctor (𝟙 sierpinskiTopos.val.1)) :
    IsEmpty ((pullback (lTopSectionPairsProjection (X := sierpinskiTopos)
      (openSubterminal openPoint) sierpinskiTopos)
      (SSet.const ((eHomEquiv SSet.{2} (LTopStrict.hom h)).app (op ⦋0⦌) PUnit.unit) :
        (Δ[0] : SSet.{2}) ⟶ _)) _⦋0⦌) := by
  refine ⟨fun x ↦ not_hasRetraction_openPoint ?_⟩
  have hX := isInfinityTopos_sheavesOfSpace Sierpinski
  have := hX.quasicategory_ambient
  obtain ⟨t, ht⟩ := exists_isFinal_sheavesOfSpace Sierpinski exists_isFinal_spaces.{0}
  obtain ⟨d, hd⟩ := exists_mappingSpace_equivalence_lTopSectionPairs_fiber h
    (openSubterminal openPoint) ht
  have hp := fibration_lTopSectionPairsProjection (X := sierpinskiTopos)
    (openSubterminal openPoint) sierpinskiTopos
  obtain ⟨v⟩ := nonempty_vertex_of_categoricalEquivalence
    (@cylinderMappingFiber_kanComplex _ this _ _) (kanComplex_fibre hp _) d hd x
  exact (hasRetraction_iff hX _).2 ⟨t, ht, ⟨cylinderMappingFiberVertexEquiv _ _ v⟩⟩

end HigherToposTheory.Examples.LTopSlices
