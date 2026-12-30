module

import HigherToposTheory.Chapter1.CoherentSimplexHomSpaces

/-!
# Concrete positive and negative witnesses for HTT Remark 1.1.5.2

1. For `n = 2` and `(i, j) = (0, 2)`, `P_{0, 2}` has cardinality `2` (the `1`-cube `Δ[1]`),
   the direct edge `{0, 2}` and the composite `{0, 1, 2}` are distinct vertices connected by
   an explicit non-degenerate `1`-simplex in `Map_{ℭ[Δ²]}(0, 2)`, and `comparisonFunctor 2`
   identifies both vertices with the unique morphism `0 ≤ 2` in `[2]`.
2. For `n = 3` and `(i, j) = (0, 3)`, `P_{0, 3}` has cardinality `4` (the `2`-cube
   `Δ[1] × Δ[1]`), and the two paths `{0, 1, 3}` and `{0, 2, 3}` obtained by composing through
   `1` or `2` are incomparable elements lying strictly between `{0, 3}` and `{0, 1, 2, 3}`.
3. Negative / boundary witnesses: `Map_{ℭ[Δ²]}(2, 0)` and `P_{2, 0}` are empty in every
   simplicial degree; `P_{1, 1}` and `P_{0, 1}` are singletons (`0`-cubes) where endpoint
   composition agrees with the direct edge.
4. Cosimplicial witness: `ℭ[Δ^•] ⟶ [•]` is a cofibrant replacement in the Bergner-injective
   model structure on `SimplexCategory ⥤ SmallSimplicialCategory.{0}` with degree-2 latching
   map isomorphic to `coherentRealization.map (∂Δ[2] ⟶ Δ[2])`.
-/

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
open Limits Opposite SSet HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.CoherentSimplexHomSpaces
open scoped Simplicial

namespace HigherToposTheory.CoherentSimplexHomSpacesExamples

/-! ### 1. Positive `1`-cube witness: `n = 2`, `(i, j) = (0, 2)` -/

example : Fintype.card (SubsetPoset (0 : Fin 3) 2) = 2 := by
  simpa using card_subsetPoset_of_lt (i := (0 : Fin 3)) (j := 2) (by decide)

example :
    let sDirect : SubsetPoset (0 : Fin 3) 2 := minSubset (by decide)
    let sViaOne : SubsetPoset (0 : Fin 3) 2 :=
      unionOrderHom (0 : Fin 3) 1 2 (minSubset (by decide), minSubset (by decide))
    let e := subsetPosetOrderIsoCube (i := (0 : Fin 3)) (j := 2) (by decide)
    sDirect < sViaOne ∧ sViaOne = maxSubset (by decide) ∧
      e sDirect ⟨0, by decide⟩ = 0 ∧ e sViaOne ⟨0, by decide⟩ = 1 := by
  dsimp only
  have hlt : minSubset (i := (0 : Fin 3)) (j := 2) (by decide) <
      unionOrderHom (0 : Fin 3) 1 2 (minSubset (by decide), minSubset (by decide)) := by
    refine lt_of_le_of_ne (minSubset_isBot _ _) ?_
    intro h
    have h1 : (1 : Fin 3) ∈ (minSubset (i := (0 : Fin 3)) (j := 2) (by decide)).carrier := by
      rw [h]
      exact Or.inl (by simp [minSubset])
    simp [minSubset] at h1
  have hmax : unionOrderHom (0 : Fin 3) 1 2 (minSubset (by decide), minSubset (by decide)) =
      maxSubset (by decide) := by
    apply SubsetPoset.ext
    ext k
    change k ∈ ({0, 1} : Set (Fin 3)) ∪ {1, 2} ↔ k ∈ Set.Icc (0 : Fin 3) 2
    fin_cases k <;> simp
  refine ⟨hlt, hmax, ?_, ?_⟩
  · have hnot : (1 : Fin 3) ∉ (minSubset (i := (0 : Fin 3)) (j := 2) (by decide)).carrier := by
      simp [minSubset]
    exact ite_eq_right hnot
  · have hmem : (1 : Fin 3) ∈
        (unionOrderHom (0 : Fin 3) 1 2 (minSubset (by decide), minSubset (by decide))).carrier :=
      Or.inl (by simp [minSubset])
    exact ite_eq_left hmem

/-- Explicit non-degenerate `1`-simplex in `Map_{ℭ[Δ²]}(0, 2)` from `{0, 2}` to `{0, 1, 2}`. -/
example :
    ∃ e : (vertex.{0} (0 : Fin 3) ⟶[SSet.{0}] vertex.{0} (2 : Fin 3)) _⦋1⦌,
      e ∈ (vertex.{0} (0 : Fin 3) ⟶[SSet.{0}] vertex.{0} (2 : Fin 3)).nonDegenerate 1 ∧
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
        endpointVertex.{0} (i := (0 : Fin 3)) (j := 2) (by decide) ∧
      stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
        lift (endpointVertex.{0} (i := (0 : Fin 3)) (j := 1) (by decide))
             (endpointVertex.{0} (i := (1 : Fin 3)) (j := 2) (by decide)) ≫
          eComp SSet.{0} (vertex.{0} (0 : Fin 3)) (vertex.{0} 1) (vertex.{0} 2) ∧
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e ≠
        stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e :=
  ⟨_, nonDegenerateEdge_of_lt_lt (i := (0 : Fin 3)) (j := 1) (k := 2) (by decide) (by decide)⟩

/-- `comparisonFunctor 2` collapses both `{0, 2}` and `{0, 1, 2}` to the unique arrow `0 ≤ 2`
while inducing a weak homotopy equivalence on `Map_{ℭ[Δ²]}(0, 2)`. -/
example :
    simplicialGeometricWeakEquivalences
      ((comparisonFunctor.{0} 2).map (vertex (0 : Fin 3)) (vertex 2)) ∧
    ((comparisonFunctor.{0} 2).map (vertex (0 : Fin 3)) (vertex 2)).app (op ⦋0⦌)
        (nerveEquiv.symm (thickeningEndpointPath (ULift.up (0 : Fin 3)) (ULift.up 2) (by decide))) =
      ((comparisonFunctor.{0} 2).map (vertex (0 : Fin 3)) (vertex 2)).app (op ⦋0⦌)
        (nerveEquiv.symm
          ((thickeningEndpointPath (ULift.up (0 : Fin 3)) (ULift.up 1) (by decide) :
              vertex.{0} (0 : Fin 3) ⟶ vertex 1) ≫
            (thickeningEndpointPath (ULift.up (1 : Fin 3)) (ULift.up 2) (by decide) :
              vertex.{0} (1 : Fin 3) ⟶ vertex 2))) := by
  refine ⟨comparisonFunctor_map_weakEquivalence (0 : Fin 3) 2, ?_⟩
  exact (thickeningToOrdinal_map_app (vertex.{0} (0 : Fin 3)) (vertex 2) _ _).trans
    (thickeningToOrdinal_map_app (vertex.{0} (0 : Fin 3)) (vertex 2) _ _).symm

/-! ### 2. Positive `2`-cube witness: `n = 3`, `(i, j) = (0, 3)` -/

example : Fintype.card (SubsetPoset (0 : Fin 4) 3) = 4 := by
  simpa using card_subsetPoset_of_lt (i := (0 : Fin 4)) (j := 3) (by decide)

example :
    let viaOne : SubsetPoset (0 : Fin 4) 3 :=
      unionOrderHom (0 : Fin 4) 1 3 (minSubset (by decide), minSubset (by decide))
    let viaTwo : SubsetPoset (0 : Fin 4) 3 :=
      unionOrderHom (0 : Fin 4) 2 3 (minSubset (by decide), minSubset (by decide))
    ¬ viaOne ≤ viaTwo ∧ ¬ viaTwo ≤ viaOne ∧
      minSubset (by decide) < viaOne ∧ viaOne < maxSubset (by decide) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : Fin 4) ∈
        (unionOrderHom (0 : Fin 4) 2 3 (minSubset (by decide), minSubset (by decide))).carrier :=
      h (Or.inl (by simp [minSubset]))
    change (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) ∪ {2, 3} at h1
    simp at h1
  · intro h
    have h2 : (2 : Fin 4) ∈
        (unionOrderHom (0 : Fin 4) 1 3 (minSubset (by decide), minSubset (by decide))).carrier :=
      h (Or.inl (by simp [minSubset]))
    change (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) ∪ {1, 3} at h2
    simp at h2
  · refine lt_of_le_of_ne (minSubset_isBot _ _) ?_
    intro h
    have h1 : (1 : Fin 4) ∈ (minSubset (i := (0 : Fin 4)) (j := 3) (by decide)).carrier := by
      rw [h]
      exact Or.inl (by simp [minSubset])
    simp [minSubset] at h1
  · refine lt_of_le_of_ne (maxSubset_isTop _ _) ?_
    intro h
    have h2 : (2 : Fin 4) ∈
        (unionOrderHom (0 : Fin 4) 1 3 (minSubset (by decide), minSubset (by decide))).carrier := by
      rw [h]
      exact ⟨by decide, by decide⟩
    change (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) ∪ {1, 3} at h2
    simp at h2

/-! ### 3. Negative and boundary witnesses -/

/-- Negative witness: `Map_{ℭ[Δ²]}(2, 0)` and `P_{2, 0}` are empty in every simplicial degree. -/
example :
    IsEmpty (SubsetPoset (2 : Fin 3) 0) ∧
    (∀ d : SimplexCategoryᵒᵖ,
      IsEmpty ((vertex.{0} (2 : Fin 3) ⟶[SSet.{0}] vertex.{0} (0 : Fin 3)).obj d)) ∧
    Nonempty (IsInitial
      (CoherentSimplexHomSpaces.realizedVertex.{0} (2 : Fin 3) ⟶[SSet.{0}]
        CoherentSimplexHomSpaces.realizedVertex.{0} (0 : Fin 3))) :=
  ⟨isEmpty_subsetPoset_of_lt (by decide),
   fun d ↦ isEmpty_hom_of_lt (by decide) d,
   ⟨realizedHom_isInitial_of_lt (by decide)⟩⟩

/-- Boundary witnesses: `P_{1, 1}` and `P_{0, 1}` are singletons and degenerate composition
agrees with the direct endpoint vertex. -/
example :
    Fintype.card (SubsetPoset (1 : Fin 3) 1) = 1 ∧
    Fintype.card (SubsetPoset (0 : Fin 3) 1) = 1 ∧
    lift (endpointVertex.{0} (i := (0 : Fin 3)) (j := 0) le_rfl)
         (endpointVertex.{0} (i := (0 : Fin 3)) (j := 1) (by decide)) ≫
      eComp SSet.{0} (vertex.{0} (0 : Fin 3)) (vertex.{0} 0) (vertex.{0} 1) =
      endpointVertex.{0} (i := (0 : Fin 3)) (j := 1) (by decide) := by
  refine ⟨?_, ?_, (endpointVertex_comp_eq_iff (i := (0 : Fin 3)) (j := 0) (k := 1)
    le_rfl (by decide)).mpr (Or.inl rfl)⟩
  · exact @Fintype.card_unique _ (unique_subsetPoset_self (1 : Fin 3)) _
  · simpa using card_subsetPoset_of_lt (i := (0 : Fin 3)) (j := 1) (by decide)

/-! ### 4. Cosimplicial cofibrant replacement witness -/

example :
    ∃ (M : ModelCategory SmallSimplicialCategory.{0})
      (N : ModelCategory (SimplexCategory ⥤ SmallSimplicialCategory.{0})),
      (letI := N
       IsCofibrant cosimplicialThickening.{0} ∧
       WeakEquivalence cosimplicialAugmentation.{0}) ∧
      (letI := M
       Cofibration (ReedyCategory.relativeLatchingMap (initial.to cosimplicialThickening.{0})
         simplexReedyCategory ⦋2⦌)) ∧
      Nonempty (Arrow.mk (ReedyCategory.latchingMap cosimplicialThickening.{0}
          simplexReedyCategory ⦋2⦌) ≅
        Arrow.mk (coherentRealization.{0}.map (SSet.boundary 2).ι)) := by
  obtain ⟨M, N, _, ⟨_, _, _, hcof, hweq⟩, hreedy⟩ :=
    exists_cosimplicialModelCategory_cofibrantReplacement.{0}
  exact ⟨M, N, ⟨hcof, hweq⟩, hreedy 2, ⟨cosimplicialThickening_latchingMapIso.{0} 2⟩⟩

end HigherToposTheory.CoherentSimplexHomSpacesExamples
