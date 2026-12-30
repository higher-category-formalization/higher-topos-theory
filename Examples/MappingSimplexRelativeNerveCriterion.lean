module

import HigherToposTheory.Chapter3.MappingSimplexRelativeNerveCriterion

/-!
# Examples for HTT Remark 3.2.5.3 erratum repair and strict-isomorphism criterion

Exercises `HigherToposTheory.Chapter3.MappingSimplexRelativeNerveCriterion` from
a normal downstream `module` with narrow imports (and zero `import all`):

1. **Corrected comparison, naturality, and fiberwise isomorphism**: exercises
   `covariantMappingSimplexToRelativeNerve_naturality`,
   `isIso_covariantMappingSimplexFiberComparison_relativeNerve`, and the public
   characterizing equations `covariantMappingSimplexToRelativeNerve_app_base`
   and `covariantMappingSimplexToRelativeNerve_app_value` on a non-identity
   morphism of one-arrow diagrams.
2. **Printed-direction refutation (Hub #3384)**: invokes
   `not_injective_vertexOne_of_over_deltaOne`,
   `no_degreeZero_injective_relativeNerve_to_covariantMappingSimplex`,
   `no_fiberwiseIso_relativeNerve_to_covariantMappingSimplex`, the structural
   identifications `relativeNerve_initialVertexArrow_iso` (`≅ Δ[2]`) and
   `covariantMappingSimplex_initialVertexArrow_iso` (`≅ Λ[2, 1]`),
   `covariantMappingSimplexToRelativeNerve_initialVertexArrow_eq_horn`, and
   `not_isIso_covariantMappingSimplexToRelativeNerve_initialVertexArrow`.
3. **Positive controls for `@Yonoha`'s exact strict-isomorphism criterion**:
   - Isomorphism control (`𝟙 Δ[2]`),
   - Non-surjective, non-isomorphism summand inclusion
     `coprod.inl : Δ[1] ⟶ Δ[1] ⨿ Δ[0]` (confirming both strict isomorphism
     and `¬ IsIso coprod.inl`, plus extracting unique initial-vertex lifts and
     bijectivity on mixed charts via `relativeNerveMixedFiberEquiv_comparison`),
   - Non-monomorphic 2-sheeted fold
     `coprod.desc (𝟙 Δ[1]) (𝟙 Δ[1]) : Δ[1] ⨿ Δ[1] ⟶ Δ[1]` (confirming both
     strict isomorphism and `¬ Mono fold`).
4. **Degree-1 insufficiency negative control (`@Yonoha`,
   Hub #3384#issuecomment-7942660438)**: exercises `boundaryTwoInclusion`
   (`∂Δ[2] ↪ Δ[2]`), confirming bijectivity at `α = (0, 1)` (`6 → 6`), failure
   of surjectivity at `α = (0, 0, 1)` (`9 → 10`) with explicit missing element
   `boundaryTwoMissingElement = (face 01, 𝟙 ⦋2⦌)`, and
   `not_isIso_covariantMappingSimplexToRelativeNerve_boundaryTwo`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.MappingSimplexRelativeNerveCriterion
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.MappingSimplexRelativeNerveCriterion

universe u

/-! ### 1. Naturality and vertex-fiber isomorphism on a non-identity diagram morphism -/

/-- A non-identity natural transformation from `arrowDiagram (𝟙 Δ[1])` to
`arrowDiagram (coprod.inl : Δ[1] ⟶ Δ[1] ⨿ Δ[0])` acting as `𝟙 Δ[1]` at `0`
and `coprod.inl` at `1`. -/
noncomputable def movingArrowDiagramNatTrans :
    arrowDiagram (𝟙 (Δ[1] : SSet.{u})) ⟶
      arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]) where
  app
    | ⟨0, _⟩ => 𝟙 Δ[1]
    | ⟨1, _⟩ => coprod.inl
  naturality {i j} a :=
    match i, j, a with
    | ⟨0, _⟩, ⟨0, _⟩, _ => by
      change 𝟙 (Δ[1] : SSet.{u}) ≫ 𝟙 (Δ[1] : SSet.{u}) =
        𝟙 (Δ[1] : SSet.{u}) ≫ 𝟙 (Δ[1] : SSet.{u})
      rfl
    | ⟨0, _⟩, ⟨1, _⟩, _ => by
      change 𝟙 (Δ[1] : SSet.{u}) ≫ (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]) =
        𝟙 (Δ[1] : SSet.{u}) ≫ coprod.inl
      rfl
    | ⟨1, _⟩, ⟨1, _⟩, _ => by
      change 𝟙 (Δ[1] : SSet.{u}) ≫ (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]) =
        coprod.inl ≫ 𝟙 ((Δ[1] : SSet.{u}) ⨿ Δ[0])
      simp
    | ⟨1, _⟩, ⟨0, _⟩, a => absurd (show (1 : ℕ) ≤ 0 from a.le) (Nat.not_succ_le_zero 0)

example :
    covariantMappingSimplexDiagramMap movingArrowDiagramNatTrans.{u} ≫
      covariantMappingSimplexToRelativeNerve
        (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0])) =
    covariantMappingSimplexToRelativeNerve (arrowDiagram (𝟙 (Δ[1] : SSet.{u}))) ≫
      relativeNerveMap (Functor.whiskerLeft
        (ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).monotone.functor
        movingArrowDiagramNatTrans.{u}) :=
  covariantMappingSimplexToRelativeNerve_naturality movingArrowDiagramNatTrans.{u}

example (i : Fin 2) :
    IsIso (covariantMappingSimplexFiberComparison
      initialVertexArrowDiagram.{u}
      (relativeNerveOrdinalProjection initialVertexArrowDiagram.{u})
      (covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u})
      (covariantMappingSimplexToRelativeNerve_projection initialVertexArrowDiagram.{u}) i) :=
  isIso_covariantMappingSimplexFiberComparison_relativeNerve initialVertexArrowDiagram.{u} i

example (z : (Δ[1] : SSet.{u}) _⦋2⦌) (j : Fin 3) :
    ((covariantMappingSimplexToRelativeNerve
        (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]))).app (op ⦋2⦌)
      ⟨mixedBaseSimplex (show 1 < 2 by decide), z⟩).value j ≫
      eqToHom (congrArg (fun b : ComposableArrows (ULift.{u} (Fin 2)) 2 ↦
        (relativeNerveOrdinalDiagram
          (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]))).obj (b.obj j))
        (covariantMappingSimplexToRelativeNerve_app_base
          (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]))
          (op ⦋2⦌) (mixedBaseSimplex (show 1 < 2 by decide)) z)) =
    SSet.stdSimplex.map (RelativeNerve.prefixInclusion (Nat.le_of_lt_succ j.isLt)) ≫
      SSet.yonedaEquiv.symm z ≫
      (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0])).map
        (homOfLE ((mixedBaseSimplex (show 1 < 2 by decide)).toOrderHom.monotone (Fin.zero_le j))) :=
  covariantMappingSimplexToRelativeNerve_app_value
    (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]))
    (op ⦋2⦌) (mixedBaseSimplex (show 1 < 2 by decide)) z j

/-! ### 2. Refutation of the printed Remark 3.2.5.3 direction (Hub #3384) -/

example
    (g : relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ⟶
      covariantMappingSimplex initialVertexArrowDiagram.{u})
    (hg : g ≫ covariantMappingSimplexProjection _ = relativeNerveOrdinalProjection _) :
    g.app (op ⦋0⦌) (initialVertexRefutationVertex.{u} 0) =
      g.app (op ⦋0⦌) (initialVertexRefutationVertex.{u} 1) :=
  not_injective_vertexOne_of_over_deltaOne g hg

example :
    ¬ ∃ (g : relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ⟶
        covariantMappingSimplex initialVertexArrowDiagram.{u})
        (hg : g ≫ covariantMappingSimplexProjection _ = relativeNerveOrdinalProjection _),
        ∀ i : Fin 2, IsIso (vertexFiberOverMap
          (relativeNerveOrdinalProjection initialVertexArrowDiagram.{u})
          (covariantMappingSimplexProjection initialVertexArrowDiagram.{u}) g hg i) :=
  no_fiberwiseIso_relativeNerve_to_covariantMappingSimplex.{u}

example :
    ¬ ∃ (g : relativeNerve (relativeNerveOrdinalDiagram initialVertexArrowDiagram.{u}) ⟶
        covariantMappingSimplex initialVertexArrowDiagram.{u}),
        g ≫ covariantMappingSimplexProjection _ = relativeNerveOrdinalProjection _ ∧
        Function.Injective (g.app (op ⦋0⦌)) :=
  no_degreeZero_injective_relativeNerve_to_covariantMappingSimplex.{u}

example :
    covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u} ≫
      relativeNerve_initialVertexArrow_iso.{u}.hom =
    covariantMappingSimplex_initialVertexArrow_iso.{u}.hom ≫
      (Λ[2, (1 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).ι :=
  covariantMappingSimplexToRelativeNerve_initialVertexArrow_eq_horn.{u}

example :
    ¬ IsIso (covariantMappingSimplexToRelativeNerve initialVertexArrowDiagram.{u}) :=
  not_isIso_covariantMappingSimplexToRelativeNerve_initialVertexArrow.{u}

/-! ### 3. Positive controls for `@Yonoha`'s exact strict-isomorphism criterion -/

/-- Positive control 1: identity on `Δ[2]`. -/
example :
    IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram (𝟙 (Δ[2] : SSet.{u})))) :=
  isIso_covariantMappingSimplexToRelativeNerve_of_isIso (𝟙 (Δ[2] : SSet.{u}))

/-- Positive control 2: non-surjective summand inclusion `Δ[1] ⟶ Δ[1] ⨿ Δ[0]`
is not an isomorphism, yet induces a strict isomorphism `M^op ≅ N_f([1])`,
bijective mixed charts in all degrees, and unique initial-vertex lifts. -/
example :
    ¬ IsIso (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]) ∧
    IsIso (covariantMappingSimplexToRelativeNerve
      (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]))) ∧
    Function.Bijective (mixedChartMap (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0])
      (show 1 ≤ 2 by decide)) :=
  ⟨not_isIso_coprod_inl_deltaOne_deltaZero.{u},
   isIso_covariantMappingSimplexToRelativeNerve_coprod_inl Δ[1] Δ[0],
   (isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_mixedChart _).mp
     (isIso_covariantMappingSimplexToRelativeNerve_coprod_inl Δ[1] Δ[0]) (show 1 < 2 by decide)⟩

/-- Downstream usability of `relativeNerveMixedFiberEquiv` and
`relativeNerveMixedFiberEquiv_comparison` without `import all`. -/
example (z : (Δ[1] : SSet.{u}) _⦋2⦌) :
    relativeNerveMixedFiberEquiv (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0])
      (show 1 < 2 by decide)
      ⟨(covariantMappingSimplexToRelativeNerve
          (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]))).app (op ⦋2⦌)
        ⟨mixedBaseSimplex (show 1 < 2 by decide), z⟩,
        covariantMappingSimplexToRelativeNerve_app_base
          (arrowDiagram (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0]))
          (op ⦋2⦌) (mixedBaseSimplex (show 1 < 2 by decide)) z⟩ =
    mixedChartMap (coprod.inl : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⨿ Δ[0])
      (show 1 ≤ 2 by decide) z :=
  relativeNerveMixedFiberEquiv_comparison _ (show 1 < 2 by decide) z

/-- Positive control 3: non-monomorphic 2-sheeted fold `Δ[1] ⨿ Δ[1] ⟶ Δ[1]`
is not a monomorphism, yet induces a strict isomorphism `M^op ≅ N_f([1])`. -/
example :
    ¬ Mono (coprod.desc (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) ∧
    IsIso (covariantMappingSimplexToRelativeNerve
      (arrowDiagram (coprod.desc (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])))) ∧
    ∀ (k : ℕ), 1 ≤ k →
      Function.Bijective (initialVertexChartMap
        (coprod.desc (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) k) :=
  ⟨not_mono_coprod_fold_deltaOne.{u},
   isIso_covariantMappingSimplexToRelativeNerve_coprod_fold Δ[1],
   (isIso_covariantMappingSimplexToRelativeNerve_arrowDiagram_iff_initialVertex _).mp
     (isIso_covariantMappingSimplexToRelativeNerve_coprod_fold Δ[1])⟩

/-! ### 4. `@Yonoha`'s degree-1 insufficiency negative control (`∂Δ[2] ↪ Δ[2]`) -/

/-- Exact enumeration and missing witness `(face 01, 𝟙 ⦋2⦌)` for `∂Δ[2] ↪ Δ[2]`:
`6 → 6` bijection at `α = (0, 1)`, `9 → 10` non-surjection at `α = (0, 0, 1)`,
refuting degree-1 sufficiency. -/
example :
    Function.Bijective (initialVertexChartMap boundaryTwoInclusion.{u} 1) ∧
    Nat.card ((∂Δ[2] : SSet.{u}) _⦋1⦌) = 6 ∧
    Nat.card (MixedChartPullback boundaryTwoInclusion.{u} (show 0 ≤ 1 by decide)) = 6 ∧
    Nat.card ((∂Δ[2] : SSet.{u}) _⦋2⦌) = 9 ∧
    Nat.card (MixedChartPullback boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide)) = 10 ∧
    boundaryTwoMissingElement.{u} ∉
      Set.range (mixedChartMap boundaryTwoInclusion.{u} (show 1 ≤ 2 by decide)) ∧
    ¬ IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram boundaryTwoInclusion.{u})) :=
  ⟨bijective_initialVertexChartMap_boundaryTwo_one.{u},
   card_boundaryTwo_one.{u},
   card_mixedChartPullback_boundaryTwo_zero_one.{u},
   card_boundaryTwo_two.{u},
   card_mixedChartPullback_boundaryTwo_one_two.{u},
   boundaryTwoMissingElement_notMem_range.{u},
   not_isIso_covariantMappingSimplexToRelativeNerve_boundaryTwo.{u}⟩

example :
    ∃ (X Y : SSet.{u}) (f : X ⟶ Y),
      Function.Bijective (initialVertexChartMap f 1) ∧
      ¬ IsIso (covariantMappingSimplexToRelativeNerve (arrowDiagram f)) :=
  exists_bijective_degreeOne_not_isIso_comparison.{u}

end HigherToposTheory.Examples.MappingSimplexRelativeNerveCriterion
