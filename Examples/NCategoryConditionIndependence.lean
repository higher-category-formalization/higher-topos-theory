module

import HigherToposTheory.Chapter2.NCategoryConditionIndependence

/-!
# Examples for HTT Definition 2.3.4.1 / Proposition 2.3.4.5 condition independence (Hub #1831)

Exercises both Kan-complex independence witnesses (`triangleLabeling` and `edgeLabeling`) from
`HigherToposTheory.Chapter2.NCategoryConditionIndependence` against `IsNCategory 1`,
`nerveAdjunction.unit`, `IsHomotopicRelOver`, non-discrete nerves (`nerve (Fin 2)` and
`coherentIso`), and a positive `1`-category contrast (`nerve (Fin 2)` and `coherentIso`) where
both conditions hold and the nerve-adjunction unit is an isomorphism.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.NCategoryConditionIndependence
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace NCategoryConditionIndependenceExamples

noncomputable section

/-! ### 1. Witness 1 (`triangleLabeling`): Condition (1) holds, Condition (2) fails -/

/-- `triangleLabeling` is a Kan complex whose vertices and edges are unique (with sole edge `σ₀`),
whose nerve-adjunction unit is bijective in degrees `0` and `1`, whose boundary restrictions are
bijective for `m > 2` (checked at `m = 3`), yet which fails Condition (2) via two distinct
triangles (`degenerateTriangle` degenerate, `nondegenerateTriangle` nondegenerate) sharing the
same boundary `∂Δ²`, fails `IsNCategory 1`, and has non-monomorphic / non-isomorphic
nerve-adjunction unit. -/
example :
    triangleLabeling.{u}.KanComplex ∧
    (∀ e : triangleLabeling.{u} _⦋1⦌, e = triangleLabeling.{u}.σ 0 default) ∧
    Function.Bijective ((nerveAdjunction.unit.app triangleLabeling.{u}).app (op ⦋0⦌)) ∧
    Function.Bijective ((nerveAdjunction.unit.app triangleLabeling.{u}).app (op ⦋1⦌)) ∧
    Function.Bijective (fun σ : Δ[3] ⟶ triangleLabeling.{u} ↦
      (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).ι ≫ σ) ∧
    SSet.yonedaEquiv degenerateTriangle.{u} ∈ triangleLabeling.{u}.degenerate 2 ∧
    SSet.yonedaEquiv nondegenerateTriangle.{u} ∈ triangleLabeling.{u}.nonDegenerate 2 ∧
    degenerateTriangle.{u} ≠ nondegenerateTriangle.{u} ∧
    (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ degenerateTriangle.{u} =
      (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ nondegenerateTriangle.{u} ∧
    ¬ IsNCategory 1 triangleLabeling.{u} ∧
    ¬ Mono (nerveAdjunction.unit.app triangleLabeling.{u}) ∧
    ¬ IsIso (nerveAdjunction.unit.app triangleLabeling.{u}) :=
  ⟨inferInstance, triangleLabeling_edge_eq_σ,
    bijective_nerveAdjunction_unit_triangleLabeling_zero,
    bijective_nerveAdjunction_unit_triangleLabeling_one,
    bijective_boundary_ι_comp_triangleLabeling (by decide),
    degenerateTriangle_mem_degenerate, nondegenerateTriangle_mem_nonDegenerate,
    degenerateTriangle_ne_nondegenerateTriangle, boundary_comp_degenerateTriangle_eq,
    not_isNCategory_one_triangleLabeling,
    not_mono_nerveAdjunction_unit_triangleLabeling,
    not_isIso_nerveAdjunction_unit_triangleLabeling⟩

/-- Every simplicial map from `triangleLabeling` into the non-discrete nerve `nerve (Fin 2)`
identifies `degenerateTriangle` and `nondegenerateTriangle` and fails to be a monomorphism. -/
example (f : triangleLabeling.{0} ⟶ nerve (Fin 2)) :
    degenerateTriangle.{0} ≫ f = nondegenerateTriangle.{0} ≫ f ∧ ¬ Mono f :=
  ⟨triangleLabeling_map_nerve_eq f, not_mono_to_nerve_triangleLabeling f⟩

/-! ### 2. Witness 2 (`edgeLabeling`): Condition (2) holds, Condition (1) fails -/

/-- `edgeLabeling` is a Kan complex with bijective boundary restriction for every `m > 1` (checked
at `m = 2` and `m = 3`), satisfying Condition (2) for `n = 1`, yet carrying two distinct
nondegenerate loops (`loopOne`, `loopTwo`) joined by `loopHomotopyCylinder : Δ¹ ⊗ Δ¹ ⟶ edgeLabeling`
with exact endpoint, boundary, and degenerate vertex-strand (`σ₀`) equations, refuting
Condition (1), `IsNCategory 1`, and injectivity/isomorphism of `nerveAdjunction.unit`. -/
example :
    edgeLabeling.{u}.KanComplex ∧
    Function.Bijective (fun σ : Δ[2] ⟶ edgeLabeling.{u} ↦
      (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ σ) ∧
    Function.Bijective (fun σ : Δ[3] ⟶ edgeLabeling.{u} ↦
      (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).ι ≫ σ) ∧
    SSet.yonedaEquiv loopOne.{u} ∈ edgeLabeling.{u}.nonDegenerate 1 ∧
    SSet.yonedaEquiv loopTwo.{u} ∈ edgeLabeling.{u}.nonDegenerate 1 ∧
    loopOne.{u} ≠ loopTwo.{u} ∧
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopOne.{u} =
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopTwo.{u} ∧
    ι₀ ≫ loopHomotopyCylinder.{u} = loopOne.{u} ∧
    ι₁ ≫ loopHomotopyCylinder.{u} = loopTwo.{u} ∧
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ loopHomotopyCylinder.{u} =
      fst _ _ ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopOne.{u} ∧
    (∀ b : (Δ[1] : SSet.{u}) _⦋0⦌,
      cylinderEdge loopHomotopyCylinder.{u} b = edgeLabeling.{u}.σ 0 default) ∧
    IsHomotopicRelOver (terminal.from edgeLabeling.{u})
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ loopOne.{u})
      (loopOne.{u} ≫ terminal.from edgeLabeling.{u})
      loopOne.{u} loopTwo.{u} ∧
    ¬ IsNCategory 1 edgeLabeling.{u} ∧
    ¬ Mono (nerveAdjunction.unit.app edgeLabeling.{u}) ∧
    ¬ IsIso (nerveAdjunction.unit.app edgeLabeling.{u}) :=
  ⟨inferInstance,
    bijective_boundary_ι_comp_edgeLabeling (by decide),
    bijective_boundary_ι_comp_edgeLabeling (by decide),
    loopOne_mem_nonDegenerate, loopTwo_mem_nonDegenerate,
    loopOne_ne_loopTwo, boundary_comp_loopOne_eq,
    ι₀_comp_loopHomotopyCylinder, ι₁_comp_loopHomotopyCylinder,
    boundary_whiskerRight_comp_loopHomotopyCylinder,
    cylinderEdge_loopHomotopyCylinder,
    isHomotopicRelOver_loopOne_loopTwo,
    not_isNCategory_one_edgeLabeling,
    not_mono_nerveAdjunction_unit_edgeLabeling,
    not_isIso_nerveAdjunction_unit_edgeLabeling⟩

/-- Every simplicial map from `edgeLabeling` into the non-discrete nerve `nerve (Fin 2)`
identifies `loopOne` and `loopTwo` and fails to be a monomorphism. -/
example (f : edgeLabeling.{0} ⟶ nerve (Fin 2)) :
    loopOne.{0} ≫ f = loopTwo.{0} ≫ f ∧ ¬ Mono f :=
  ⟨edgeLabeling_map_nerve_eq f, not_mono_to_nerve_edgeLabeling f⟩

/-! ### 3. Positive contrast: genuine non-discrete `1`-categories satisfy both conditions -/

/-- Positive contrast on the non-discrete nerve `nerve (ULift.{u} (Fin 2))`: both printed
conditions of Definition 2.3.4.1 hold (`IsNCategory 1`), the nerve-adjunction unit is an
isomorphism (Proposition 2.3.4.5), and boundary restriction in degree `3` is bijective. -/
example :
    IsNCategory 1 (nerve (ULift.{u} (Fin 2))) ∧
    IsIso (nerveAdjunction.unit.app (nerve (ULift.{u} (Fin 2)))) ∧
    Function.Bijective (fun σ : Δ[3] ⟶ nerve (ULift.{u} (Fin 2)) ↦
      (∂Δ[3] : (Δ[3] : SSet.{u}).Subcomplex).ι ≫ σ) := by
  have h1 : IsNCategory 1 (nerve (ULift.{u} (Fin 2))) := isNCategory_one_nerve _
  exact ⟨h1, h1.isIso_nerveAdjunction_unit, h1.bijective_boundary_ι_comp (by norm_num)⟩

/-- Positive contrast on the walking isomorphism `coherentIso.{u}` (non-trivial `1`-category that
is not a `0`-category): both conditions hold for `n = 1` and its nerve-adjunction unit is an
isomorphism. -/
example :
    IsNCategory 1 coherentIso.{u} ∧
    ¬ IsNCategory 0 coherentIso.{u} ∧
    IsIso (nerveAdjunction.unit.app coherentIso.{u}) := by
  have h1 : IsNCategory 1 coherentIso.{u} := isNCategory_one_nerve _
  exact ⟨h1, not_isNCategory_zero_coherentIso, h1.isIso_nerveAdjunction_unit⟩

/-! ### 4. Combined existential independence summaries at symbolic universe `u` -/

example :
    (∃ (X : SSet.{u}), X.KanComplex ∧
      (∀ (k : ℕ), (k : ℤ) = 1 → ∀ σ σ' : Δ[k] ⟶ X,
        IsHomotopicRelOver (terminal.from X) (boundary k).ι
          ((boundary k).ι ≫ σ) (σ ≫ terminal.from X) σ σ' → σ = σ') ∧
      ¬ (∀ (m : ℕ), (1 : ℤ) < m → ∀ σ σ' : Δ[m] ⟶ X,
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ =
          (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ' → σ = σ') ∧
      ¬ IsNCategory 1 X ∧ ¬ Mono (nerveAdjunction.unit.app X)) ∧
    (∃ (Y : SSet.{u}), Y.KanComplex ∧
      (∀ (m : ℕ), (1 : ℤ) < m → ∀ σ σ' : Δ[m] ⟶ Y,
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ =
          (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι ≫ σ' → σ = σ') ∧
      ¬ (∀ (k : ℕ), (k : ℤ) = 1 → ∀ σ σ' : Δ[k] ⟶ Y,
        IsHomotopicRelOver (terminal.from Y) (boundary k).ι
          ((boundary k).ι ≫ σ) (σ ≫ terminal.from Y) σ σ' → σ = σ') ∧
      ¬ IsNCategory 1 Y ∧ ¬ Mono (nerveAdjunction.unit.app Y)) :=
  ⟨exists_kanComplex_condition1_not_condition2.{u},
    exists_kanComplex_condition2_not_condition1.{u}⟩

end

end NCategoryConditionIndependenceExamples
