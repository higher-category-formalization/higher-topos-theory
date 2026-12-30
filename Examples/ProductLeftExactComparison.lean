module

import HigherToposTheory.Chapter7.ProductLeftExactComparison
import all Examples.ProductFiniteLimits

/-!
A moving instance of the comparison functor `[C × D, X] → [C, X] × [D, X]` from the proof
of **HTT Lemma 7.3.3.5**, with `C = D = X = Δ[1]` (the nerve of `{0 < 1}`, which admits
finite limits and has final object `1`).

* The pointwise meet `min : Δ[1] × Δ[1] → Δ[1]` is a vertex of `[Δ[1] × Δ[1], Δ[1]]`, and
  both components of its image under the comparison functor are the identity of `Δ[1]`,
  a nonconstant functor.
* The pointwise join `max` is not a vertex of `[Δ[1] × Δ[1], Δ[1]]`, so the full
  subcategory of left exact functors is proper.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.ProductLeftExactComparison

open HigherToposTheory.Examples.ProductFiniteLimits

noncomputable section

private abbrev v1' : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

/-- The meet functor as a vertex of `[Δ[1] × Δ[1], Δ[1]]`. -/
def minVertex : (leftExactFunctors ((Δ[1] : SSet.{0}) ⊗ Δ[1]) Δ[1] : SSet.{0}) _⦋0⦌ :=
  ⟨(functorSimplicialSetVertexEquiv _ _).symm minMap, by
    rw [mem_leftExactFunctors_iff, Equiv.apply_symm_apply]
    exact isLeftExact_minMap⟩

/-- The join functor is not left exact, so it is not a vertex of `[Δ[1] × Δ[1], Δ[1]]`. -/
theorem maxMap_not_mem_leftExactFunctors :
    (functorSimplicialSetVertexEquiv _ _).symm maxMap ∉
      (leftExactFunctors ((Δ[1] : SSet.{0}) ⊗ Δ[1]) Δ[1]).obj (op ⦋0⦌) := by
  rw [mem_leftExactFunctors_iff, Equiv.apply_symm_apply]
  exact not_isLeftExact_maxMap.2.1

private theorem minMap_sliceLeft : productSliceLeft (Δ[1] : SSet.{0}) v1' ≫ minMap = 𝟙 _ := by
  apply deltaOne_hom_ext
  intro v
  rcases deltaOne_vertex_cases v with rfl | rfl <;>
    exact stdSimplex.obj₀Equiv.injective rfl

private theorem minMap_sliceRight : productSliceRight v1' (Δ[1] : SSet.{0}) ≫ minMap = 𝟙 _ := by
  apply deltaOne_hom_ext
  intro v
  rcases deltaOne_vertex_cases v with rfl | rfl <;>
    exact stdSimplex.obj₀Equiv.injective rfl

/-- Both components of the comparison functor at the meet are the identity of `Δ[1]`. -/
theorem productLeftExactRestriction_minVertex :
    functorSimplicialSetVertexEquiv _ _
        (((productLeftExactRestriction admitsFiniteColimits_op_deltaOne
          admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1 Δ[1]).app (op ⦋0⦌)
            minVertex).1).val = 𝟙 (Δ[1] : SSet.{0}) ∧
    functorSimplicialSetVertexEquiv _ _
        (((productLeftExactRestriction admitsFiniteColimits_op_deltaOne
          admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1 Δ[1]).app (op ⦋0⦌)
            minVertex).2).val = 𝟙 (Δ[1] : SSet.{0}) := by
  rw [productLeftExactRestriction_fst_vertex, productLeftExactRestriction_snd_vertex]
  change productSliceLeft _ v1' ≫ functorSimplicialSetVertexEquiv _ _
      ((functorSimplicialSetVertexEquiv _ _).symm minMap) = _ ∧
    productSliceRight v1' _ ≫ functorSimplicialSetVertexEquiv _ _
      ((functorSimplicialSetVertexEquiv _ _).symm minMap) = _
  rw [Equiv.apply_symm_apply]
  exact ⟨minMap_sliceLeft, minMap_sliceRight⟩

/-- The identity of `Δ[1]` is nonconstant: its two vertices are distinct. -/
theorem deltaOne_vertices_ne :
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≠ v1' := by
  intro h
  exact absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)

end

end HigherToposTheory.Examples.ProductLeftExactComparison
