module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Relative cells of the required dimension for realization connectivity

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697).
A simplicial monomorphism surjective in degrees at most `n` attaches only
cells of dimension greater than `n`. This is the skeletal lifting step for
the comparison of realizations.
-/

public section

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

/-- The boundary generators in dimensions strictly above the cutoff. -/
def boundaryAbove (n : ℕ) : MorphismProperty SSet.{u} :=
  ofHoms (fun d : { d : ℕ // n < d } ↦ (∂Δ[d.1] : (Δ[d.1] : SSet.{u}).Subcomplex).ι)

theorem boundaryAbove_rlp_iff {A B : SSet.{u}} (p : A ⟶ B) (n : ℕ) :
    (boundaryAbove n).rlp p ↔
      ∀ d : ℕ, n < d → HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι p := by
  constructor
  · intro h d hd
    apply h
    unfold boundaryAbove
    exact ofHoms.mk (⟨d, hd⟩ : { d : ℕ // n < d })
  · intro h X Y f hf
    obtain ⟨⟨d, hd⟩⟩ := hf
    exact h d hd

/-- The relative cell complex of the actual monomorphism has no low cells
when that morphism is onto in the low simplex degrees. -/
theorem hasLiftingProperty_of_surjective_through {X Y A B : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (p : A ⟶ B) (n : ℕ)
    (hi : ∀ d : ℕ, d ≤ n → Function.Surjective (i.app (op ⦋d⦌)))
    (hp : ∀ d : ℕ, n < d → HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι p) :
    HasLiftingProperty i p := by
  refine transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u}
    (boundaryAbove n) ℕ i ⟨(relativeCellComplexOfMono i).transfiniteCompositionOfShape' ?_⟩
    p ((boundaryAbove_rlp_iff p n).2 hp)
  intro c
  let cell : relativeCellComplexOfMono.Cell i c.j := c.k
  have h : n < c.j := by
    by_contra hn
    exact cell.notMem (hi c.j (Nat.le_of_not_gt hn) cell.simplex)
  unfold boundaryAbove
  exact ofHoms.mk (⟨c.j, h⟩ : { d : ℕ // n < d })

end HigherToposTheory.RealizationConnectivity
