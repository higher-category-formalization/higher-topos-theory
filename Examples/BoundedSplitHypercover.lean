module

public import HigherToposTheory.Chapter7.BoundedSplitHypercover
public import Examples.HypercoverFiniteRefinement

/-!
# A moving bounded split hypercover refinement

On the open-set site of the discrete two-point space, the covering sieve has no
global vertex. A coded split hypercover from the fixed family solves the
original square and still has no global section.
-/

open CategoryTheory Opposite TopologicalSpace MonoidalCategory
open HigherToposTheory HypercoverFiniteRefinement
open HigherToposTheory.HypercoverFiniteRefinementExample
open scoped Simplicial

namespace HigherToposTheory.BoundedSplitHypercoverExample

open BoundedSplitHypercover

local notation "J" => Opens.grothendieckTopology Bool
local notation "X" => (⊤ : Opens Bool)

/-- The fixed family lifts the two-point covering square and the resulting refinement
has no section from the original representable. -/
public theorem twoOpen_refinement :
    ∃ (j : Index J X) (r : family J X j ⟶ G)
      (ℓ : presheafTensor (family J X j) Δ[0] ⟶ F),
      r ≫ 𝟙 G = j.val.aug ∧
      presheafTensorMapRight (family J X j) (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι ≫ ℓ =
        presheafTensorMapLeft r _ ≫ top₀ ∧
      ℓ ≫ f = presheafTensorMapLeft r Δ[0] ≫ bot₀ ∧
      IsEmpty (G ⟶ family J X j) := by
  obtain ⟨j, r, ℓ, haug, htop, hbot⟩ :=
    exists_representative_lift J (𝟙 G) StrictLocalLifting.StrictLocalAcyclic.id
      f f_strictLocalAcyclic _ top₀ bot₀ w₀
  refine ⟨j, r, ℓ, haug, htop, hbot, ⟨fun s => ?_⟩⟩
  let lift := presheafTensorMapLeft s Δ[0] ≫ ℓ
  exact not_small_top (((lift.app (op X)).app (op ⦋0⦌))
    (𝟙 X, SSet.stdSimplex.objEquiv.symm (𝟙 _))).down

end HigherToposTheory.BoundedSplitHypercoverExample
