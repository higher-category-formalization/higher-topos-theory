module

public import HigherToposTheory.Chapter7.SplitHypercoverResolution
public import Examples.HypercoverFiniteRefinement

/-!
# Split refinement on a non-trivial site

On the site of open subsets of the discrete two-point space `Bool` (fixtures of
`Examples/HypercoverFiniteRefinement.lean`), the covering sieve `F ⊆ y⊤` of the two points is a
strict local acyclic fibration `f : F ⟶ y⊤` without a global vertex. Hence the square
`y⊤ ⊗ ∅ ⟶ F`, `y⊤ ⊗ Δ[0] ⟶ y⊤` has no solution on `U = y⊤` itself (`no_lift_on_base`).
`SplitHypercoverResolution.exists_split_refinement_unconditional` nevertheless produces a split
hypercover `W ⟶ y⊤` for this non-trivial topology, with a lift on `W`
(`refinement_exists`); necessarily `W` admits no map from `y⊤` (`refinement_no_global_section`).
The previous example needed the trivial topology to discharge `HasSplitResolutions`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet TopologicalSpace MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.SplitHypercoverResolutionExample

open StrictLocalLifting HypercoverFiniteRefinement HypercoverFiniteRefinementExample

/-- A map `y⊤ ⊗ Δ[0] ⟶ F` would be a global vertex of `F`. -/
theorem no_lift_on_base (ℓ : presheafTensor G Δ[0] ⟶ F) : False :=
  not_small_top ((ℓ.app (op ⊤)).app (op ⦋0⦌)
    (𝟙 (⊤ : Opens Bool), stdSimplex.objEquiv.symm (𝟙 _))).down

/-- **The unconditional refinement on the open-set site of `Bool`.** -/
theorem refinement_exists :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (q : W ⟶ G) (r : W ⟶ G)
      (ℓ : presheafTensor W Δ[0] ⟶ F),
      IsSplitHypercover (Opens.grothendieckTopology Bool) q ∧ r ≫ 𝟙 G = q ∧
        presheafTensorMapRight W (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι ≫ ℓ =
          presheafTensorMapLeft r _ ≫ top₀ ∧
        ℓ ≫ f = presheafTensorMapLeft r Δ[0] ≫ bot₀ :=
  SplitHypercoverResolution.exists_split_refinement_unconditional _ (𝟙 G) StrictLocalAcyclic.id
    f f_strictLocalAcyclic _ top₀ bot₀ w₀

/-- The refining hypercover is genuinely a refinement: it has no map from `y⊤`. -/
theorem refinement_no_global_section {W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}}
    (ℓ : presheafTensor W Δ[0] ⟶ F) (s : G ⟶ W) : False :=
  no_lift_on_base (presheafTensorMapLeft s Δ[0] ≫ ℓ)

/-- Two hypercovers of `⊤` (here the identity and the strict local acyclic `f`, i.e. the sieve)
have a common split refinement for the non-trivial topology. -/
theorem common_refinement :
    ∃ (W : (Opens Bool)ᵒᵖ ⥤ SSet.{0}) (q : W ⟶ G) (r₁ : W ⟶ G) (r₂ : W ⟶ F),
      IsSplitHypercover (Opens.grothendieckTopology Bool) q ∧ r₁ ≫ 𝟙 G = q ∧ r₂ ≫ f = q :=
  SplitHypercoverResolution.exists_common_split_refinement _ (𝟙 G) StrictLocalAcyclic.id f
    f_strictLocalAcyclic

end HigherToposTheory.SplitHypercoverResolutionExample
