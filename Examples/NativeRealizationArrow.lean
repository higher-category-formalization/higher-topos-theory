module

public import Examples.RealizationArrowComparison
public import HigherToposTheory.Chapter6.NativeRealizationArrow
import HigherToposTheory.Chapter6.SpacesSliceConnectivity
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit

/-!
# A moving native apex over the opposite simplex category

The constant simplicial object on the walking isomorphism has a nonidentity
endomorphism. Its cone transformation acts by the same transposition on the
actual apex. Compare it with the weighted map of the strict transformation.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open HigherToposTheory.BisimplicialDiagonal HigherToposTheory.RealizationConnectivity
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] coherentIso_kanComplex

set_option backward.isDefEq.respectTransparency false in
/-- The native apex moves every vertex, and its represented edge agrees
with the weighted realization edge in the arrow ∞-category. -/
theorem swap_native_realization (v : coherentIso.{u} _⦋0⦌) :
    swap.app _ v ≠ v ∧
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge)
      (SSet.yonedaEquiv.symm (realizationEdge ((Functor.const SimplexCategoryᵒᵖ).map swap.{u})).edge) := by
  refine ⟨swap_moves v, ?_⟩
  let K := (simplexCategoryNerve.{u+1}).op
  let x := spaces.ofKan (KanCat.of coherentIso.{u})
  let c : simplicialRightCone K ⟶ spaces.{u} := SSet.const x
  have hc : IsColimitDiagram c := by
    have h := isSimplicialResolution_const x
    rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const] at h
    exact h
  let T : simplicialRightCone K ⊗ Δ[1] ⟶ spaces.{u} :=
    snd _ _ ≫ SSet.yonedaEquiv.symm (spacesEdge swap).edge
  have h₀ : SSet.ι₀ ≫ T = c := by
    dsimp only [T]
    rw [← Category.assoc, SSet.ι₀_snd,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (simplicialRightCone K)),
      ← stdSimplex.δ_one_eq_const, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (spacesEdge swap).src_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have h₁ : SSet.ι₁ ≫ T = c := by
    dsimp only [T]
    rw [← Category.assoc, SSet.ι₁_snd,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (simplicialRightCone K)),
      ← stdSimplex.δ_zero_eq_const, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (spacesEdge swap).tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hf : (simplicialRightConePoint.app K ▷ Δ[1]) ≫ T =
      apexSide (c := c) (e := c) swap := by
    dsimp only [T]
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
    rfl
  let F := (Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u}
  have wa : simplicialGeometricWeakEquivalences
      (augmentation F ≫ colimit.desc F ⟨coherentIso, 𝟙 F⟩) := by
    have e : augmentation F ≫ colimit.desc F ⟨coherentIso, 𝟙 F⟩ = 𝟙 coherentIso := by
      apply NatTrans.ext
      funext n
      exact NatTrans.congr_app (colimit.ι_desc (⟨coherentIso.{u}, 𝟙 F⟩ : Cocone F) n) n
    rw [e]
    exact simplicialGeometricWeakEquivalences.id_mem _
  exact areHomotopic_native_of_strict_cocones hc hc hc hc T T h₀ h₁ h₀ h₁ rfl swap swap hf hf
    ((Functor.const SimplexCategoryᵒᵖ).map swap) (𝟙 F) (𝟙 F)
    (fun _ ↦ (Category.id_comp swap).trans (Category.comp_id swap).symm) wa wa

end HigherToposTheory.SpacesSliceMapping.VertexExample
