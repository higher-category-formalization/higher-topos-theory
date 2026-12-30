module

public import Examples.NativeRealizationArrow
public import HigherToposTheory.Chapter6.RealizationArrowVertex
import HigherToposTheory.Chapter6.SpacesSliceConnectivity
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms

/-!
# A moving component of the actual arrow-category colimit

Compare any colimit extension of the constant diagram of transpositions
with the constant extension. Its strict comparison swaps the two vertices.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open HigherToposTheory.BisimplicialDiagonal HigherToposTheory.RealizationConnectivity
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] coherentIso_kanComplex


/-- An arrow-category object whose image under evaluation at the apex
is the actual swap, not merely some equivalence of the walking isomorphism. -/
def swapConeArrow : simplicialRightCone ((simplexCategoryNerve.{u+1}).op) ⟶ (ihom Δ[1]).obj spaces.{u} :=
  curry ((β_ _ _).hom ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (spacesEdge swap).edge)

theorem swapConeArrow_apex :
    SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := ((simplexCategoryNerve.{u+1}).op)) swapConeArrow)).edge =
      SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge := by
  have cancel (a b : (Δ[1] : SSet.{u+1}) ⟶ spaces.{u})
      (h : snd Δ[0] _ ≫ a = snd Δ[0] _ ≫ b) : a = b := by
    have e := congrArg (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫ ·) h
    simpa only [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp] using e
  apply cancel
  erw [← conePrism_apex, conePrism, swapConeArrow, uncurry_curry, SymmetricCategory.symmetry_assoc,
    ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]

private theorem swapConeArrow_colimit (i : Fin 2) :
    IsColimitDiagram (swapConeArrow.{u} ≫ arrowEndpoint _ i) := by
  have h := isSimplicialResolution_const (spaces.ofKan (KanCat.of coherentIso.{u}))
  rw [IsSimplicialResolution, augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const] at h
  fin_cases i
  · erw [← conePrism_zero, conePrism, swapConeArrow, uncurry_curry, SymmetricCategory.symmetry_assoc,
      ← Category.assoc, SSet.ι₀_snd,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (simplicialRightCone ((simplexCategoryNerve.{u+1}).op))),
      ← stdSimplex.δ_one_eq_const, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (spacesEdge swap).src_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact h
  · erw [← conePrism_one, conePrism, swapConeArrow, uncurry_curry, SymmetricCategory.symmetry_assoc,
      ← Category.assoc, SSet.ι₁_snd,
      ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (simplicialRightCone ((simplexCategoryNerve.{u+1}).op))),
      ← stdSimplex.δ_zero_eq_const, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      (spacesEdge swap).tgt_eq, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    exact h

/-- The comparison applies to any colimit extension of the diagram of swaps. -/
theorem swap_arrowVertex (v : coherentIso.{u} _⦋0⦌)
    (α : simplicialRightCone ((simplexCategoryNerve.{u+1}).op) ⟶ (ihom Δ[1]).obj spaces.{u})
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint _ 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint _ 1))
    (h : simplicialRightConeDiagram.app ((simplexCategoryNerve.{u+1}).op) ≫ α = simplicialRightConeDiagram.app ((simplexCategoryNerve.{u+1}).op) ≫ swapConeArrow) :
    swap.app _ v ≠ v ∧
    AreHomotopic (SSet.yonedaEquiv.symm (arrowVertexEdge (colimitConeApex (K := ((simplexCategoryNerve.{u+1}).op)) α)).edge)
      (SSet.yonedaEquiv.symm (realizationEdge ((Functor.const SimplexCategoryᵒᵖ).map swap.{u})).edge) := by
  have e := areHomotopic_arrowVertex_of_same_base α h₀ h₁ swapConeArrow
    (swapConeArrow_colimit 0) (swapConeArrow_colimit 1) h
  rw [swapConeArrow_apex] at e
  exact ⟨swap_moves v, e.trans (swap_native_realization v).2⟩

end HigherToposTheory.SpacesSliceMapping.VertexExample
