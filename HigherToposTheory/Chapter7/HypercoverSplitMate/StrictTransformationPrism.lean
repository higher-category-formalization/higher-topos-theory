module

import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter4.SpacesCompositionPrisms
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import HigherToposTheory.Chapter2.LeftAnodynePrism

/-! Each triangle of the prism of a displayed enriched transformation
along an edge is strict. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem identityCollageProjection_injective {D : SmallSimplicialCategory.{u}}
    (x y : simplicialCollage (𝟙 D)) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (((identityCollageCategoryProjection D).map x y).app n) := by
  cases x <;> cases y
  · exact fun _ _ h => h
  · exact fun _ _ h => h
  · exact fun p => p.property.elim
  · exact fun _ _ h => h

private theorem identityCollagePrism_constHom {D : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (k : Fin 2) :
    ConstHom (simplexFunctor (prismSimplex k ≫ (e ▷ Δ[1]) ≫ (coherentIdentityCollageIso D).inv)) := by
  let Q := coherentIdentityCollageIso D
  let F := identityCollageCategoryProjection D
  let s := prismSimplex k ≫ (e ▷ Δ[1]) ≫ Q.inv
  have hQ : Q.inv ≫ simplicialNerveFunctor.map F = fst _ _ := by
    rw [← coherentIdentityCollageIso_hom_fst, Iso.inv_hom_id_assoc]
  have h : s ≫ simplicialNerveFunctor.map F = (prismSimplex k ≫ fst _ _) ≫ e := by
    dsimp only [s]
    rw [Category.assoc, Category.assoc, hQ, whiskerRight_fst, Category.assoc]
  let α := stdSimplex.objEquiv (SSet.yonedaEquiv (prismSimplex k ≫ fst (Δ[1] : SSet.{u}) Δ[1]))
  have hα : SSet.stdSimplex.map α = prismSimplex k ≫ fst (Δ[1] : SSet.{u}) Δ[1] := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_map]
    exact Equiv.symm_apply_apply _ _
  have hc : ConstHom (simplexFunctor (s ≫ simplicialNerveFunctor.map F)) := by
    rw [h, ← hα]
    exact constHom_of_edge α e
  rw [simplexFunctor_comp] at hc
  intro i j n p q
  exact identityCollageProjection_injective _ _ n (hc i j n p q)

/-- The actual coherent transformation restricted to an original edge
has both triangle simplices in the image of ordinary Kan composition. -/
private theorem coherentTransformation_refinementTriangle_strict
    {I : Type (u + 1)} [EnrichedCategory SSet.{u} I] {F G : EnrichedFunctor SSet.{u} I KanCat.{u}}
    (η : GradedNatTrans (𝟙_ (Center SSet.{u})) F G)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} I)) (k : Fin 2) :
    ∃ c : ComposableArrows KanCat.{u} 2,
      SSet.yonedaEquiv (prismSimplex k ≫ (e ▷ Δ[1]) ≫ coherentTransformation η) =
        (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) c := by
  let D := A I
  let e' := e ≫ (nerveIso I).inv
  let s := prismSimplex k ≫ (e' ▷ Δ[1]) ≫ (coherentIdentityCollageIso D).inv
  let f := collageMap (𝟙 D)
  let g := cylinderDesc η
  have hs : ConstHom (simplexFunctor (s ≫ simplicialNerveFunctor.map f ≫ simplicialNerveFunctor.map g)) := by
    rw [← Category.assoc, simplexFunctor_comp, simplexFunctor_comp]
    exact ((identityCollagePrism_constHom e' k).comp f).comp g
  obtain ⟨c, hc⟩ := exists_strict_of_constHom _ hs
  refine ⟨c, ?_⟩
  convert hc using 1
  congr 1

end

end HigherToposTheory.HoyoisEquivalenceRecognition
