module
import HigherToposTheory.Chapter5.LocalizationMorphismColimits
import HigherToposTheory.Chapter5.ProductPreservingLocalization

/-!
Narrow-import witnesses for HTT Definition 5.5.8.8 and Proposition 5.5.8.10.

`ProductPreservingLocalization` alone supplies the full subcategory `P_Σ(C)`, its membership test
on functors, the Yoneda embedding into it and the accessible localization. The general closure
results on localization morphisms are in `LocalizationMorphismColimits`.
-/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace ProductPreservingPresheavesImportTests

-- The definition is exposed: it unfolds to one condition for each finite product diagram.
example {X : SSet.{u + 1}} : PreservesFiniteProductCones (𝟙 X) :=
  fun _ _ q hq ↦ (Category.comp_id q).symm ▸ hq

-- Representable presheaves are vertices of `P_Σ(C)`, and the inclusion forgets nothing else.
example {C : SSet.{u}} [C.Quasicategory] (c : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌) :
    (productPreservingPresheaves C).ι.app (op ⦋0⦌) ((productPreservingYoneda C).app (op ⦋0⦌) c) =
      (printedYonedaEmbedding C).app (op ⦋0⦌) c :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (productPreservingYoneda_ι C) (op ⦋0⦌)) c

-- The left adjoint of the localization preserves the colimits of small filtered diagrams.
example {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) :
    ∃ L : printedPresheaves C ⟶ (productPreservingPresheaves C : SSet.{u + 1}),
      ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K Cardinal.aleph0.{u} →
        ∀ q : simplicialRightCone K ⟶ printedPresheaves C, IsColimitDiagram q →
          IsColimitDiagram (q ≫ L ≫ (productPreservingPresheaves C).ι) := by
  obtain ⟨L, _, hL⟩ := exists_accessibleLocalization_productPreservingPresheaves hC
  exact ⟨L, fun hK q hq ↦ hL.preserves_colimit hK q hq⟩

end ProductPreservingPresheavesImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.isProductDiagram_colimitConeApex_of_sifted,
  ``HigherToposTheory.isProductDiagram_spaceColimitFunctor_of_sifted,
  ``HigherToposTheory.preservesFiniteProductCones_iff_of_areHomotopic,
  ``HigherToposTheory.productPreservingPresheafObjects_mk,
  ``HigherToposTheory.isLimitDiagram_representedPresheaf,
  ``HigherToposTheory.productPreservingPresheafObjects_printedYoneda,
  ``HigherToposTheory.productPreservingYoneda_ι,
  ``HigherToposTheory.isCoproductDiagram_productPreservingYoneda,
  ``HigherToposTheory.productPreservingPresheafObjects_colimitConeApex,
  ``HigherToposTheory.LocalizationMorphismColimits.HasLocalizationMorphism,
  ``HigherToposTheory.LocalizationMorphismColimits.hasLocalizationMorphism_of_mem,
  ``HigherToposTheory.LocalizationMorphismColimits.hasLocalizationMorphism_colimitConeApex_of_cone,
  ``HigherToposTheory.LocalizationMorphismColimits.hasLocalizationMorphism_colimitConeApex,
  ``HigherToposTheory.LocalizationMorphismColimits.isColimitDiagram_fullSubcategory_ι,
  ``HigherToposTheory.LocalizationMorphismColimits.sectionSpaceRestriction_map_iff_of_leftAdjoint,
  ``HigherToposTheory.isReflectiveSubcategory_productPreservingPresheafObjects,
  ``HigherToposTheory.isColimitDiagram_productPreservingPresheaves_ι,
  ``HigherToposTheory.isColimitDiagram_comp_productPreservingReflector,
  ``HigherToposTheory.exists_accessibleLocalization_productPreservingPresheaves,
  ``HigherToposTheory.range_le_productPreservingPresheaves_iff]
