module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PresheafYonedaChange
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PointwiseFamilyComparison
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter2.HomotopicMorphisms

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension
open HigherToposTheory.FullInclusionKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} {f : A ⟶ B}

private abbrev index := (SSet.uliftFunctor.{u + 1, u}).obj A

/-- The prescribed Yoneda family lifts on all simplicial parameters to the
factorization of the original family. -/
theorem PointwiseFamily.exists_liftPrintedYonedaFamily (P : PointwiseFamily f) :
    ∃ F : index (A := A) ⟶ (ihom P.shape).obj spaces.{u},
      F ≫ (pre P.fromCylinder).app spaces.{u} = printedYonedaExtensionFamily f := by
  have h := trivial_of_innerAnodyne_pre (D := spaces.{u}) P.innerAnodyne
  change SSet.modelCategoryQuillen.I.rlp ((pre P.fromCylinder).app spaces.{u}) at h
  have h' : (monomorphisms SSet.{u + 1}).rlp ((pre P.fromCylinder).app spaces.{u}) := by
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h'
  exact ⟨printedYonedaExtensionFamily f ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Once the lifted literal cones pass the pointwise colimit test, they compare
coherently to the chosen family over the original source. -/
theorem PointwiseFamily.compare_printedYonedaFamily (P : PointwiseFamily f)
    (F : index (A := A) ⟶ (ihom P.shape).obj spaces.{u})
    (hF : F ≫ (pre P.fromCylinder).app spaces.{u} = printedYonedaExtensionFamily f)
    (hPointwise : ∀ x : (index (A := A)) _⦋0⦌, IsLeftKanFromZeroFiber P.time
      ((functionSpaceVertexEquiv P.shape spaces.{u}).symm (F.app (op ⦋0⦌) x))) :
    ∃ H : index (A := A) ⊗ coherentIso.{u + 1} ⟶
          (ihom (LeftExtensionCylinder (oppositeLift f))).obj spaces.{u},
        lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H =
          printedYonedaEmbedding A ≫ P.diagram ≫ cylinderFamily P.time spaces.{u} P.fromCylinder ∧
        lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = printedYonedaExtensionFamily f ∧
        H ≫ (pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u} =
          fst _ coherentIso.{u + 1} ≫ printedYonedaEmbedding A := by
  let X := fullSubcategory _ (zeroFiberLeftKanObjects P.time spaces.{u})
  let F' : index (A := A) ⟶ (X : SSet.{u + 1}) := Subcomplex.lift F (by
    apply range_le_fullSubcategory_of_vertices
    exact hPointwise)
  have hC : F' ≫ cylinderFamily P.time spaces.{u} P.fromCylinder =
      printedYonedaExtensionFamily f := by
    rw [cylinderFamily, ← Category.assoc, Subcomplex.lift_ι, hF]
  have hS : F' ≫ diagramRestriction P.time spaces.{u} P.fromCylinder = printedYonedaEmbedding A := by
    change F' ≫ cylinderFamily P.time spaces.{u} P.fromCylinder ≫
      (pre (LeftExtensionCylinder.sourceIn (oppositeLift f))).app spaces.{u} = _
    rw [← Category.assoc, hC, printedYonedaExtensionFamily_source]
  obtain ⟨H, h₀, h₁, h⟩ := P.exists_sourceFixedComparison (printedYonedaEmbedding A) F' hS
  exact ⟨H, h₀, h₁.trans hC, h⟩

set_option backward.isDefEq.respectTransparency false in
/-- The source-fixed comparison gives the Yoneda square for the original
chosen pushforward once the prescribed pointwise colimit test is verified. -/
theorem pushforward_printedYoneda_square_of_pointwise
    (F : index (A := A) ⟶ (ihom (Classical.choice (exists_pointwiseFamily_spaces f)).shape).obj spaces.{u})
    (hF : F ≫ (pre (Classical.choice (exists_pointwiseFamily_spaces f)).fromCylinder).app spaces.{u} =
      printedYonedaExtensionFamily f)
    (hPointwise : ∀ x : (index (A := A)) _⦋0⦌,
      IsLeftKanFromZeroFiber (Classical.choice (exists_pointwiseFamily_spaces f)).time
        ((functionSpaceVertexEquiv _ spaces.{u}).symm (F.app (op ⦋0⦌) x))) :
    AreHomotopic (printedYonedaEmbedding A ≫ pushforward f)
      (SSet.uliftFunctor.{u + 1, u}.map f ≫ printedYonedaEmbedding B) := by
  let P := Classical.choice (exists_pointwiseFamily_spaces f)
  obtain ⟨H, h₀, h₁, _⟩ := P.compare_printedYonedaFamily F hF hPointwise
  let r := (pre (LeftExtensionCylinder.targetIn (oppositeLift f))).app spaces.{u}
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  apply functionSpaceIsoClass_eq_of_coherentCylinder (H ≫ r)
  · rw [← Category.assoc, h₀]
    change _ = printedYonedaEmbedding A ≫ P.extension
    simp only [PointwiseFamily.extension, Category.assoc, r]
  · rw [← Category.assoc, h₁]
    exact printedYonedaExtensionFamily_target f

end
end HigherToposTheory.presheaves
