module

import HigherToposTheory

/-!
Public root import and exposure regression test for
`HigherToposTheory.Chapter6.GeometricMorphismCategories` (HTT Definition 6.3.1.10 and
Remark 6.3.1.11).
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.AdjointFunctorCategories (FunLeft FunRight Paired leftEndpoint rightEndpoint)
open scoped Simplicial

example : List Lean.Name :=
  [``funGeometricMorphisms,
   ``funInverseImages,
   ``quasicategory_funGeometricMorphisms,
   ``quasicategory_funInverseImages,
   ``IsInfinityTopos.quasicategory_funGeometricMorphisms,
   ``IsInfinityTopos.quasicategory_funInverseImages,
   ``isFullyFaithful_funGeometricMorphisms_ι,
   ``isFullyFaithful_funInverseImages_ι,
   ``mem_funGeometricMorphisms_obj_zero_iff,
   ``mem_funGeometricMorphisms_symm_iff,
   ``mem_funGeometricMorphisms_symm_iff_exists_leftExact_leftAdjoint,
   ``funGeometricMorphisms_eq_geometricMorphisms,
   ``funGeometricMorphismsIsoClosedComplement,
   ``funGeometricMorphismsIsoClosedComplement_hom_ι,
   ``funGeometricMorphismsIsoClosedComplement_inv_ι,
   ``mem_funInverseImages_obj_zero_iff,
   ``mem_funInverseImages_symm_iff,
   ``mem_funInverseImages_symm_iff_exists_rightAdjoint_and_isLeftExact,
   ``mem_funInverseImages_symm_iff_preservesSmallColimits_and_isLeftExact,
   ``mem_funGeometricMorphisms_iff_of_areHomotopic,
   ``mem_funInverseImages_iff_of_areHomotopic,
   ``GeometricMorphism.pushforwardVertex,
   ``GeometricMorphism.inverseImageVertex,
   ``GeometricMorphism.pushforwardVertex_val,
   ``GeometricMorphism.inverseImageVertex_val,
   ``funGeometricMorphismsEdgeEquiv,
   ``funInverseImagesEdgeEquiv,
   ``GeometricMorphism.pushforwardEdgeEquiv,
   ``GeometricMorphism.inverseImageEdgeEquiv,
   ``funGeometricMorphisms_le_funRight,
   ``funInverseImages_le_funLeft,
   ``funGeometricMorphismsToFunRight,
   ``funInverseImagesToFunLeft,
   ``funGeometricMorphismsToFunRight_ι,
   ``funInverseImagesToFunLeft_ι,
   ``funGeometricMorphismsToFunRight_app_val,
   ``funInverseImagesToFunLeft_app_val,
   ``pairedGeometricMorphisms,
   ``mem_pairedGeometricMorphisms_iff_leftEndpoint,
   ``mem_pairedGeometricMorphisms_iff_rightEndpoint,
   ``pairedGeometricMorphismsLeft,
   ``pairedGeometricMorphismsRight,
   ``pairedGeometricMorphismsLeft_comm,
   ``pairedGeometricMorphismsRight_comm,
   ``isPullback_pairedGeometricMorphismsLeft,
   ``isPullback_pairedGeometricMorphismsRight,
   ``trivialKanFibrations_pairedGeometricMorphismsLeft,
   ``trivialKanFibrations_pairedGeometricMorphismsRight,
   ``trivialKanFibrations_geometricMorphismLeftComparisonSections,
   ``trivialKanFibrations_geometricMorphismRightComparisonSections,
   ``categoricalEquivalences_of_section_pairedGeometricMorphismsLeft,
   ``categoricalEquivalences_of_section_pairedGeometricMorphismsRight,
   ``areHomotopic_of_sections_pairedGeometricMorphismsLeft,
   ``areHomotopic_of_sections_pairedGeometricMorphismsRight,
   ``exists_funInverseImages_antiequivalence,
   ``exists_funGeometricMorphisms_antiequivalence,
   ``exists_funInverseImages_antiequivalence_closedComplement,
   ``exists_closedComplementGeometricMorphisms_antiequivalence,
   ``adjointFunctorEquivalence_of_section_restricts_geometricMorphisms,
   ``exists_adjointFunctorEquivalence_restricts_geometricMorphisms,
   ``exists_funInverseImages_antiequivalence_at,
   ``exists_funGeometricMorphisms_antiequivalence_at]

universe u v

/-- `Fun_*(X, Y)` is definitionally the full subcategory of `Fun(X, Y)` on pushforwards of
geometric morphisms. -/
example (X Y : SSet.{max (u + 1) v}) :
    funGeometricMorphisms.{u, v} X Y =
      fullSubcategory (functorSimplicialSet X Y) fun x ↦
        ∃ φ : GeometricMorphism.{u, v} X Y,
          φ.pushforward = functorSimplicialSetVertexEquiv X Y (HomotopyCategory.objEquiv x) :=
  rfl

/-- `Fun^*(Y, X)` is definitionally the full subcategory of `Fun(Y, X)` on inverse images of
geometric morphisms. -/
example (Y X : SSet.{max (u + 1) v}) :
    funInverseImages.{u, v} Y X =
      fullSubcategory (functorSimplicialSet Y X) fun x ↦
        ∃ φ : GeometricMorphism.{u, v} X Y,
          φ.inverseImage = functorSimplicialSetVertexEquiv Y X (HomotopyCategory.objEquiv x) :=
  rfl

/-- `funGeometricMorphismsIsoClosedComplement` exposes its `hom` and `inv` as `Subcomplex.homOfLE`
commuting with the inclusions into `Fun(X, Y)`. -/
example {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    (funGeometricMorphismsIsoClosedComplement hX hY).hom =
      Subcomplex.homOfLE (funGeometricMorphisms_eq_geometricMorphisms hX hY).le :=
  rfl
