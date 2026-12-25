module

import HigherToposTheory.Chapter7.GroupObjectProducts

open CategoryTheory SSet
open HigherToposTheory
open HigherToposTheory.GroupObjectProducts
open LeanFormalizations.Quasicategories (IsFinal)

universe u

namespace Tests.GroupObjectProductsImports

/-- Inventory of public declarations exported by
`HigherToposTheory.Chapter7.GroupObjectProducts`. -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.GroupObjectProducts.pairJoinPointIsoFaceCospan
  , ``HigherToposTheory.GroupObjectProducts.faceProductDiagram
  , ``HigherToposTheory.GroupObjectProducts.faceProductDiagram_comp
  , ``HigherToposTheory.GroupObjectProducts.isLimitDiagram_faceSquareDiagram_iff_isProductDiagram
  , ``HigherToposTheory.GroupObjectProducts.isGroupObject_iff_isFinal_and_isProductDiagram
  , ``HigherToposTheory.GroupObjectProducts.AdmitsFiniteProducts
  , ``HigherToposTheory.GroupObjectProducts.PreservesFiniteProducts
  , ``HigherToposTheory.GroupObjectProducts.isProductDiagram_pempty_iff_isFinal
  , ``HigherToposTheory.GroupObjectProducts.PreservesFiniteProducts.isFinal_map
  , ``HigherToposTheory.GroupObjectProducts.IsGroupObject.comp_of_preservesFiniteProducts
  , ``HigherToposTheory.GroupObjectProducts.groupObjectsMap
  , ``HigherToposTheory.GroupObjectProducts.groupObjectsMap_comp_ι
  , ``HigherToposTheory.GroupObjectProducts.IsStableUnderFiniteProducts
  , ``HigherToposTheory.GroupObjectProducts.isProductDiagram_fullSubcategory_ι_iff
  , ``HigherToposTheory.GroupObjectProducts.preservesFiniteProducts_fullSubcategory_ι
  , ``HigherToposTheory.GroupObjectProducts.admitsFiniteProducts_fullSubcategory
  , ``HigherToposTheory.GroupObjectProducts.isFinal_fullSubcategory_ι_iff
  , ``HigherToposTheory.GroupObjectProducts.isGroupObject_comp_fullSubcategory_ι_iff
  , ``HigherToposTheory.GroupObjectProducts.isGroupObject_lift_fullSubcategory_iff ]

/-- Multi-step derivation: combining HTT Corollaries 7.2.2.5 and 7.2.2.6 with Proposition 7.2.2.4,
any group object in a full subcategory stable under finite products maps under a
finite-product-preserving functor `f : X ⟶ Z` to a simplicial object whose face-product cones
are all product diagrams in `Z`. -/
example {X Z : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P) {f : X ⟶ Z} (hf : PreservesFiniteProducts f)
    (U : SimplicialObjectIn (fullSubcategory X P : SSet.{u})) (hU : IsGroupObject U)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hST : S ∪ T = Finset.univ) (h : S ∩ T = {s}) :
    IsProductDiagram (faceProductDiagram (U ≫ (fullSubcategory X P).ι ≫ f) S T s h) := by
  have hUX : IsGroupObject (U ≫ (fullSubcategory X P).ι) :=
    (isGroupObject_comp_fullSubcategory_ι_iff hX hP U).1 hU
  have hUZ : IsGroupObject ((U ≫ (fullSubcategory X P).ι) ≫ f) :=
    IsGroupObject.comp_of_preservesFiniteProducts hf hUX
  rw [Category.assoc] at hUZ
  exact ((isGroupObject_iff_isFinal_and_isProductDiagram _).1 hUZ).2 n S T s hST h

/-- Multi-step derivation: for a full subcategory `Y = fullSubcategory X P` stable under finite
products, the inclusion `Y.ι` induces `groupObjectsMap` whose composition with `f : X ⟶ Z`
preserves finite products and commutes with the inclusions into simplicial objects. -/
example {X Z : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsFiniteProducts X) {P : ObjectProperty X.HomotopyCategory}
    (hP : IsStableUnderFiniteProducts P) {f : X ⟶ Z} (hf : PreservesFiniteProducts f) :
    groupObjectsMap (fullSubcategory X P).ι (preservesFiniteProducts_fullSubcategory_ι hX hP) ≫
        groupObjectsMap f hf ≫ (groupObjects Z).ι =
      (groupObjects (fullSubcategory X P : SSet.{u})).ι ≫
        (ihom (simplexCategoryNerve.{u}).op).map ((fullSubcategory X P).ι ≫ f) := by
  rw [groupObjectsMap_comp_ι, ← Category.assoc, groupObjectsMap_comp_ι, Category.assoc,
    ← CategoryTheory.Functor.map_comp]

end Tests.GroupObjectProductsImports
