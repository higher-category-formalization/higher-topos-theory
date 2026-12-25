module

import HigherToposTheory

open HigherToposTheory.GroupObjectProducts

namespace Tests.PublicAPI.Chapter7.GroupObjectProducts

/-- Smoke check that the public declarations of `HigherToposTheory.Chapter7.GroupObjectProducts`
are exposed through the generated Book root `HigherToposTheory`. -/
def publicAPIDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.GroupObjectProducts.faceProductDiagram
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

end Tests.PublicAPI.Chapter7.GroupObjectProducts
