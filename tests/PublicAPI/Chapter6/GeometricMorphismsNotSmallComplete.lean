module

import HigherToposTheory

open HigherToposTheory

-- Complete formalization of HTT Warning 6.3.1.12 (geometric morphisms not small)
example : List Lean.Name :=
  [``GeometricMorphismsNotSmall.not_essentiallySmall_homotopyCategory_funGeometricMorphisms,
    ``GeometricMorphismsNotSmall.not_isEssentiallySmallQuasicategory_funGeometricMorphisms,
    ``GeometricMorphismsNotSmall.exists_infinityTopoi_not_essentiallySmall_funGeometricMorphisms,
    ``GeometricMorphismsNotSmall.FGAbSmall,
    ``GeometricMorphismsNotSmall.FGAbSite,
    ``GeometricMorphismsNotSmall.ClassifyingToposAb,
    ``GeometricMorphismsNotSmall.fgAbSmallEquivFGModuleCat,
    ``GeometricMorphismsNotSmall.fgAbSmallZ,
    ``GeometricMorphismsNotSmall.fgAbSiteZ,
    ``GeometricMorphismsNotSmall.fgAbSmallZIso,
    ``GeometricMorphismsNotSmall.fgAbSiteZCommGrp,
    ``GeometricMorphismsNotSmall.isOrdinaryTopos_classifyingToposAb,
    ``GeometricMorphismsNotSmall.isOrdinaryTopos_type,
    ``GeometricMorphismsNotSmall.universalAbGroup,
    ``GeometricMorphismsNotSmall.lexFGAbEquivCommGrp,
    ``GeometricMorphismsNotSmall.ordinaryGeometricMorphismsOpEquivLex,
    ``GeometricMorphismsNotSmall.ordinaryGeometricMorphismsOpEquivCommGrp,
    ``GeometricMorphismsNotSmall.exists_ordinaryGeometricMorphismsOp_equiv_commGrp,
    ``GeometricMorphismsNotSmall.nonempty_iso_mapCommGrp_universalAbGroup,
    ``GeometricMorphismsNotSmall.ordinaryGeometricMorphismsOpTypeEquivAddCommGrpCat,
    ``GeometricMorphismsNotSmall.not_essentiallySmall_ordinaryGeometricMorphisms_type_classifyingToposAb]
