module

import HigherToposTheory

/-! Public root (`import HigherToposTheory`) API regression tests for HTT Definition 5.4.2.14
(`Acc_κ` and `Acc`, `HigherToposTheory.Chapter5.AccKappaSubcategory`). -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``catInfinity.edgeFunctor
  , ``catInfinity.edgeOfFunctor
  , ``catInfinity.edgeFunctor_ofEq
  , ``catInfinity.edgeFunctor_edgeOfFunctor
  , ``catInfinity.edgeFunctor_id
  , ``catInfinity.areHomotopic_of_compStruct
  , ``catInfinity.exists_compStruct_of_areHomotopic
  , ``catInfinity.homMk_eq_iff_areHomotopic
  , ``catInfinity.homMk_comp_eq_iff_areHomotopic
  , ``catInfinity.isIso_homMk_iff_categoricalEquivalences
  , ``CatInfinitySubcategorySpec
  , ``CatInfinityHomotopySubcategory
  , ``CatInfinityHomotopySubcategory.HomProp
  , ``CatInfinityHomotopySubcategory.homProp_iff_forall
  , ``CatInfinityHomotopySubcategory.inclusion
  , ``CatInfinityHomotopySubcategory.inclusion_obj_injective
  , ``catInfinitySubcategoryOfSpec
  , ``innerFibration_catInfinitySubcategoryOfSpec_ι
  , ``quasicategory_catInfinitySubcategoryOfSpec
  , ``mem_catInfinitySubcategoryOfSpec_iff
  , ``mem_catInfinitySubcategoryOfSpec_vertex_iff
  , ``mem_catInfinitySubcategoryOfSpec_edge_iff
  , ``catInfinitySubcategoryOfSpec_homotopyCategory_equiv
  , ``IsSmallKappaContinuous.id
  , ``IsSmallKappaContinuous.of_areHomotopic
  , ``IsSmallKappaContinuous.of_categoricalEquivalences
  , ``nonempty_iso_app_of_areHomotopic
  , ``IsAccKappaFunctor
  , ``IsAccKappaFunctor.id
  , ``IsAccKappaFunctor.comp
  , ``IsAccKappaFunctor.of_areHomotopic
  , ``IsAccKappaFunctor.of_categoricalEquivalences
  , ``IsAccessibleFunctor.id
  , ``IsAccessibleFunctor.of_areHomotopic
  , ``IsAccessibleFunctor.of_categoricalEquivalences_of_isAccessible
  , ``IsKappaAccessibleQuasicategory.isLocallySmall
  , ``IsKappaAccessibleQuasicategory.isAccessible
  , ``isAccessibleQuasicategory_iff_exists_isKappaAccessible
  , ``exists_accKappa_of_simplex
  , ``exists_accKappa_of_isAccessibleFunctor
  , ``accKappaSpec
  , ``accKappa
  , ``innerFibration_accKappa_ι
  , ``quasicategory_accKappa
  , ``mem_accKappa_iff
  , ``mem_accKappa_vertex_iff
  , ``mem_accKappa_vertex_isLocallySmall
  , ``mem_accKappa_vertex_isAccessible
  , ``mem_accKappa_edge_iff
  , ``mem_accKappa_vertex_of_iso
  , ``mem_accKappa_edge_of_isIso
  , ``accKappa_eq_bot_of_not_isRegular
  , ``accKappa_homotopyCategory_equiv
  , ``acc
  , ``accKappa_le_acc
  , ``acc_eq_iSup
  , ``accSpec
  , ``accDirectSubcategory
  , ``acc_eq_catInfinitySubcategory
  , ``innerFibration_acc_ι
  , ``quasicategory_acc
  , ``mem_acc_iff
  , ``mem_acc_vertex_iff
  , ``mem_acc_edge_iff
  , ``mem_acc_vertex_of_iso
  , ``mem_acc_edge_of_isIso
  , ``acc_homotopyCategory_equiv
  , ``mem_accKappa_edgeOfFunctor_iff
  , ``mem_acc_edgeOfFunctor_iff
  ]
