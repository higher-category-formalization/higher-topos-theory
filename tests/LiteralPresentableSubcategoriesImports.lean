module

import HigherToposTheory.Chapter6.LiteralPresentableSubcategories

open HigherToposTheory

-- HTT Definition 5.5.3.1
example : List Lean.Name :=
  [``AccessibleFunctorsDefinition.isAccessibleFunctor_iff_isIndAccessible,
   ``IsPresentableQuasicategory.isAccessibleFunctor_iff_literal,
   ``mem_prL_obj_zero_iff_isIndAccessible,
   ``mem_prR_obj_zero_iff_isIndAccessible,
   ``mem_prL_edgeEquiv_symm_iff_isIndAccessible,
   ``mem_prR_edgeEquiv_symm_iff_isIndAccessible,
   ``mem_prL_obj_one_iff_isIndAccessible,
   ``mem_prR_obj_one_iff_isIndAccessible,
   ``mem_prL_obj_iff_isIndAccessible,
   ``mem_prR_obj_iff_isIndAccessible]
