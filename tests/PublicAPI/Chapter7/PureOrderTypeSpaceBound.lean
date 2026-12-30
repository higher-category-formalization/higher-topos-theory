module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PureOrderTypeSpaceBound (HTT Example 7.2.4.21 pure DLO prerequisite)
example : List Lean.Name :=
  [``HigherToposTheory.FormulaLoci.U_compactOpen,
    ``HigherToposTheory.FormulaLoci.isHeytingSpace_of_definable_interiors,
    ``HigherToposTheory.FormulaLoci.orderedInteriorFormula_locus,
    ``HigherToposTheory.FormulaLoci.uniformlyOpen_iff_entails_interior,
    ``HigherToposTheory.FormulaLoci.typesOfModelsOfDLO_areHeyting,
    ``HigherToposTheory.FormulaLoci.U_relFrontierFormula,
    ``HigherToposTheory.FormulaLoci.typeSpace_dimLE_of_modelwise_rank,
    ``HigherToposTheory.OrderFormulaBinders.free_step,
    ``HigherToposTheory.OrderFormulaBinders.bound_step,
    ``HigherToposTheory.OrderFormulaBinders.cutAll,
    ``HigherToposTheory.PureOrderFormulaLoci.bounded_locus,
    ``HigherToposTheory.PureOrderFormulaLoci.formula_locus,
    ``HigherToposTheory.PureOrderTypeSpaceBound.pureOrder_typeSpace_dimLE]
