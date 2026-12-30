module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Unary o-minimal type-space dimension (HTT Example 7.2.4.21)
example : List Lean.Name :=
  [``HigherToposTheory.UnaryOMinimalTransfer.Piece,
    ``HigherToposTheory.UnaryOMinimalTransfer.Piece.carrier,
    ``HigherToposTheory.UnaryOMinimalTransfer.Presented,
    ``HigherToposTheory.UnaryOMinimalTransfer.Presented.unaryCells,
    ``HigherToposTheory.UnaryOMinimalTransfer.rankTransferInputs,
    ``HigherToposTheory.UnaryOMinimalTransfer.rankTransferInputs_of_cells,
    ``HigherToposTheory.UnaryOMinimalTransfer.strict_ray_not_closed,
    ``HigherToposTheory.UnaryOMinimalTransfer.strict_upper_ray_not_closed,
    ``HigherToposTheory.FormulaLoci.UnaryPresentedInModels,
    ``HigherToposTheory.FormulaLoci.unary_typeSpace_dimension_le_one,
    ``HigherToposTheory.FormulaLoci.unary_typeSpace_dimension_le_one_of_cells,
    ``HigherToposTheory.FormulaLoci.typeOf_continuous,
    ``HigherToposTheory.FormulaLoci.dimZero_iff_all_open_formula_loci_closed,
    ``HigherToposTheory.FormulaLoci.not_dimZero_of_modelwise_ray]
